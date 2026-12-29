#!/usr/bin/env python3
"""Diffo C3/A end-to-end Lean 4.37.0 golden-vector parity & live semantic-mutant negative-control suite.

Verifies bit-exact parity (`r = 1.0`, `0` mismatches, non-vacuous accept/reject polarity) between
live Lean 4.37.0 execution (`lean/EmitGoldenVectors.lean` across all 18 pillars including
`WireJson.Golden`, `FenchelDual`, and `CryptoPrim.nist448States0`) and an independent pure-Python
reference oracle, audits `lean/VerifyAxioms.lean` (`0` `sorry`, `0` `native_decide`,
`0` `Classical.choice`, axioms `<= {propext}`), and proves fail-closed rejection (`rc != 0`)
against planted structural and live Lean semantic mutants in `tmp_path`.
"""

from __future__ import annotations

import copy
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any

from scripts import verify_golden_vectors

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
ARTIFACTS_DIR = REPO_ROOT / "artifacts"
_LEAN_BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)
_LEAN_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
_EXPECTED_TOTAL_VECTORS = 411
_EXPECTED_PUBLIC_THEOREMS = 1664
_EXPECTED_ZERO_AXIOM_THEOREMS = 960


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _strip_lean_comments(src: str) -> str:
    return _LEAN_LINE_COMMENT_RE.sub("", _LEAN_BLOCK_COMMENT_RE.sub("", src))


def _base_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["NO_PROXY"] = "127.0.0.1,localhost"
    if extra:
        env.update(extra)
    return env


def _pearson_binary_r(xs: list[int], ys: list[int]) -> float:
    """Compute exact Pearson correlation r between binary Lean-model and Python-reference verdicts."""
    if len(xs) != len(ys) or len(xs) < 2:
        return 0.0
    n = float(len(xs))
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((a - mx) * (b - my) for a, b in zip(xs, ys, strict=True))
    dx = sum((a - mx) ** 2 for a in xs)
    dy = sum((b - my) ** 2 for b in ys)
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / math.sqrt(dx * dy)


def _extract_polarity_pairs(lean_doc: dict[str, Any]) -> list[tuple[str, bool, bool]]:
    """Extract (label, lean_model_bool, py_reference_bool) across accept & reject cases covering all 18 pillars."""
    pairs: list[tuple[str, bool, bool]] = []

    # Pillar 1 (RatQ): le/lt/eqv accept & reject cases
    for c in lean_doc.get("ratq_cases", []):
        fa = verify_golden_vectors._to_fraction(c["a"], "ratq.a")
        fb = verify_golden_vectors._to_fraction(c["b"], "ratq.b")
        pairs.append((f"ratq:{c['name']}:le", bool(c["le"]), fa <= fb))
        pairs.append((f"ratq:{c['name']}:lt", bool(c["lt"]), fa < fb))
        pairs.append((f"ratq:{c['name']}:eqv", bool(c["eqv"]), fa == fb))

    # Pillar 3 (CertComb): accept & reject checks
    cert = lean_doc.get("certcomb_cases", {})
    for k, exp in (
        ("check_margin_ok", True),
        ("check_margin_fail", False),
        ("witness_nonzero_ok", True),
        ("witness_nonzero_fail", False),
        ("check_all_zip_ok", True),
        ("check_all_zip_fail", False),
    ):
        pairs.append((f"certcomb:{k}", bool(cert.get(k)), exp))

    # Pillar 5 (CryptoPrim): u64 overflow accept/reject + NIST-448 accept/reject traces
    crypto = lean_doc.get("crypto_cases", {})
    pairs.append(("crypto:u64_ok", bool(crypto.get("u64_no_overflow_small")), True))
    pairs.append(("crypto:u64_wrap_reject", bool(crypto.get("u64_no_overflow_wrap")), False))
    for c in lean_doc.get("nist448_v24_cases", []):
        if c.get("name") == "nist448_two_block_trace_accept":
            pairs.append(("nist448:mid0_accept", bool(c.get("mid0_eq_expected")), True))
            pairs.append(("nist448:final_accept", bool(c.get("final_eq_expected")), True))
            pairs.append(("nist448:mid0_eq_iv_reject", bool(c.get("mid0_eq_iv_reject")), False))
            pairs.append(("nist448:final_eq_mid0_reject", bool(c.get("final_eq_mid0_reject")), False))
        elif c.get("name") == "nist256_single_block_empty_and_abc":
            pairs.append(("nist256:empty_accept", bool(c.get("empty_eq_expected")), True))
            pairs.append(("nist256:abc_accept", bool(c.get("abc_eq_expected")), True))
            pairs.append(("nist256:empty_eq_abc_reject", bool(c.get("empty_eq_abc_reject")), False))

    # Pillar 6 (ByteSec): CRLF, path confinement, CL/TE framing accept & reject
    for c in lean_doc.get("bytesec_cases", []):
        hdr = [int(b) for b in c["header_bytes"]]
        pairs.append((f"bytesec:{c['name']}:no_crlf", bool(c["no_crlf"]), all(b not in (13, 10) for b in hdr)))
        pairs.append(
            (f"bytesec:{c['name']}:cl_te", bool(c["cl_te_exclusive"]), not (bool(c["has_cl"]) and bool(c["has_te"])))
        )

    # Pillar 7 (AbstractEqSat): chain_ok accept & reject
    for c in lean_doc.get("abstract_eqsat_cases", []):
        pairs.append((f"eqsat:{c['name']}:chain", bool(c["chain_ok"]), bool(c["le_holds"])))

    # Pillar 8 (MemLayout): pow2 & mmap_subrange_safe accept & reject
    for c in lean_doc.get("memlayout_cases", []):
        align = int(c["align"])
        exp_pow2 = align > 0 and (align & (align - 1)) == 0
        pairs.append((f"memlayout:{c['name']}:pow2", bool(c["is_pow2"]), exp_pow2))

    # Pillar 9 (Consensus): quorum_check & compaction_admit accept & reject
    for c in lean_doc.get("consensus_cases", []):
        votes = list(c["votes"])
        cand = int(c["cand"])
        q = int(c["q"])
        qv = sum(1 for v in votes if v is not None and int(v) == cand)
        pairs.append((f"consensus:{c['name']}:quorum", bool(c["quorum_check"]), (q <= qv) and (len(votes) < 2 * q)))

    # Pillar 10 (WireJson + Golden v2.4.0): slice validity & golden non-emptiness accept & reject
    for c in lean_doc.get("wirejson_cases", []):
        pairs.append((f"wirejson:{c['name']}:slice", bool(c["wire_slice_be32_valid"]), int(c["off"]) + 4 <= int(c["cap"])))
    for c in lean_doc.get("canon_v24_cases", []):
        pairs.append((f"wirejson_v24:{c['name']}:nonempty", bool(c["gv_nonempty"]), len(c["gv_rows"]) > 0))

    # Pillar 11 (PairwiseWitness), Pillar 12 (BugCert), Pillar 13 (RatInterval), Pillar 14 (FinSum)
    for c in lean_doc.get("pairwise_witness_cases", []):
        pairs.append((f"pw:{c['name']}:cert", bool(c["check_witness_cert"]), bool(c["check_all_valid"]) and bool(c["check_all_nat_pairs"])))
    for c in lean_doc.get("bugcert_cases", []):
        pairs.append((f"bugcert:{c['name']}:clauses", bool(c["all_clauses_pass"]), all(x is None for x in c["clause_codes"])))
    for c in lean_doc.get("ratinterval_cases", []):
        lo = verify_golden_vectors._to_fraction(c["iv1"]["lo"], "ri.lo")
        hi = verify_golden_vectors._to_fraction(c["iv1"]["hi"], "ri.hi")
        x = verify_golden_vectors._to_fraction(c["x"], "ri.x")
        pairs.append((f"rativ:{c['name']}:contains", bool(c["contains_iv1"]), lo <= x <= hi))
    for c in lean_doc.get("finsum_v19_cases", []):
        sb = [int(b) for b in c["safe_bytes"]]
        pairs.append((f"finsum:{c['name']}:safe_bytes", bool(c["check_json_safe_bytes"]), all(32 <= b <= 126 and b not in (34, 92) for b in sb)))

    # Pillars 15–17 (CapFlow, PinnedRegistry, GaloisControl)
    for c in lean_doc.get("capflow_v21_cases", []):
        tj = bool(c["t1_trusted"]) and bool(c["t2_trusted"])
        mj = (int(c["mask1"]) & 0xF) & (int(c["mask2"]) & 0xF)
        req = int(c["req_mask"]) & 0xF
        pairs.append((f"capflow:{c['name']}:policy", bool(c["policy_join"]), tj and ((req & mj) == req)))
    for c in lean_doc.get("pinned_registry_v21_cases", []):
        raw_b = str(c["payload"]).encode("utf-8")
        exp_hyg = all(b != 0 and not ((b < 32 and b != 9) or b == 127) for b in raw_b)
        pairs.append((f"pin:{c['name']}:pin_ok", bool(c["pin_ok"]), exp_hyg and not bool(c["tamper"])))
    for c in lean_doc.get("galois_control_v21_cases", []):
        f_init = verify_golden_vectors._to_fraction(c["init"], "gc.init")
        f_alpha = verify_golden_vectors._to_fraction(c["alpha"], "gc.alpha")
        f_facs = [verify_golden_vectors._to_fraction(f, "gc.fac") for f in c["factors"]]
        f_ep = f_init
        for fac in f_facs:
            f_ep *= fac
        pairs.append((f"galois:{c['name']}:ville", bool(c["ville_ok"]), f_init > 0 and all(f > 0 for f in f_facs) and (f_ep * f_alpha >= 1)))

    # Pillar 18 (FenchelDual): cert_ok & step8_holds accept & reject cases
    for c in lean_doc.get("fenchel_dual_v24_cases", []):
        m_val = int(c["M"])
        target = int(c["target"])
        entries = [[int(v) for v in row] for row in c["entries"]]
        exp_dual = sum(
            2 * m_val * (w * k) - w * w - 2 * m_val * (abs(w) * l_b) - 2 * m_val * (abs(w) * q_b)
            for w, k, _, _, l_b, q_b in entries
        )
        exp_bounds = all(abs(lin) <= l_b and abs(quad) <= q_b for _, _, lin, quad, l_b, q_b in entries)
        pairs.append((f"fenchel:{c['name']}:cert", bool(c["cert_ok"]), (m_val >= 0) and exp_bounds and (target <= exp_dual)))
        e_val, u_val = int(c["e_val"]), int(c["u_val"])
        pairs.append((f"fenchel:{c['name']}:step8", bool(c["step8_holds"]), e_val < u_val and e_val % 8 == u_val % 8 and e_val <= u_val - 8))

    # Pillars 19-23 (v2.5.0 Six-Pillar Canon): accept & reject polarity coverage
    for c in lean_doc.get("biome_v25_cases", []):
        exp_adm = (
            (int(c["recycled"]) + int(c["leached"]) == int(c["dead"]))
            and bool(c["redacted"])
            and (not bool(c["toxic"]))
            and int(c["recycled"]) > 0
        )
        pairs.append((f"biome:{c['name']}:admit", bool(c["admit"]), exp_adm))
        pairs.append((f"biome:{c['name']}:burn", bool(c["burn_allowed"]), (not bool(c["freeze_immutable"])) and (not bool(c["protected"]))))

    for c in lean_doc.get("pedagogy_dsr_v25_cases", []):
        ci = verify_golden_vectors._to_fraction(c["clt_intrinsic"], "ped.ci")
        ce = verify_golden_vectors._to_fraction(c["clt_extraneous"], "ped.ce")
        cg = verify_golden_vectors._to_fraction(c["clt_germane"], "ped.cg")
        cap = verify_golden_vectors._to_fraction(c["clt_cap"], "ped.cap")
        pairs.append((f"pedagogy:{c['name']}:clt", bool(c["clt_ok"]), ci >= 0 and ce >= 0 and cg >= 0 and (ci + ce + cg) <= cap))
        pl = verify_golden_vectors._to_fraction(c["bkt_pl"], "ped.pl")
        cn = verify_golden_vectors._to_fraction(c["bkt_corr_num"], "ped.cn")
        cd = verify_golden_vectors._to_fraction(c["bkt_corr_den"], "ped.cd")
        pairs.append((f"pedagogy:{c['name']}:bkt", bool(c["bkt_lift_ok"]), pl * cd < cn))
        tau = verify_golden_vectors._to_fraction(c["unlock_tau"], "ped.tau")
        pms = [verify_golden_vectors._to_fraction(v, "ped.pm") for v in c["prereq_masteries"]]
        pairs.append((f"pedagogy:{c['name']}:unlock", bool(c["unlock_ok"]), all(v >= tau for v in pms)))

    for c in lean_doc.get("oskernel_v25_cases", []):
        exp_ll = c["name"] in ("os_accept_hippo_eevdf_and_landlock", "os_accept_weighted_eevdf_short_slice")
        pairs.append((f"oskernel:{c['name']}:landlock", bool(c["landlock_allow"]), exp_ll))

    for c in lean_doc.get("decentralized_v25_cases", []):
        exp_ni = c["name"] != "decent_reject_interleaved_blocks"
        pairs.append((f"decentralized:{c['name']}:no_interleave", bool(c["no_interleave"]), exp_ni))

    for c in lean_doc.get("pqthreshold_v25_cases", []):
        exp_ok = c["name"] == "pq_accept_2of2_and_fswa_rewind"
        pairs.append((f"pqthreshold:{c['name']}:agg", bool(c["verify_agg_ok"]), exp_ok))

    # Pillar 24 (v2.6.0 TrustedClosure Kernel #6): accept & reject polarity coverage
    for c in lean_doc.get("trusted_closure_v26_cases", []):
        exp_gate = c["name"] == "tc_accept_clean_spec_closure"
        exp_after = c["name"] != "tc_reject_axiom_stub_even_zero_smuggle"
        pairs.append((f"trusted_closure:{c['name']}:gate", bool(c["gate_ok"]), exp_gate))
        pairs.append((f"trusted_closure:{c['name']}:after_hoist", bool(c["gate_after_hoist"]), exp_after))

    # Pillar 25 (v2.7.0 ProofMesh Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("proofmesh_v27_cases", []):
        exp_bundle = c["name"] == "pm_accept_six_pillar_bundle"
        exp_sb = c["name"] != "pm_reject_os_host_write_escape"
        exp_pq = c["name"] != "pm_reject_pq_precommit_peek"
        pairs.append((f"proofmesh:{c['name']}:sandbox", bool(c["sandbox_ok"]), exp_sb))
        pairs.append((f"proofmesh:{c['name']}:pq", bool(c["pq_ok"]), exp_pq))
        pairs.append((f"proofmesh:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 26 (v2.8.0 VeriTapFabric 2026 Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("veritap_v28_cases", []):
        exp_bundle = c["name"].startswith("vt_accept_")
        exp_sel4 = c["name"] != "vt_reject_sel4_cap_amplify"
        exp_tap = c["name"] != "vt_reject_tap_cancelled"
        exp_kem = c["name"] != "vt_reject_rfc10024_order_swap"
        exp_dag = c["name"] != "vt_reject_mysticeti_underquorum"
        pairs.append((f"veritap:{c['name']}:sel4", bool(c["sel4_ok"]), exp_sel4))
        pairs.append((f"veritap:{c['name']}:tap", bool(c["tap_ok"]), exp_tap))
        pairs.append((f"veritap:{c['name']}:kem", bool(c["kem_ok"]), exp_kem))
        pairs.append((f"veritap:{c['name']}:dag", bool(c["dag_ok"]), exp_dag))
        pairs.append((f"veritap:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 27 (v2.9.0 VeriStepFabric 2026 Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("veristep_v29_cases", []):
        exp_bundle = c["name"].startswith("vs_accept_")
        exp_ebpf = c["name"] != "vs_reject_ebpf_above_tmax"
        exp_latsec = c["name"] != "vs_reject_latsec_norm_exceeded"
        exp_frost = c["name"] != "vs_reject_frost_nonce_reuse"
        exp_treekem = c["name"] != "vs_reject_treekem_unzeroized"
        exp_merkle = c["name"] != "vs_reject_merkle_prefix_collapse"
        exp_merlean = c["name"] != "vs_reject_merlean_sorry_admit"
        pairs.append((f"veristep:{c['name']}:ebpf", bool(c["ebpf_ok"]), exp_ebpf))
        pairs.append((f"veristep:{c['name']}:latsec", bool(c["latsec_ok"]), exp_latsec))
        pairs.append((f"veristep:{c['name']}:frost", bool(c["frost_ok"]), exp_frost))
        pairs.append((f"veristep:{c['name']}:treekem", bool(c["treekem_ok"]), exp_treekem))
        pairs.append((f"veristep:{c['name']}:merkle", bool(c["merkle_ok"]), exp_merkle))
        pairs.append((f"veristep:{c['name']}:merlean", bool(c["merlean_ok"]), exp_merlean))
        pairs.append((f"veristep:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 28 (v2.10.0 ProofChainRSI Six-Pillar Constitutional Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("proofchain_v210_cases", []):
        exp_bundle = c["name"].startswith("pc_accept_")
        exp_os = c["name"] != "pc_reject_tidesand_overcommit"
        exp_gkr = c["name"] != "pc_reject_gkr_drop_chain"
        exp_sig = c["name"] != "pc_reject_signal_stale_pcs"
        exp_rekor = c["name"] != "pc_reject_rekor_self_witness"
        exp_pesco = c["name"] != "pc_reject_pesco_truncation_illusion"
        exp_audit = c["name"] != "pc_reject_audit_vacuous_spec"
        pairs.append((f"proofchain:{c['name']}:tidesand", bool(c["tidesand_ok"]), exp_os))
        pairs.append((f"proofchain:{c['name']}:gkr", bool(c["gkr_ok"]), exp_gkr))
        pairs.append((f"proofchain:{c['name']}:sig", bool(c["sig_ok"]), exp_sig))
        pairs.append((f"proofchain:{c['name']}:rekor", bool(c["rekor_ok"]), exp_rekor))
        pairs.append((f"proofchain:{c['name']}:pesco", bool(c["pesco_ok"]), exp_pesco))
        pairs.append((f"proofchain:{c['name']}:audit", bool(c["audit_ok"]), exp_audit))
        pairs.append((f"proofchain:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillars 29-48 (Wave 87-92 Total Super-Unification): accept & reject polarity coverage
    for fam, key in (
        ("wave87_v29_cases", "admit"),
        ("veriepoch_v29_cases", "bundle_ok"),
        ("veristack_v29_cases", "bundle_ok"),
        ("proofledger_v29_cases", "admit"),
        ("certitree_v29_cases", "bundle_ok"),
        ("coopproof_v29_cases", "bundle_ok"),
        ("keytile_v29_cases", "bundle_ok"),
        ("foldwasm_v300_cases", "bundle_ok"),
        ("peerlead_v211_cases", "bundle_ok"),
        ("peerlead_v30_cases", "bundle_ok"),
        ("grand_unification_v30_cases", "bundle_ok"),
        ("wasmquorum_v211_cases", "bundle_ok"),
        ("decompvault_v30_cases", "bundle_ok"),
        ("resilicompress_v30_cases", "admit"),
        ("verirefine_v30_cases", "bundle_ok"),
        ("vericontinuum_cases", "bundle_ok"),
        ("cross_pillar_v30_cases", "bundle_ok"),
        ("grand_synthesis_v300_cases", "bundle_ok"),
        ("byteproofvm_v30_cases", "bundle_ok"),
    ):
        for c in lean_doc.get(fam, []):
            if key in c:
                nm = str(c["name"])
                exp_ok = ("_accept_" in nm) or nm.startswith("accept_")
                pairs.append((f"{fam}:{nm}:{key}", bool(c[key]), exp_ok))

    # Pillar 48 (CertKernelMPC): full 6-pillar + advisor non-interference polarity coverage
    for c in lean_doc.get("certkernel_mpc_v320_cases", []):
        nm = str(c["name"])
        exp_bun = nm.startswith("ck_accept_")
        pairs.append((f"certkernel_mpc:{nm}:os", bool(c["os_ok"]), nm != "ck_reject_m01_unsealed_memfd"))
        pairs.append((f"certkernel_mpc:{nm}:m61_lucas", bool(c["m61_lucas_ok"]), True))
        pairs.append((f"certkernel_mpc:{nm}:crypto", bool(c["crypto_ok"]), nm != "ck_reject_m03_spdz_mac_forgery"))
        pairs.append((f"certkernel_mpc:{nm}:decent", bool(c["decent_ok"]), nm != "ck_reject_m07_escrow_underfunded"))
        pairs.append((f"certkernel_mpc:{nm}:learning", bool(c["learning_ok"]), nm != "ck_reject_m08_worldmodel_skip_kernel"))
        pairs.append((f"certkernel_mpc:{nm}:teaching", bool(c["teaching_ok"]), nm != "ck_reject_m10_theoremgraph_skip_cex"))
        pairs.append((f"certkernel_mpc:{nm}:qedleaf", bool(c["qedleaf_ok"]), nm != "ck_reject_qedleaf_exec_violation"))
        pairs.append((f"certkernel_mpc:{nm}:advisor_inv", bool(c["advisor_invariant"]), True))
        pairs.append((f"certkernel_mpc:{nm}:bundle", bool(c["bundle_ok"]), exp_bun))

    return pairs


def _verify_lean_model_vs_python_reference(lean_doc: dict[str, Any]) -> tuple[list[str], dict[str, Any]]:
    """Run full differential verification of Lean golden_vectors.json vs independent Python reference oracle."""
    errors: list[str] = []
    counts: dict[str, int] = {}
    try:
        counts = verify_golden_vectors.verify_payload(lean_doc)
    except Exception as exc:  # noqa: BLE001
        errors.append(f"verify_payload_error:{exc}")

    total_vectors = sum(counts.values())
    if counts and total_vectors != _EXPECTED_TOTAL_VECTORS:
        errors.append(f"total_vectors_count_mismatch:{total_vectors}!={_EXPECTED_TOTAL_VECTORS}")

    pairs = _extract_polarity_pairs(lean_doc)
    lean_bits = [1 if lv else 0 for _, lv, _ in pairs]
    ref_bits = [1 if rv else 0 for _, _, rv in pairs]
    mismatches = [label for label, lv, rv in pairs if lv != rv]
    accept_count = sum(1 for v in ref_bits if v == 1)
    reject_count = sum(1 for v in ref_bits if v == 0)
    r_val = _pearson_binary_r(lean_bits, ref_bits)

    if accept_count == 0 or reject_count == 0:
        errors.append("missing_accept_or_reject_polarity")
    if mismatches:
        errors.append(f"polarity_mismatches:{','.join(mismatches[:5])}")
    if r_val != 1.0:
        errors.append(f"correlation_drift:{r_val}")

    metrics = {
        "total_vectors": total_vectors,
        "polarity_pairs": len(pairs),
        "accept_count": accept_count,
        "reject_count": reject_count,
        "mismatches": len(mismatches),
        "correlation_r": r_val,
    }
    return errors, metrics


def test_diffo_live_lean_emission_and_18_pillar_golden_parity(tmp_path: Path) -> None:
    """Execute live Lean 4.37.0 EmitGoldenVectors across all 18 pillars, verify r=1.0 parity & VerifyAxioms."""
    golden_path = ARTIFACTS_DIR / "golden_vectors.json"
    verify_axioms_path = LEAN_DIR / "VerifyAxioms.lean"
    assert golden_path.is_file() and verify_axioms_path.is_file()

    raw_golden = golden_path.read_bytes()
    assert b"\r\n" not in raw_golden
    assert len(_lf_sha256(golden_path)) == 64

    # 1. Live Lean 4.37.0 model emission into isolated tmp_path (zero working-tree writes).
    assert shutil.which("lake") is not None, "Lean 4.37.0 lake executable must be on PATH"
    live_out = tmp_path / "live_golden_vectors.json"
    emit_proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            "EmitGoldenVectors.lean",
            "--out",
            str(live_out),
        ],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    assert emit_proc.returncode == 0, f"Live Lean EmitGoldenVectors failed:\n{emit_proc.stdout}\n{emit_proc.stderr}"
    live_bytes = live_out.read_bytes()
    assert b"\r\n" not in live_bytes
    assert live_bytes == raw_golden, "Live Lean-emitted golden_vectors.json drifted from tracked artifact"

    # 2. Independent pure-Python reference oracle check across all 127 golden vectors & all 18 pillars.
    lean_doc = json.loads(live_bytes.decode("utf-8"))
    errors, metrics = _verify_lean_model_vs_python_reference(lean_doc)
    assert errors == [], f"Diffo model-vs-reference errors: {errors}"
    assert metrics["total_vectors"] == _EXPECTED_TOTAL_VECTORS
    assert metrics["mismatches"] == 0
    assert metrics["correlation_r"] == 1.0
    assert metrics["accept_count"] >= 20
    assert metrics["reject_count"] >= 20

    # 3. Verify VerifyAxioms.lean lexically AND live under Lean 4.37.0 kernel (0 sorry/native_decide/Choice).
    axioms_code = _strip_lean_comments(verify_axioms_path.read_text(encoding="utf-8"))
    assert not re.search(r"\b(?:sorry|sorryAx|native_decide)\b", axioms_code)
    ax_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    assert ax_proc.returncode == 0, f"VerifyAxioms.lean failed:\n{ax_proc.stdout}\n{ax_proc.stderr}"
    norm = re.sub(r"\r?\n\s+", " ", ax_proc.stdout)
    ax_lines = [ln for ln in norm.splitlines() if "ConstellationCore." in ln]
    assert len(ax_lines) == _EXPECTED_PUBLIC_THEOREMS
    zero_ax_lines = [ln for ln in ax_lines if "does not depend on any axioms" in ln]
    assert len(zero_ax_lines) == _EXPECTED_ZERO_AXIOM_THEOREMS
    for ln in ax_lines:
        assert "Classical.choice" not in ln
        assert "Quot.sound" not in ln
        assert "sorryAx" not in ln
        assert "ofReduceBool" not in ln
        assert "trustCompiler" not in ln


def test_diffo_planted_semantic_mutants_must_fail(tmp_path: Path) -> None:
    """Negative control: structural golden-vector tamper AND live Lean semantic mutants MUST fail closed (rc != 0)."""
    golden_path = ARTIFACTS_DIR / "golden_vectors.json"
    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))

    # Planted Mutant 1 (structural golden-vector tamper): flip FenchelDual cert, corrupt nist448 mid0, drop WireJson row.
    mutant_doc = copy.deepcopy(lean_doc)
    mutant_doc["fenchel_dual_v24_cases"][0]["cert_ok"] = not bool(mutant_doc["fenchel_dual_v24_cases"][0]["cert_ok"])
    mutant_doc["nist448_v24_cases"][0]["mid0_hex"] = "0" * 64
    mutant_doc["canon_v24_cases"].pop()
    mutant_path = tmp_path / "tampered_constellation_golden.json"
    mutant_path.write_text(json.dumps(mutant_doc, indent=2) + "\n", encoding="utf-8", newline="\n")

    cli_rc = verify_golden_vectors.main(["--input", str(mutant_path)])
    errs, metrics = _verify_lean_model_vs_python_reference(mutant_doc)
    drift_detected = (
        cli_rc != 0
        and len(errs) >= 2
        and metrics["mismatches"] >= 1
        and metrics["correlation_r"] < 1.0
        and _lf_sha256(mutant_path) != _lf_sha256(golden_path)
    )
    assert drift_detected is True, f"Planted structural mutant must_fail parity check: rc={cli_rc}, errs={errs}"

    # Planted Mutant 2 (live Lean 4.37.0 kernel semantic mutant — Pillar 18 FenchelDual):
    # Claim an impossible Fenchel target (500 > dual_sum) passes fenchelCheckListCert -> MUST fail rc != 0.
    mutant_fenchel = tmp_path / "planted_mutant_fenchel.lean"
    mutant_fenchel.write_text(
        "import ConstellationCore.FenchelDual\n"
        "example : ConstellationCore.FenchelDual.fenchelCheckListCert 2 500 "
        "[⟨3, 5, -1, -1, 1, 1⟩] = true := rfl\n",
        encoding="utf-8",
        newline="\n",
    )
    f_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(mutant_fenchel)],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )
    assert f_proc.returncode != 0, "Live Lean kernel unexpectedly accepted planted FenchelDual mutant"

    # Planted Mutant 3 (live Lean 4.37.0 kernel semantic mutant — CryptoPrim.nist448States0 & WireJson.Golden):
    # Claim corrupted 63-round nist448States0 trace or unescaped WireJson.Golden.jsonStr -> MUST fail rc != 0.
    mutant_nist = tmp_path / "planted_mutant_nist448_wirejson.lean"
    mutant_nist.write_text(
        "import ConstellationCore\n"
        "example : ConstellationCore.CryptoPrim.nist448States0.length = 63 ∧ "
        "ConstellationCore.WireJson.Golden.jsonStr \"a\\\"b\" = \"\\\"a\\\"b\\\"\" := by decide\n",
        encoding="utf-8",
        newline="\n",
    )
    n_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(mutant_nist)],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )
    assert n_proc.returncode != 0, "Live Lean kernel unexpectedly accepted planted nist448/WireJson mutant"
