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
_EXPECTED_TOTAL_VECTORS = 469
_EXPECTED_PUBLIC_THEOREMS = 1924
_EXPECTED_ZERO_AXIOM_THEOREMS = 1140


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

    # Pillar 27 (v2.9.0 KeyTileFabric 2026 Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("keytile_v29_cases", []):
        exp_bundle = c["name"].startswith("kt_accept_")
        exp_os = c["name"] != "kt_reject_os_missing_ppo_barrier"
        exp_crypto = c["name"] != "kt_reject_crypto_rs_err_above_radius"
        exp_decent = c["name"] != "kt_reject_keyhive_transitive_revoked"
        exp_oss = c["name"] != "kt_reject_rekor_split_view_equivocation"
        exp_learn = c["name"] != "kt_reject_learning_equity_breach"
        pairs.append((f"keytile:{c['name']}:os", bool(c["os_ok"]), exp_os))
        pairs.append((f"keytile:{c['name']}:crypto", bool(c["crypto_ok"]), exp_crypto))
        pairs.append((f"keytile:{c['name']}:decent", bool(c["decent_ok"]), exp_decent))
        pairs.append((f"keytile:{c['name']}:oss", bool(c["oss_ok"]), exp_oss))
        pairs.append((f"keytile:{c['name']}:learn", bool(c["learn_ok"]), exp_learn))
        pairs.append((f"keytile:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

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

    # Pillar 27 (v2.9.0 CoopProof Six-Pillar Cooperative Proof-Market Canon): accept & reject polarity coverage
    for c in lean_doc.get("coopproof_v29_cases", []):
        exp_bundle = c["name"].startswith("cp_accept_")
        exp_os = c["name"] != "cp_reject_os_socket_exfil"
        exp_vrf = c["name"] != "cp_reject_vrf_under_audit"
        exp_fast = c["name"] != "cp_reject_pool_kill_regime"
        exp_soc = c["name"] != "cp_reject_socratic_precommit_peek"
        pairs.append((f"coopproof:{c['name']}:os", bool(c["os_ok"]), exp_os))
        pairs.append((f"coopproof:{c['name']}:vrf", bool(c["vrf_ok"]), exp_vrf))
        pairs.append((f"coopproof:{c['name']}:faster", bool(c["faster_ok"]), exp_fast))
        pairs.append((f"coopproof:{c['name']}:socratic", bool(c["socratic_ok"]), exp_soc))
        pairs.append((f"coopproof:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 27 (v2.9.0 CertiTreeOS Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("certitree_v29_cases", []):
        name = str(c["name"])
        exp_bundle = name.startswith("ct_accept_")
        pairs.append((f"certitree:{name}:os", bool(c["os_ok"]), name != "ct_reject_os_tnum_overlap"))
        pairs.append((f"certitree:{name}:kem", bool(c["kem_ok"]), name != "ct_reject_crypto_zombie_regrowth"))
        pairs.append((f"certitree:{name}:bft", bool(c["bft_ok"]), name != "ct_reject_decent_bft_underquorum"))
        pairs.append((f"certitree:{name}:eproc", bool(c["eproc_ok"]), name != "ct_reject_learning_unverified_receipt"))
        pairs.append((f"certitree:{name}:fading", bool(c["fading_ok"]), name != "ct_reject_teaching_static_policy"))
        pairs.append((f"certitree:{name}:tuf", bool(c["tuf_ok"]), name != "ct_reject_oss_tuf_rollback"))
        pairs.append((f"certitree:{name}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 27 (v2.9.0 ProofLedger Six-Pillar Verifiable Proof-Carrying Ledger): 32 accept/reject vectors
    for c in lean_doc.get("proofledger_v29_cases", []):
        exec_v = [int(x) for x in c["exec_violations"]]
        ledgers_ok = bool(c["logical_axioms_ok"]) and all(x == 0 for x in exec_v)
        exp_qed = bool(c["env_ok"]) and bool(c["all_req_acc"]) and ledgers_ok and not bool(c["disagree"])
        exp_scoped = (int(c["axiom_owner_id"]) == int(c["target_id"])) and bool(c["permitted_suffix"])
        api_mode, alg = str(c["api_mode"]), str(c["alg"])
        exp_sig = (
            ((api_mode == "classicalOnly" and alg == "ecdsaP256")
             or (api_mode == "pqcOnly" and alg in ("mlDsa65", "slhDsaShake128s")))
            and int(c["hash_digest_bytes"]) == 32
            and int(c["raw_pii_bytes"]) == 0
            and not bool(c["external_mu_used"])
        )
        exp_spqr = (
            int(c["spqr_chunks_req"]) >= 1
            and int(c["spqr_chunks_ver"]) >= int(c["spqr_chunks_req"])
            and bool(c["spqr_transcript_bound"])
            and bool(c["spqr_fresh_kdf"])
            and int(c["spqr_stolen_epoch"]) < int(c["spqr_epoch"])
            and int(c["spqr_active_key"]) != int(c["spqr_stolen_key"])
        )
        f1, g1, f2, g2 = [int(x) for x in c["jolt_factors"]]
        sc_g0, sc_g1, sc_claim = [int(x) for x in c["jolt_sumcheck"]]
        w_ts, r_ts = [int(x) for x in c["jolt_ts"]]
        w_val, r_val = [int(x) for x in c["jolt_vals"]]
        exp_jolt = (
            int(c["jolt_table_val"]) == f1 * g1 + f2 * g2
            and int(c["jolt_chunk_k"]) >= 4
            and (sc_g0 + sc_g1 == sc_claim)
            and (w_ts < r_ts)
            and bool(c["jolt_no_intervening"])
            and (r_val == w_val)
            and bool(c["jolt_blindfold_mask"])
            and int(c["jolt_exposed_bytes"]) == 0
        )
        exp_os = (
            int(c["os_pre_digest"]) > 0
            and int(c["os_pre_digest"]) == int(c["os_post_digest"])
            and all(bool(x) for x in c["os_flags"])
        )
        prev_sz, curr_sz = [int(x) for x in c["merkle_sizes"]]
        w_n, q_k, b_byz, sigs_a = [int(x) for x in c["merkle_quorum"]]
        exp_merkle = (
            prev_sz <= curr_sz
            and bool(c["merkle_prefix_valid"])
            and w_n < 2 * q_k
            and q_k <= w_n
            and (b_byz + 1 + w_n) <= 2 * q_k
            and q_k <= sigs_a
        )
        c_r, rev_r = [int(x) for x in c["drill_rounds"]]
        raw_g, max_g = [int(x) for x in c["drill_gains"]]
        exp_teach = (c_r < rev_r) and bool(c["drill_mutant_killed"]) and raw_g > 0 and max_g > 0
        exp_bundle = (
            exp_qed and exp_sig and exp_spqr and exp_jolt and exp_os and exp_merkle and exp_teach
            and bool(c["kernel6_ok"])
        )
        pairs.append((f"proofledger:{c['name']}:qedleaf", bool(c["qedleaf_passed"]), exp_qed))
        pairs.append((f"proofledger:{c['name']}:scoped", bool(c["scoped_match"]), exp_scoped))
        pairs.append((f"proofledger:{c['name']}:sigstore", bool(c["sigstore_ok"]), exp_sig))
        pairs.append((f"proofledger:{c['name']}:spqr", bool(c["spqr_ok"]), exp_spqr))
        pairs.append((f"proofledger:{c['name']}:jolt", bool(c["jolt_ok"]), exp_jolt))
        pairs.append((f"proofledger:{c['name']}:os", bool(c["os_ok"]), exp_os))
        pairs.append((f"proofledger:{c['name']}:merkle", bool(c["merkle_ok"]), exp_merkle))
        pairs.append((f"proofledger:{c['name']}:teaching", bool(c["teaching_ok"]), exp_teach))
        pairs.append((f"proofledger:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 27 (v2.9.0 VeriStack 2026 Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("veristack_v29_cases", []):
        exp_bundle = c["name"].startswith("vs_accept_")
        exp_vf = c["name"] != "vs_reject_verifence_skip_stl"
        exp_la = c["name"] != "vs_reject_latsec_l1_exceeded"
        exp_sp = c["name"] != "vs_reject_spqr_unhealed_compromise"
        exp_jo = c["name"] != "vs_reject_jolt_sumcheck_mismatch"
        exp_cr = c["name"] != "vs_reject_crdt_state_tamper"
        exp_te = c["name"] != "vs_reject_teaching_peek_credit_zero"
        exp_re = c["name"] != "vs_reject_qedleaf_tcb_over_500bps"
        pairs.append((f"veristack:{c['name']}:verifence", bool(c["verifence_ok"]), exp_vf))
        pairs.append((f"veristack:{c['name']}:latsec", bool(c["latsec_ok"]), exp_la))
        pairs.append((f"veristack:{c['name']}:spqr", bool(c["spqr_ok"]), exp_sp))
        pairs.append((f"veristack:{c['name']}:jolt", bool(c["jolt_ok"]), exp_jo))
        pairs.append((f"veristack:{c['name']}:crdt", bool(c["crdt_ok"]), exp_cr))
        pairs.append((f"veristack:{c['name']}:teaching", bool(c["teaching_ok"]), exp_te))
        pairs.append((f"veristack:{c['name']}:release", bool(c["release_ok"]), exp_re))
        pairs.append((f"veristack:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 27 (v2.9.0 VeriEpoch 2026 Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("veriepoch_v29_cases", []):
        cname = str(c["name"])
        exp_bundle = cname.startswith("ve_accept_")
        exp_os = cname not in ("ve_reject_m01_realm_debug_enabled", "ve_reject_m02_wasi_cap_amplify")
        exp_crypto = cname not in ("ve_reject_m04_mls_stale_epoch", "ve_reject_m05_mls_unrotated_pcs")
        exp_dec = cname not in (
            "ve_reject_m06_rfc6962_prefix_collision",
            "ve_reject_m07_c2sp_underquorum",
            "ve_reject_m08_peerdas_undersampled",
        )
        exp_oss = cname != "ve_reject_m09_slsa_smuggled_k6"
        exp_learn = cname != "ve_reject_m03_rlvr_unkilled_mutant"
        exp_teach = cname != "ve_reject_m10_teaching_missing_prereq"
        pairs.append((f"veriepoch:{cname}:os", bool(c["os_ok"]), exp_os))
        pairs.append((f"veriepoch:{cname}:crypto", bool(c["crypto_ok"]), exp_crypto))
        pairs.append((f"veriepoch:{cname}:dec", bool(c["dec_ok"]), exp_dec))
        pairs.append((f"veriepoch:{cname}:oss", bool(c["oss_ok"]), exp_oss))
        pairs.append((f"veriepoch:{cname}:learn", bool(c["learn_ok"]), exp_learn))
        pairs.append((f"veriepoch:{cname}:teach", bool(c["teach_ok"]), exp_teach))
        pairs.append((f"veriepoch:{cname}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 27 (v2.9.0 Wave87Canon Four-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("wave87_v29_cases", []):
        name = str(c["name"])
        exp_bundle = "_accept_" in name
        exp_os = not name.startswith("w87_os_reject_")
        exp_crypto = not name.startswith("w87_crypto_reject_")
        exp_learn = not name.startswith("w87_learn_reject_")
        exp_crdt = not name.startswith("w87_crdt_reject_")
        pairs.append((f"wave87:{name}:os", bool(c["os_ok"]), exp_os))
        pairs.append((f"wave87:{name}:crypto", bool(c["crypto_ok"]), exp_crypto))
        pairs.append((f"wave87:{name}:learning", bool(c["learning_ok"]), exp_learn))
        pairs.append((f"wave87:{name}:crdt", bool(c["crdt_ok"]), exp_crdt))
        pairs.append((f"wave87:{name}:bundle", bool(c["bundle_ok"]), exp_bundle))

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

    # Pillar 36 (v3.0.0 DecompVault Grand Unification Six-Pillar Canon): accept & reject polarity coverage
    for c in lean_doc.get("decompvault_v30_cases", []):
        cname = str(c["name"])
        exp_bundle = cname.startswith("dv_accept_")
        pairs.append((f"decompvault:{cname}:abi", bool(c["abi_ok"]), cname != "dv_reject_abi_oob"))
        pairs.append((f"decompvault:{cname}:oram", bool(c["oram_ok"]), cname != "dv_reject_oram_stale_leaf"))
        pairs.append((f"decompvault:{cname}:tuf", bool(c["tuf_ok"]), cname != "dv_reject_tuf_mix_and_match"))
        pairs.append((f"decompvault:{cname}:learning", bool(c["learning_ok"]), cname != "dv_reject_kst_fringe_skip"))
        pairs.append((f"decompvault:{cname}:bundle", bool(c["bundle_ok"]), exp_bundle))


    # Pillar 36 (PeerLeadFabric)
    for c in lean_doc.get("peerlead_v30_cases", []):
        cname = str(c["name"])
        c00, c01, c10, c11 = int(c["c00"]), int(c["c01"]), int(c["c10"]), int(c["c11"])
        exp_det = 2 * (c00 * c11 - c01 * c10)
        exp_cap = (not bool(c["write_host"])) and (not bool(c["priv_esc"]))
        exp_adm = (
            exp_cap
            and exp_det > 0
            and int(c["n_nodes"]) == 3 * int(c["f_byz"]) + 1
            and int(c["q1"]) >= 2 * int(c["f_byz"]) + 1
            and int(c["q2"]) >= 2 * int(c["f_byz"]) + 1
            and int(c["q_mod"]) > 1
            and (int(c["delta0"]) % int(c["q_mod"])) > 0
        )
        pairs.append((f"peerlead:{cname}:cap_safe", bool(c["cap_safe"]), exp_cap))
        pairs.append((f"peerlead:{cname}:admit", bool(c["admit_ok"]), exp_adm))

    # Pillar 37 (GrandUnification)
    for c in lean_doc.get("grand_unification_v30_cases", []):
        cname = str(c["name"])
        pairs.append((f"grand:{cname}:os", bool(c["os_ok"]), cname != "gu_reject_os_host_write_escape"))
        pairs.append((f"grand:{cname}:crypto", bool(c["crypto_ok"]), cname != "gu_reject_crypto_zombie_regrowth"))
        pairs.append((f"grand:{cname}:decentralized", bool(c["decentralized_ok"]), cname != "gu_reject_decentralized_const_echo"))
        pairs.append((f"grand:{cname}:learning", bool(c["learning_ok"]), cname != "gu_reject_learning_rlvr_unkilled_mutant"))
        pairs.append((f"grand:{cname}:teaching", bool(c["teaching_ok"]), cname != "gu_reject_teaching_static_policy"))
        pairs.append((f"grand:{cname}:opensource", bool(c["opensource_ok"]), cname != "gu_reject_opensource_kernel6_smuggle"))
        pairs.append((f"grand:{cname}:grand", bool(c["grand_ok"]), cname.startswith("gu_accept_")))
    # Pillar 29 (v2.11.0 PeerLeadV2 Dynamic Peer Leadership Six-Pillar Canon)
    for c in lean_doc.get("peerlead_v211_cases", []):
        exp_bundle = c["name"].startswith("pl_accept_")
        pairs.append((f"peerlead:{c['name']}:os", bool(c["os_ok"]), c["name"] != "pl_reject_os_rank_cycle"))
        pairs.append((f"peerlead:{c['name']}:dpss", bool(c["dpss_ok"]), c["name"] != "pl_reject_dpss_d0_mismatch"))
        pairs.append((f"peerlead:{c['name']}:decen", bool(c["decen_ok"]), c["name"] != "pl_reject_liquid_superdelegate"))
        pairs.append((f"peerlead:{c['name']}:learn", bool(c["learn_ok"]), c["name"] != "pl_reject_ca3_echo_zero"))
        pairs.append((f"peerlead:{c['name']}:teach", bool(c["teach_ok"]), c["name"] != "pl_reject_cclt_expertise_reversal"))
        pairs.append((f"peerlead:{c['name']}:oss", bool(c["oss_ok"]), c["name"] != "pl_reject_oss_shadow_bdfl"))
        pairs.append((f"peerlead:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))
    # Pillar 29 (v2.11.0 WasmQuorumCert Six-Pillar Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("wasmquorum_v211_cases", []):
        exp_bundle = c["name"].startswith("wq_accept_")
        exp_os = c["name"] not in ("wq_reject_wasm_mem_wrap", "wq_reject_wasi_dangling_borrow")
        exp_slh = c["name"] != "wq_reject_slhdsa_adrs_confusion"
        exp_sync = c["name"] != "wq_reject_sync_underquorum"
        exp_slash = c["name"] != "wq_reject_eip3076_surround_vote"
        exp_sbom = c["name"] != "wq_reject_spdx_gpl2_apache2"
        exp_kst = c["name"] not in ("wq_reject_kst_out_of_fringe", "wq_reject_kst_peek_cheat")
        pairs.append((f"wasmquorum:{c['name']}:os", bool(c["os_ok"]), exp_os))
        pairs.append((f"wasmquorum:{c['name']}:slh", bool(c["slh_ok"]), exp_slh))
        pairs.append((f"wasmquorum:{c['name']}:sync", bool(c["sync_ok"]), exp_sync))
        pairs.append((f"wasmquorum:{c['name']}:slash", bool(c["slash_ok"]), exp_slash))
        pairs.append((f"wasmquorum:{c['name']}:sbom", bool(c["sbom_ok"]), exp_sbom))
        pairs.append((f"wasmquorum:{c['name']}:kst", bool(c["kst_ok"]), exp_kst))
        pairs.append((f"wasmquorum:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))
    # Pillar 33 (v3.1.0 VeriContinuum Six-Pillar Grand Canon): accept & reject polarity coverage
    for c in lean_doc.get("vericontinuum_cases", []):
        cname = str(c["name"])
        exp_bundle = cname.startswith("vc_accept_")
        pairs.append((f"vericontinuum:{cname}:napi", bool(c["napi_ok"]), cname != "vc_reject_napi_exceed_budget"))
        pairs.append((f"vericontinuum:{cname}:grs", bool(c["grs_ok"]), cname != "vc_reject_grs_zero_divisor"))
        pairs.append((f"vericontinuum:{cname}:noise", bool(c["noise_ok"]), cname != "vc_reject_noise_max_nonce"))
        pairs.append((f"vericontinuum:{cname}:r1cs_shard", bool(c["r1cs_shard_ok"]), cname != "vc_reject_r1cs_unconstrained"))
        pairs.append((f"vericontinuum:{cname}:mcts", bool(c["mcts_ok"]), cname != "vc_reject_mcts_sorryax_exploit"))
        pairs.append((f"vericontinuum:{cname}:fading", bool(c["fading_ok"]), cname != "vc_reject_fading_forget_and_oss_chunk"))
        pairs.append((f"vericontinuum:{cname}:oss", bool(c["oss_ok"]), cname != "vc_reject_fading_forget_and_oss_chunk"))
        pairs.append((f"vericontinuum:{cname}:bundle", bool(c["bundle_ok"]), exp_bundle))
    # Pillar 36 (v3.0.0 VeriRefine Six-Pillar Wave 91 Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("verirefine_v30_cases", []):
        exp_bundle = c["name"].startswith("vr_accept_")
        exp_a2 = c["name"] != "vr_reject_alive2_int_max_wrap"
        exp_ch = c["name"] != "vr_reject_cheri_perm_amplify"
        exp_md = c["name"] != "vr_reject_mldsa_z_exceeds_bound"
        exp_hs = c["name"] != "vr_reject_hotstuff_lock_regression"
        exp_lr = c["name"] != "vr_reject_learning_hole_ax"
        exp_tc = c["name"] != "vr_reject_teaching_peek_attempt"
        pairs.append((f"verirefine:{c['name']}:alive2", bool(c["alive2_ok"]), exp_a2))
        pairs.append((f"verirefine:{c['name']}:cheri", bool(c["cheri_ok"]), exp_ch))
        pairs.append((f"verirefine:{c['name']}:mldsa", bool(c["mldsa_ok"]), exp_md))
        pairs.append((f"verirefine:{c['name']}:hotstuff", bool(c["hotstuff_ok"]), exp_hs))
        pairs.append((f"verirefine:{c['name']}:learning", bool(c["learning_ok"]), exp_lr))
        pairs.append((f"verirefine:{c['name']}:teaching", bool(c["teaching_ok"]), exp_tc))
        pairs.append((f"verirefine:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))
    # Pillar 36 (v3.0.0 FoldWasmProof 5-Domain + Kernel #6 Synthesis): accept & reject polarity coverage
    for c in lean_doc.get("foldwasm_v300_cases", []):
        nm = c["name"]
        exp_bundle = nm.startswith("fw_accept_")
        exp_wasm = nm not in ("fw_reject_wasm_oob_guard_trap", "fw_reject_wasi_dotdot_escape", "fw_reject_wasi_symlink_escape")
        exp_nova = nm not in ("fw_reject_nova_dropped_crossterm", "fw_reject_nova_transcript_tamper")
        exp_simp = nm != "fw_reject_simplex_underquorum"
        exp_zpd = nm != "fw_reject_zpd_precommit_peek"
        exp_slsa = nm != "fw_reject_slsa_unverified_dep"
        pairs.append((f"foldwasm:{nm}:wasm", bool(c["wasm_ok"]), exp_wasm))
        pairs.append((f"foldwasm:{nm}:nova", bool(c["nova_ok"]), exp_nova))
        pairs.append((f"foldwasm:{nm}:simplex", bool(c["simplex_ok"]), exp_simp))
        pairs.append((f"foldwasm:{nm}:zpd", bool(c["zpd_ok"]), exp_zpd))
        pairs.append((f"foldwasm:{nm}:slsa", bool(c["slsa_ok"]), exp_slsa))
        pairs.append((f"foldwasm:{nm}:bundle", bool(c["bundle_ok"]), exp_bundle))
    # Pillar 36 (v3.0.0 ResiliCompress Six-Pillar Convergence): 32 accept/reject polarity cases
    for c in lean_doc.get("resilicompress_v30_cases", []):
        name = str(c["name"])
        dom = str(c["domain"])
        if dom == "ntt":
            q = int(c["q_mod"])
            exp_rc = (
                q >= 2
                and (int(c["c_in"]) % q == int(c["c_out"]) % q)
                and int(c["j_idx"]) == int(c["j_shadow"])
                and int(c["i_idx"]) == int(c["i_shadow"])
                and int(c["fault_delta"]) == 0
            )
        elif dom == "vcmm":
            q = int(c["q_mod"])
            lhs = int(c["c0"]) * int(c["mu_plus"]) + int(c["c1"]) * int(c["mu_minus"])
            rhs = int(c["y0"]) + int(c["y1"]) + int(c["y2"]) + int(c["y3"])
            exp_rc = (
                q >= 2
                and (lhs % q == rhs % q)
                and int(c["i_idx"]) == int(c["i_shadow"])
                and (int(c["sigma_a"]) + int(c["sigma_b"]) <= int(c["sigma_max"]))
            )
        elif dom == "debt":
            sw, pu, pw_new = int(c["sw"]), int(c["pu"]), int(c["pw_new"])
            sw_ref, pu_ref, pw_ref = int(c["sw_ref"]), int(c["pu_ref"]), int(c["pw_ref"])
            exp_rc = (
                sw >= 1
                and pu >= 1
                and pw_new >= 1
                and sw_ref >= 1
                and pu_ref >= 1
                and pw_ref >= 1
                and (pw_new * pw_new * sw_ref * pu_ref < pw_ref * pw_ref * sw * pu)
                and (pw_new < 2 * pw_ref)
            )
        elif dom == "scode":
            exp_rc = (
                bool(c["check_before_fail"])
                and bool(c["edit_applied"])
                and bool(c["check_after_pass"])
                and int(c["acq_ts"]) > int(c["privacy_reset_rho"])
                and int(c["age_days"]) <= 90
                and int(c["perm_delta"]) == 0
                and int(c["secrets_found"]) == 0
                and int(c["eval1_id"]) != int(c["pub_id"])
                and int(c["eval2_id"]) != int(c["pub_id"])
                and int(c["eval1_id"]) != int(c["eval2_id"])
                and bool(c["eval1_pass"])
                and bool(c["eval2_pass"])
            )
        elif dom == "os":
            exp_rc = (
                bool(c["prot_read"])
                and (not bool(c["prot_write"]))
                and bool(c["nnp_enabled"])
                and bool(c["seccomp_arch_ok"])
                and bool(c["rlimit_ok"])
                and bool(c["env_sanitized"])
                and bool(c["sigsegv_caught"])
                and bool(c["abft_clean"])
            )
        elif dom == "quorum":
            f_byz = int(c["f_byz"])
            exp_rc = (
                int(c["n_workers"]) >= 3 * f_byz + 1
                and int(c["t_agree"]) >= f_byz + 1
                and int(c["abft_fail_count"]) == 0
                and int(c["unhashed_deps"]) == 0
                and bool(c["attestation_sig_ok"])
            )
        elif dom == "pedagogy":
            exp_rc = (
                bool(c["gate_passed"])
                and int(c["commit_round"]) < int(c["reveal_round"])
                and bool(c["mutant_caught"])
                and int(c["claimed_gain"]) >= 1
                and int(c["claimed_gain"]) <= int(c["max_gain"])
            )
        else:
            exp_rc = (
                bool(c["ntt_ok"])
                and bool(c["vcmm_ok"])
                and bool(c["debt_ok"])
                and bool(c["scode_ok"])
                and bool(c["os_ok"])
                and bool(c["quorum_ok"])
                and bool(c["pedagogy_ok"])
            )
        pairs.append((f"resilicompress:{name}", bool(c["expected"]), exp_rc))
    # Pillar 36 (v3.0.0 CrossPillarFibration Compositional Meta-Canon): accept & reject polarity coverage
    for c in lean_doc.get("cross_pillar_v30_cases", []):
        exp_bundle = c["name"].startswith("cp36_accept_")
        exp_fiber = c["name"] not in (
            "cp36_reject_host_write_compose",
            "cp36_reject_sel4_cap_breach",
            "cp36_reject_kernel6_smuggle_compose",
            "cp36_reject_pool_taint_compose",
        )
        exp_drill = c["name"] not in (
            "cp36_reject_transport_toxic_detritus",
            "cp36_reject_transport_precommit_peek",
        )
        pairs.append((f"cross_pillar:{c['name']}:fiber", bool(c["fiber_ok"]), exp_fiber))
        pairs.append((f"cross_pillar:{c['name']}:drill", bool(c["drill_ok"]), exp_drill))
        pairs.append((f"cross_pillar:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))
    # Pillar 36 (v3.0.0 GrandSynthesis Six-Mission Grand Unification): accept & 6 per-pillar rejects
    for c in lean_doc.get("grand_synthesis_v300_cases", []):
        cname = str(c["name"])
        exp_bundle = cname == "gs_accept_six_mission_bundle"
        pairs.append((f"grandsynth:{cname}:os", bool(c["os_ok"]), cname != "gs_reject_os_verifence_stl"))
        pairs.append((f"grandsynth:{cname}:learning", bool(c["learning_ok"]), cname != "gs_reject_learning_pesco_ring0"))
        pairs.append((f"grandsynth:{cname}:teaching", bool(c["teaching_ok"]), cname != "gs_reject_teaching_audit_reveal"))
        pairs.append((f"grandsynth:{cname}:crypto", bool(c["crypto_ok"]), cname != "gs_reject_crypto_spqr_partial"))
        pairs.append((f"grandsynth:{cname}:decent", bool(c["decentralized_ok"]), cname != "gs_reject_decentralized_rekor_split"))
        pairs.append((f"grandsynth:{cname}:oss", bool(c["open_source_ok"]), cname != "gs_reject_oss_kernel6_smuggle"))
        pairs.append((f"grandsynth:{cname}:bundle", bool(c["bundle_ok"]), exp_bundle))

    # Pillar 47 (v4.0.0 VeriWorldControl Six-Pillar + Kernel #6 Cross-Canon): accept & reject polarity coverage
    for c in lean_doc.get("veriworld_v40_cases", []):
        exp_joint = c["name"].startswith("vw_accept_")
        exp_bundle = exp_joint or c["name"] == "vw_reject_trusted_closure_smuggle"
        exp_qed = c["name"] != "vw_reject_trusted_closure_smuggle"
        pairs.append((f"veriworld:{c['name']}:bundle", bool(c["bundle_ok"]), exp_bundle))
        pairs.append((f"veriworld:{c['name']}:qed_leaf", bool(c["qed_leaf_ok"]), exp_qed))
        pairs.append((f"veriworld:{c['name']}:joint", bool(c["joint_ok"]), exp_joint))

    # Pillar 48 (ByteProofVM): accept & reject polarity coverage
    for c in lean_doc.get("byteproofvm_v30_cases", []):
        cname = str(c["name"])
        pairs.append((f"byteproofvm:{cname}:bundle", bool(c["bundle_ok"]), cname.startswith("bp_accept_")))

    # Pillar 49 (CertKernelMPC): accept & reject polarity coverage
    for c in lean_doc.get("certkernel_mpc_v320_cases", []):
        cname = str(c["name"])
        pairs.append((f"certkernel_mpc:{cname}:bundle", bool(c["bundle_ok"]), cname.startswith("ck_accept_")))

    # Pillar 50 (CoopPoolReciprocity): accept & reject polarity coverage
    for c in lean_doc.get("cooppool_v400_cases", []):
        cname = str(c["name"])
        pairs.append((f"cooppool:{cname}:bundle", bool(c["bundle_ok"]), cname.startswith("cp47_accept_")))

    # Pillar 51 (UniversalSixPillarBridge): accept & reject polarity coverage
    for c in lean_doc.get("universal_bridge_v40_cases", []):
        cname = str(c["name"])
        pairs.append((f"universal:{cname}:bundle", bool(c["bundle_ok"]), cname.startswith("ub_accept_")))

    # Pillar 52 (RealCodeCvePedagogy): accept & reject polarity coverage
    for c in lean_doc.get("realcode_cve_v40_cases", []):
        cname = str(c["name"])
        exp_rel = cname.startswith("rcve_accept_")
        exp_sess = exp_rel or cname == "rcve_reject_kernel6_smuggle"
        pairs.append((f"realcode_cve:{cname}:session", bool(c["session_ok"]), exp_sess))
        pairs.append((f"realcode_cve:{cname}:release", bool(c["trusted_release_ok"]), exp_rel))

    # Pillar 53 (ProofCarryingExecKernel): accept & 6 single-pillar ablations + K6 smuggle polarity coverage
    for c in lean_doc.get("pcek_v41_cases", []):
        cname = str(c["name"])
        exp_rel = cname == "pcek_accept_canonical_bundle"
        exp_bun = exp_rel or cname == "pcek_reject_trusted_closure_smuggle"
        pairs.append((f"pcek:{cname}:os", bool(c["os_ok"]), cname != "pcek_reject_ablation_1_os_unsealed"))
        pairs.append((f"pcek:{cname}:crypto", bool(c["crypto_ok"]), cname != "pcek_reject_ablation_2_crypto_malleable"))
        pairs.append((f"pcek:{cname}:tlog", bool(c["tlog_ok"]), cname != "pcek_reject_ablation_3_decent_dup_witness"))
        pairs.append((f"pcek:{cname}:learning", bool(c["learning_ok"]), cname != "pcek_reject_ablation_4_learning_missing_prereq"))
        pairs.append((f"pcek:{cname}:teaching", bool(c["teaching_ok"]), cname != "pcek_reject_ablation_5_teaching_skip_cex"))
        pairs.append((f"pcek:{cname}:oss", bool(c["oss_ok"]), cname != "pcek_reject_ablation_6_oss_k6_smuggle"))
        pairs.append((f"pcek:{cname}:bundle", bool(c["bundle_ok"]), exp_bun))
        pairs.append((f"pcek:{cname}:release", bool(c["trusted_release_ok"]), exp_rel))

    # Pillar 53 Wave 94 Palomar 8/8 crypto/Merkle/VM/Triple-Jail polarity coverage
    for c in lean_doc.get("pcek_v41_crypto_vm_cases", []):
        cname = str(c["name"])
        if cname == "pcek_v41_ed25519_basepoint_strict_admit":
            pairs.append((f"pcek_cvm:{cname}:basepoint", bool(c["basepoint_on_curve"]), True))
            pairs.append((f"pcek_cvm:{cname}:perturbed", bool(c["perturbed_on_curve"]), False))
            pairs.append((f"pcek_cvm:{cname}:strict_canon", bool(c["strict_admit_canonical"]), True))
            pairs.append((f"pcek_cvm:{cname}:strict_mall_s", bool(c["strict_admit_malleable_s"]), False))
            pairs.append((f"pcek_cvm:{cname}:strict_noncan_y", bool(c["strict_admit_noncanon_y"]), False))
        elif cname == "pcek_v41_rfc6962_merkle_inclusion_and_tamper":
            pairs.append((f"pcek_cvm:{cname}:leaf0", bool(c["verify_leaf0_ok"]), True))
            pairs.append((f"pcek_cvm:{cname}:leaf1", bool(c["verify_leaf1_ok"]), True))
            pairs.append((f"pcek_cvm:{cname}:tamper", bool(c["verify_tamper_ok"]), False))
        elif cname == "pcek_v41_vm_prog1_prog2_and_zero_fuel":
            pairs.append((f"pcek_cvm:{cname}:prog1", c["prog1_tag"] == "ok" and int(c["prog1_val"]) == 42, True))
            pairs.append((f"pcek_cvm:{cname}:prog2", c["prog2_tag"] == "ok" and int(c["prog2_val"]) == 184, True))
            pairs.append((f"pcek_cvm:{cname}:zero_fuel_ok", c["zero_fuel_tag"] == "ok", False))
        elif cname == "pcek_v41_triple_jail_and_palomar8_master":
            pairs.append((f"pcek_cvm:{cname}:triple_canon", bool(c["triple_jail_canon_ok"]), True))
            pairs.append((f"pcek_cvm:{cname}:triple_noll", bool(c["triple_jail_no_landlock_ok"]), False))
            pairs.append((f"pcek_cvm:{cname}:pal8_canon", bool(c["palomar8_canon_ok"]), True))
            pairs.append((f"pcek_cvm:{cname}:pal8_k8vac", bool(c["palomar8_k8_vacuity_ok"]), False))
            pairs.append((f"pcek_cvm:{cname}:master_canon", bool(c["master_canon_ok"]), True))
            pairs.append((f"pcek_cvm:{cname}:master_k8vac", bool(c["master_k8_vacuity_ok"]), False))

    # Pillar 55 (v4.3.0 CertifiedSparseKvSkip): accept & reject polarity coverage
    for c in lean_doc.get("sparse_kv_v43_cases", []):
        cname = str(c["name"])
        if cname == "sk_v43_seed_and_omitted_mass":
            pairs.append((f"sparse_kv:{cname}:bound", bool(c["bound_holds"]), True))
        elif cname == "sk_v43_cauchy_schwarz_page_envelope":
            pairs.append((f"sparse_kv:{cname}:cs", bool(c["cs_holds"]), True))
        elif cname == "sk_v43_gate_canonical_modes":
            pairs.append((f"sparse_kv:{cname}:skip_admit", bool(c["skip_admit"]), True))
            pairs.append((f"sparse_kv:{cname}:dense_skip", bool(c["dense_skip_admit"]), False))
            pairs.append((f"sparse_kv:{cname}:dense_exec", bool(c["dense_exec_admit"]), True))
            pairs.append((f"sparse_kv:{cname}:part_skip", bool(c["partial_skip_admit"]), False))
            pairs.append((f"sparse_kv:{cname}:part_exec", bool(c["partial_exec_admit"]), True))
        elif cname == "sk_v43_gate_ablations_unseeded_gqa_card":
            pairs.append((f"sparse_kv:{cname}:ab1", bool(c["ab1_unseeded"]), False))
            pairs.append((f"sparse_kv:{cname}:ab2", bool(c["ab2_existential_gqa"]), False))
            pairs.append((f"sparse_kv:{cname}:ab3", bool(c["ab3_dropped_card"]), False))
        elif cname == "sk_v43_gate_ablations_ballot_lanes_k8":
            pairs.append((f"sparse_kv:{cname}:ab4", bool(c["ab4_nonzero_ballot"]), False))
            pairs.append((f"sparse_kv:{cname}:ab5", bool(c["ab5_bad_lanes"]), False))
            pairs.append((f"sparse_kv:{cname}:ab6", bool(c["ab6_k8_vacuity"]), False))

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
    assert re.search(r"\b(?:sorry|sorryAx|native_decide)\b", axioms_code) is None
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

    # Planted Mutant 4 (live Lean 4.37.0 kernel semantic mutant — Pillar 53 ProofCarryingExecKernel):
    # Claim unsealed OS sandbox passes pcekBundleAdmit -> MUST fail rc != 0.
    mutant_pcek = tmp_path / "planted_mutant_pcek.lean"
    mutant_pcek.write_text(
        "import ConstellationCore.ProofCarryingExecKernel\n"
        "open ConstellationCore.ProofCarryingExecKernel\n"
        "example : pcekBundleAdmit { canonicalPcekBundle with os := { canonicalPcekBundle.os with seals := 7 } } = true := by decide\n",
        encoding="utf-8",
        newline="\n",
    )
    p_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(mutant_pcek)],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )
    assert p_proc.returncode != 0, "Live Lean kernel unexpectedly accepted planted Pillar 53 PCEK mutant"

    # Planted Mutant 5 (live Lean 4.37.0 kernel semantic mutant — Wave 94 Ed25519 + Palomar 8/8):
    # Claim malleable scalar s = ED25519_L or nonzero K8 vacuity passes -> MUST fail rc != 0.
    mutant_pcek_w94 = tmp_path / "planted_mutant_pcek_w94.lean"
    mutant_pcek_w94.write_text(
        "import ConstellationCore.ProofCarryingExecKernel\n"
        "open ConstellationCore.ProofCarryingExecKernel\n"
        "example : ed25519StrictAdmit ED25519_BY ED25519_L = true := by decide\n",
        encoding="utf-8",
        newline="\n",
    )
    p2_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(mutant_pcek_w94)],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )
    assert p2_proc.returncode != 0, "Live Lean kernel unexpectedly accepted planted Wave 94 Ed25519 mutant"

    # Planted Mutant 6 (live Lean 4.37.0 kernel semantic mutant — Pillar 55 CertifiedSparseKvSkip):
    # Claim unseeded Split-K max passes sparseKvSkipAdmit -> MUST fail rc != 0.
    mutant_sk = tmp_path / "planted_mutant_sparse_kv_p55.lean"
    mutant_sk.write_text(
        "import ConstellationCore.CertifiedSparseKvSkip\n"
        "open ConstellationCore.CertifiedSparseKvSkip\n"
        "example : sparseKvSkipAdmit { canonicalSparseKvSkipState with seedIsSubset := false } = true := by decide\n",
        encoding="utf-8",
        newline="\n",
    )
    sk_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(mutant_sk)],
        cwd=str(LEAN_DIR),
        env=_base_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )
    assert sk_proc.returncode != 0, "Live Lean kernel unexpectedly accepted planted Pillar 55 CertifiedSparseKvSkip mutant"
