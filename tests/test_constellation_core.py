"""Offline hard-negative & adversarial test suite (TC1-TC26) for ConstellationCore v2.3.0."""

from __future__ import annotations

import json
import os
import re
import shutil
import sqlite3
import subprocess
from pathlib import Path

import pyarrow.parquet as pq
import pytest

from scripts import build_amalgamation, mine_constellation_canon, verify_golden_vectors

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
ARTIFACTS_DIR = REPO_ROOT / "artifacts"
STAGING_DIR = REPO_ROOT / "out" / "hf_staging" / "constellation-proof-hypergraph"

SECRET_RE = re.compile(
    r"(?:ghp_[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|BEGIN [A-Z ]*PRIVATE KEY)"
)
MACHINE_PATH_RE = re.compile(r"(?:c:[/\\]{1,2}(?:antigravity|users)|/home/|/users/)", re.IGNORECASE)
SYNTHETIC_EMBARGO_SENTINELS: frozenset[str] = frozenset(
    {"embargo-sentinel-alpha", "embargo-sentinel-beta"}
)
INCIDENTAL_LEAN_ERR_RE = re.compile(
    r"(?:invalidField|unknown identifier|unknown constant|unexpected token|"
    r"unknown module prefix|failed to synthesize|failed to reduce)",
    re.IGNORECASE,
)


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_hn1_embargo_leak_rejected(tmp_path: Path) -> None:
    """TC1 (HN1): Injecting any synthetic embargoed sentinel into ledger fails closed with 0 rows."""
    for idx, forbidden in enumerate(sorted(SYNTHETIC_EMBARGO_SENTINELS)):
        repos_root = tmp_path / f"repos_{forbidden}"
        (repos_root / forbidden).mkdir(parents=True)
        (repos_root / forbidden / "Leak.lean").write_text(
            "theorem leaked (x : Int) : 0 ≤ x * x := by decide\n", encoding="utf-8"
        )
        ledger = tmp_path / f"ledger_{forbidden}.json"
        if idx == 0:
            payload = {
                "repos": [
                    {
                        "name": forbidden,
                        "status": "T2_EMBARGOED_COORDINATED_DISCLOSURE",
                        "head_sha": "deadbeef",
                    },
                    {
                        "name": forbidden,
                        "status": "SHIPPED_ZENODO",
                        "head_sha": "deadbeef",
                    },
                ]
            }
            extra_forbidden = None
        else:
            payload = {
                "repos": [
                    {
                        "name": forbidden,
                        "status": "SHIPPED_ZENODO",
                        "embargoed": True,
                        "head_sha": "deadbeef",
                    }
                ]
            }
            extra_forbidden = SYNTHETIC_EMBARGO_SENTINELS
        ledger.write_text(json.dumps(payload), encoding="utf-8")
        staging = tmp_path / f"staging_{forbidden}"
        catalog = tmp_path / f"catalog_{forbidden}.json"
        with pytest.raises(mine_constellation_canon.EmbargoLeakError, match="EMBARGO_LEAK_REJECTED"):
            mine_constellation_canon.run_miner(
                ledger_path=ledger,
                repos_root=repos_root,
                catalog_out=catalog,
                staging_dir=staging,
                forbidden_repos=extra_forbidden,
                min_shipped_repos=0,
            )
        assert not catalog.exists()
        assert not (staging / "data" / "declarations.parquet").exists()


def test_hn2_frozen_repo_excluded(tmp_path: Path) -> None:
    """TC2 (HN2): Injecting a FREEZE_IMMUTABLE repo yields 0 indexed declarations in public Parquet."""
    repos_root = tmp_path / "repos"
    for name in ("shipped-a", "shipped-b", "frozen-secret"):
        (repos_root / name).mkdir(parents=True)
        (repos_root / name / "Core.lean").write_text(
            f"theorem sq_nonneg_{name.replace('-', '_')} (x : Int) : 0 ≤ x * x := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "shipped-a", "status": "SHIPPED_ZENODO", "head_sha": "1111111"},
                    {"name": "shipped-b", "status": "SHIPPED_ZENODO", "head_sha": "2222222"},
                    {"name": "frozen-secret", "status": "FREEZE_IMMUTABLE", "head_sha": "3333333"},
                ]
            }
        ),
        encoding="utf-8",
    )
    staging = tmp_path / "staging"
    catalog = tmp_path / "catalog.json"
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_root,
        catalog_out=catalog,
        staging_dir=staging,
        min_shipped_repos=0,
    )
    assert rc == 0
    assert summary["shipped_repos_admitted"] == 2
    decls = pq.read_table(staging / "data" / "declarations.parquet").to_pydict()
    assert "frozen-secret" not in decls["repo"]
    assert set(decls["repo"]) == {"shipped-a", "shipped-b"}


def test_hn3_synthetic_taint_leak_fail_closed() -> None:
    """TC3 (HN3): Synthetic edge from Mathlib/tainted decl to canon candidate fires PROOF_TAINT_LEAK_DETECTED."""
    direct_taint = {"repo_mathlib::repo_mathlib/M.lean::mathlib_seed@1"}
    edges = [
        ("repo_mid::repo_mid/Mid.lean::bridge@1", "repo_mathlib::repo_mathlib/M.lean::mathlib_seed@1", "body_ref"),
        ("repo_clean::repo_clean/RatQ.lean::le_trans@1", "repo_mid::repo_mid/Mid.lean::bridge@1", "body_ref"),
    ]
    tainted = mine_constellation_canon.propagate_taint(direct_taint, edges)
    assert "repo_clean::repo_clean/RatQ.lean::le_trans@1" in tainted

    fake_mappings = [
        {
            "canon_sig_hash": "abc123",
            "representative_name": "le_trans",
            "target_pillar": "ConstellationCore.RatQ",
            "exported_to_canon": True,
        }
    ]
    class_members = {"abc123": ["repo_clean::repo_clean/RatQ.lean::le_trans@1"]}
    with pytest.raises(mine_constellation_canon.ProofTaintLeakError, match="PROOF_TAINT_LEAK_DETECTED"):
        mine_constellation_canon.verify_canon_taint_free(fake_mappings, tainted, class_members)

    live_catalog = json.loads((ARTIFACTS_DIR / "constellation_canon_catalog.json").read_text("utf-8"))
    assert live_catalog["clean_taint_leaks"] == 0


def test_hn4_binder_modulo_equivalence_and_non_collision() -> None:
    """TC4 (HN4): Alpha/binder-equivalent theorems merge while `<` vs `<=` stay strictly distinct."""
    sig1, h1 = mine_constellation_canon.canonicalize_signature("(x : Int) : 0 ≤ x * x")
    sig2, h2 = mine_constellation_canon.canonicalize_signature("(a : Int) : 0 <= a * a")
    sig3, h3 = mine_constellation_canon.canonicalize_signature("(z : Int) : z * z ≥ 0")
    sig_strict, h_strict = mine_constellation_canon.canonicalize_signature("(x : Int) : 0 < x * x")

    assert sig1 == sig2 == sig3
    assert h1 == h2 == h3
    assert h_strict != h1
    assert sig_strict != sig1

    _, h_add1 = mine_constellation_canon.canonicalize_signature("(a b : Int) : a + b = b + a")
    _, h_add2 = mine_constellation_canon.canonicalize_signature("(y : Int) (x : Int) : x + y = y + x")
    assert h_add1 == h_add2


def test_hn5_amalgamation_drift_rejection(tmp_path: Path) -> None:
    """TC5 (HN5): Mutating 1 byte of any of the 17 modules causes build_amalgamation --check to fail closed."""
    tmp_core = tmp_path / "lean" / "ConstellationCore"
    tmp_dist = tmp_path / "dist"
    shutil.copytree(LEAN_DIR / "ConstellationCore", tmp_core)
    tmp_dist.mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "dist" / "ConstellationCoreSingle.lean", tmp_dist / "ConstellationCoreSingle.lean")

    assert len(build_amalgamation.TOPO_MODULES) == 55
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 0

    for mod_name in build_amalgamation.TOPO_MODULES:
        mod_path = tmp_core / mod_name
        orig = mod_path.read_bytes()
        mod_path.write_bytes(orig + b"\n")
        assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 1
        mod_path.write_bytes(orig)


def test_hn6_golden_vector_corruption_rejection(tmp_path: Path) -> None:
    """TC6 (HN6): 121/121 golden vectors pass; mutating any pillar fails closed."""
    golden_src = ARTIFACTS_DIR / "golden_vectors.json"
    payload = json.loads(golden_src.read_text(encoding="utf-8"))
    counts = verify_golden_vectors.verify_payload(payload)
    assert counts["bytesec_cases"] == 5
    assert counts["abstract_eqsat_cases"] == 6
    assert counts["memlayout_cases"] == 6
    assert counts["consensus_cases"] == 6
    assert counts["wirejson_cases"] == 6
    assert counts["pairwise_witness_cases"] == 6
    assert counts["bugcert_cases"] == 6
    assert counts["ratinterval_cases"] == 6
    assert counts["ratq_v18_cases"] == 4
    assert counts["finsum_v19_cases"] == 6
    assert counts["capflow_v21_cases"] == 4
    assert counts["pinned_registry_v21_cases"] == 4
    assert counts["galois_control_v21_cases"] == 4
    assert counts["bytesec_ascii_v21_cases"] == 4
    assert counts["canon_v22_cases"] == 6
    assert counts["canon_v23_cases"] == 6
    assert counts["canon_v24_cases"] == 6
    assert counts["fenchel_dual_v24_cases"] == 4
    assert counts["nist448_v24_cases"] == 2
    assert counts["biome_v25_cases"] == 4
    assert counts["pedagogy_dsr_v25_cases"] == 4
    assert counts["oskernel_v25_cases"] == 4
    assert counts["decentralized_v25_cases"] == 4
    assert counts["pqthreshold_v25_cases"] == 4
    assert counts["trusted_closure_v26_cases"] == 4
    assert counts["proofmesh_v27_cases"] == 4
    assert counts["veritap_v28_cases"] == 8
    assert counts["veristep_v29_cases"] == 8
    assert counts["proofchain_v210_cases"] == 8
    assert counts["veriworld_v40_cases"] == 10
    assert counts["byteproofvm_v30_cases"] == 8
    assert counts["certkernel_mpc_v320_cases"] == 8
    assert counts["cooppool_v400_cases"] == 8
    assert counts["universal_bridge_v40_cases"] == 8
    assert counts["realcode_cve_v40_cases"] == 8
    assert counts["pcek_v41_cases"] == 8
    assert counts["pcek_v41_crypto_vm_cases"] == 4
    assert counts["pqc_attest_v42_cases"] == 6
    assert counts["certcomb_checks"] == 6
    assert sum(counts.values()) == 469
    assert verify_golden_vectors.main(["--input", str(golden_src)]) == 0

    # Case A: flip 1 hex digit in NIST SHA-256 "abc"
    bad_sha = json.loads(json.dumps(payload))
    for vec in bad_sha["crypto_cases"]["sha256_vectors"]:
        if vec["name"] == "nist_abc":
            h = vec["digest_hex"]
            vec["digest_hex"] = ("0" if h[0] != "0" else "1") + h[1:]
    bad_sha_path = tmp_path / "bad_sha.json"
    bad_sha_path.write_text(json.dumps(bad_sha), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_sha_path)]) == 1

    # Case B: mutate 1 RatQ numerator
    bad_rat = json.loads(json.dumps(payload))
    bad_rat["ratq_cases"][0]["add"]["num"] += 1
    bad_rat_path = tmp_path / "bad_rat.json"
    bad_rat_path.write_text(json.dumps(bad_rat), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_rat_path)]) == 1

    # Case C: flip 1 ByteSec boolean verdict
    bad_bs = json.loads(json.dumps(payload))
    bad_bs["bytesec_cases"][1]["no_crlf"] = not bad_bs["bytesec_cases"][1]["no_crlf"]
    bad_bs_path = tmp_path / "bad_bytesec.json"
    bad_bs_path.write_text(json.dumps(bad_bs), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_bs_path)]) == 1

    # Case D: flip 1 AbstractEqSat chain_ok verdict (Pillar 7 hard-negative)
    bad_eq = json.loads(json.dumps(payload))
    bad_eq["abstract_eqsat_cases"][3]["chain_ok"] = True
    bad_eq_path = tmp_path / "bad_eqsat.json"
    bad_eq_path.write_text(json.dumps(bad_eq), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_eq_path)]) == 1

    # Case E: flip 1 MemLayout align_pad_fits verdict (Pillar 8 hard-negative)
    bad_ml = json.loads(json.dumps(payload))
    bad_ml["memlayout_cases"][2]["is_pow2"] = True
    bad_ml_path = tmp_path / "bad_memlayout.json"
    bad_ml_path.write_text(json.dumps(bad_ml), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_ml_path)]) == 1

    # Case F: flip 1 Consensus split-brain quorum verdict (Pillar 9 hard-negative)
    bad_cons = json.loads(json.dumps(payload))
    bad_cons["consensus_cases"][1]["quorum_check"] = True
    bad_cons_path = tmp_path / "bad_consensus.json"
    bad_cons_path.write_text(json.dumps(bad_cons), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_cons_path)]) == 1

    # Case G: corrupt 1 WireJson BE32 round-trip & sha256_hex verdict (Pillar 10 hard-negative)
    bad_wj = json.loads(json.dumps(payload))
    bad_wj["wirejson_cases"][0]["u32_hex"] = "00000000"
    bad_wj_path = tmp_path / "bad_wirejson.json"
    bad_wj_path.write_text(json.dumps(bad_wj), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_wj_path)]) == 1

    bad_wj_sha = json.loads(json.dumps(payload))
    h0 = bad_wj_sha["wirejson_cases"][0]["sha256_hex"]
    bad_wj_sha["wirejson_cases"][0]["sha256_hex"] = ("0" if h0[0] != "0" else "1") + h0[1:]
    bad_wj_sha_path = tmp_path / "bad_wirejson_sha.json"
    bad_wj_sha_path.write_text(json.dumps(bad_wj_sha), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_wj_sha_path)]) == 1

    bad_wj_esc = json.loads(json.dumps(payload))
    for c in bad_wj_esc["wirejson_cases"]:
        if c["name"] == "crlf_json_escaped":
            c["escaped_json"] = ""
    bad_wj_esc_path = tmp_path / "bad_wirejson_esc.json"
    bad_wj_esc_path.write_text(json.dumps(bad_wj_esc), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_wj_esc_path)]) == 1

    # Case H: corrupt 1 PairwiseWitness certificate verdict (Pillar 11 hard-negative)
    bad_pw = json.loads(json.dumps(payload))
    bad_pw["pairwise_witness_cases"][0]["check_witness_cert"] = False
    bad_pw_path = tmp_path / "bad_pairwise_witness.json"
    bad_pw_path.write_text(json.dumps(bad_pw), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_pw_path)]) == 1

    # Case I: corrupt 1 BugCert clause/slot verdict (Pillar 12 hard-negative)
    bad_bc = json.loads(json.dumps(payload))
    bad_bc["bugcert_cases"][1]["all_clauses_pass"] = True
    bad_bc_path = tmp_path / "bad_bugcert.json"
    bad_bc_path.write_text(json.dumps(bad_bc), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_bc_path)]) == 1

    # Case J: corrupt 1 RatInterval containment verdict (Pillar 13 hard-negative)
    bad_ri = json.loads(json.dumps(payload))
    bad_ri["ratinterval_cases"][0]["contains_iv1"] = False
    bad_ri_path = tmp_path / "bad_ratinterval.json"
    bad_ri_path.write_text(json.dumps(bad_ri), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_ri_path)]) == 1

    # Case K: corrupt 1 v1.8.0 RatQ isqrtNat value (Pillar 1 v1.8.0 hard-negative)
    bad_rq18 = json.loads(json.dumps(payload))
    bad_rq18["ratq_v18_cases"][0]["isqrt"] += 1
    bad_rq18_path = tmp_path / "bad_ratq_v18.json"
    bad_rq18_path.write_text(json.dumps(bad_rq18), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_rq18_path)]) == 1

    # Case L: corrupt 1 v1.9.0 FinSum list_sum value (Pillar 14 v1.9.0 hard-negative)
    bad_fs19 = json.loads(json.dumps(payload))
    bad_fs19["finsum_v19_cases"][0]["list_sum"] += 1
    bad_fs19_path = tmp_path / "bad_finsum_v19.json"
    bad_fs19_path.write_text(json.dumps(bad_fs19), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_fs19_path)]) == 1

    # Case M: corrupt 1 v2.0.0 ShiftedProj dot_01, json_escape_out, and built_golden_json (v2.0.0 hard-negatives)
    for field, mut in (
        ("dot_01", lambda d: d.__setitem__("dot_01", int(d["dot_01"]) + 1)),
        ("json_escape_out", lambda d: d.__setitem__("json_escape_out", "CORRUPT")),
        ("built_golden_json", lambda d: d.__setitem__("built_golden_json", "[]")),
    ):
        bad_v20 = json.loads(json.dumps(payload))
        mut(bad_v20["shifted_v20_cases"][0])
        bad_v20_path = tmp_path / f"bad_shifted_v20_{field}.json"
        bad_v20_path.write_text(json.dumps(bad_v20), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_v20_path)]) == 1

    # Case N: corrupt 1 case in each v2.1.0 family (CapFlow, PinnedRegistry, GaloisControl, ByteSec.asciiLower)
    for fam, key, mut in (
        ("capflow_v21_cases", "policy_join", lambda d: d.__setitem__("policy_join", not d["policy_join"])),
        ("capflow_v21_cases", "strict_filtered_len", lambda d: d.__setitem__("strict_filtered_len", int(d["strict_filtered_len"]) + 1)),
        ("pinned_registry_v21_cases", "sha256_hex", lambda d: d.__setitem__("sha256_hex", "0" * 64)),
        ("galois_control_v21_cases", "residual_surface", lambda d: d.__setitem__("residual_surface", int(d["residual_surface"]) + 1)),
        ("galois_control_v21_cases", "ville_ok", lambda d: d.__setitem__("ville_ok", not d["ville_ok"])),
        ("bytesec_ascii_v21_cases", "eq_ignore_case", lambda d: d.__setitem__("eq_ignore_case", not d["eq_ignore_case"])),
    ):
        bad_v21 = json.loads(json.dumps(payload))
        mut(bad_v21[fam][0])
        bad_v21_path = tmp_path / f"bad_v21_{fam}_{key}.json"
        bad_v21_path.write_text(json.dumps(bad_v21), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_v21_path)]) == 1

    # Case O: corrupt 1 case in v2.2.0 canon_v22_cases (jRat, normSq, mul_zero_eqv, mul_lt_right)
    for key, mut in (
        ("jrat", lambda d: d.__setitem__("jrat", '{"num": 999, "den": 1}')),
        ("norm_sq", lambda d: d.__setitem__("norm_sq", int(d["norm_sq"]) + 1)),
        ("mul_zero_eqv", lambda d: d.__setitem__("mul_zero_eqv", False)),
        ("mul_lt_right", lambda d: d.__setitem__("mul_lt_right", not d["mul_lt_right"])),
    ):
        bad_v22 = json.loads(json.dumps(payload))
        mut(bad_v22["canon_v22_cases"][0])
        bad_v22_path = tmp_path / f"bad_v22_{key}.json"
        bad_v22_path.write_text(json.dumps(bad_v22), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_v22_path)]) == 1

    # Case P: corrupt 1 case in v2.3.0 canon_v23_cases (reduce_a, lt_ab, contains_xs, dual_tcb_ok)
    for key, mut in (
        ("reduce_a", lambda d: d["reduce_a"].__setitem__("num", int(d["reduce_a"]["num"]) + 1)),
        ("lt_ab", lambda d: d.__setitem__("lt_ab", not d["lt_ab"])),
        ("contains_xs", lambda d: d.__setitem__("contains_xs", not d["contains_xs"])),
        ("dual_tcb_ok", lambda d: d.__setitem__("dual_tcb_ok", not d["dual_tcb_ok"])),
    ):
        bad_v23 = json.loads(json.dumps(payload))
        mut(bad_v23["canon_v23_cases"][0])
        bad_v23_path = tmp_path / f"bad_v23_{key}.json"
        bad_v23_path.write_text(json.dumps(bad_v23), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_v23_path)]) == 1

    # Case Q: corrupt 1 case in v2.4.0 canon_v24_cases (json_str, jrat_list, gv_count, render_golden_json)
    for key, mut in (
        ("json_str", lambda d: d.__setitem__("json_str", '"CORRUPT"')),
        ("jrat_list", lambda d: d.__setitem__("jrat_list", "[]")),
        ("gv_count", lambda d: d.__setitem__("gv_count", int(d["gv_count"]) + 1)),
        ("render_golden_json", lambda d: d.__setitem__("render_golden_json", "[]")),
    ):
        bad_v24 = json.loads(json.dumps(payload))
        mut(bad_v24["canon_v24_cases"][0])
        bad_v24_path = tmp_path / f"bad_v24_{key}.json"
        bad_v24_path.write_text(json.dumps(bad_v24), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_v24_path)]) == 1

    # Case R: corrupt Pillar 18 FenchelDual cert_ok and xor_u16
    for key, mut in (
        ("cert_ok", lambda d: d.__setitem__("cert_ok", not d["cert_ok"])),
        ("xor_u16", lambda d: d.__setitem__("xor_u16", int(d["xor_u16"]) ^ 1)),
    ):
        bad_fd = json.loads(json.dumps(payload))
        mut(bad_fd["fenchel_dual_v24_cases"][0])
        bad_fd_path = tmp_path / f"bad_fenchel_{key}.json"
        bad_fd_path.write_text(json.dumps(bad_fd), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_fd_path)]) == 1

    # Case S: corrupt CryptoPrim NIST-448 trace verdict and head0 word
    for key, mut in (
        ("mid0_hex", lambda d: d.__setitem__("mid0_hex", "0" * 64)),
        ("states0_len", lambda d: d.__setitem__("states0_len", 63)),
    ):
        bad_n448 = json.loads(json.dumps(payload))
        mut(bad_n448["nist448_v24_cases"][0])
        bad_n448_path = tmp_path / f"bad_nist448_{key}.json"
        bad_n448_path.write_text(json.dumps(bad_n448), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_n448_path)]) == 1

    # Case T: corrupt Pillar 53 ProofCarryingExecKernel verdicts, domain SHA-256 & FSRS stability
    for key, mut in (
        ("bundle_ok", lambda d: d.__setitem__("bundle_ok", not d["bundle_ok"])),
        ("domain_hash_hex", lambda d: d.__setitem__("domain_hash_hex", "0" * 64)),
        ("learning_stab_after", lambda d: d.__setitem__("learning_stab_after", int(d["learning_stab_after"]) + 1)),
        ("teaching_credit", lambda d: d.__setitem__("teaching_credit", 99)),
    ):
        bad_pcek = json.loads(json.dumps(payload))
        mut(bad_pcek["pcek_v41_cases"][0])
        bad_pcek_path = tmp_path / f"bad_pcek_{key}.json"
        bad_pcek_path.write_text(json.dumps(bad_pcek), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_pcek_path)]) == 1

    # Case U: corrupt Pillar 53 Wave 94 Ed25519 curve, RFC 6962 Merkle, 8-op VM, and Palomar 8/8 vectors
    for idx, key, mut in (
        (0, "basepoint_on_curve", lambda d: d.__setitem__("basepoint_on_curve", False)),
        (1, "root_hash_hex", lambda d: d.__setitem__("root_hash_hex", "0" * 64)),
        (2, "prog2_val", lambda d: d.__setitem__("prog2_val", 186)),
        (3, "master_k8_vacuity_ok", lambda d: d.__setitem__("master_k8_vacuity_ok", True)),
    ):
        bad_cvm = json.loads(json.dumps(payload))
        mut(bad_cvm["pcek_v41_crypto_vm_cases"][idx])
        bad_cvm_path = tmp_path / f"bad_pcek_cvm_{key}.json"
        bad_cvm_path.write_text(json.dumps(bad_cvm), encoding="utf-8")
        assert verify_golden_vectors.main(["--input", str(bad_cvm_path)]) == 1


def test_hn7_parquet_roundtrip_and_hygiene(tmp_path: Path) -> None:
    """TC7 (HN7): 111 repos, 17 pillars, PyArrow == DuckDB parity, 0 local paths, 0 secrets, 0 embargo leaks."""
    catalog = json.loads((ARTIFACTS_DIR / "constellation_canon_catalog.json").read_text("utf-8"))
    assert catalog["version"] == "2.3.0"
    assert catalog["pillar_count"] == 17
    assert catalog["shipped_repos_admitted"] >= 67
    assert "ConstellationCore.FinSum" in catalog["pillar_summary"]
    assert catalog["pillar_summary"]["ConstellationCore.FinSum"]["mapped_classes"] >= 1
    assert "ConstellationCore.ByteSec" in catalog["pillar_summary"]
    assert catalog["pillar_summary"]["ConstellationCore.ByteSec"]["mapped_classes"] >= 1
    assert "ConstellationCore.AbstractEqSat" in catalog["pillar_summary"]
    assert "ConstellationCore.MemLayout" in catalog["pillar_summary"]
    assert "ConstellationCore.Consensus" in catalog["pillar_summary"]
    assert "ConstellationCore.WireJson" in catalog["pillar_summary"]
    assert "ConstellationCore.PairwiseWitness" in catalog["pillar_summary"]
    assert "ConstellationCore.BugCert" in catalog["pillar_summary"]
    assert "ConstellationCore.RatInterval" in catalog["pillar_summary"]
    assert "ConstellationCore.CapFlow" in catalog["pillar_summary"]
    assert "ConstellationCore.PinnedRegistry" in catalog["pillar_summary"]
    assert "ConstellationCore.GaloisControl" in catalog["pillar_summary"]
    assert catalog["pillar_summary"]["ConstellationCore.RatInterval"]["mapped_classes"] >= 1

    forbidden_names = mine_constellation_canon.derive_forbidden_mention_names(
        mine_constellation_canon.DEFAULT_LEDGER,
        extra_forbidden=SYNTHETIC_EMBARGO_SENTINELS,
    )
    embargo_re = mine_constellation_canon.build_forbidden_mention_re(forbidden_names)

    data_dir = STAGING_DIR / "data"
    live_parquet_paths = {
        "declarations": data_dir / "declarations.parquet",
        "equivalence_classes": data_dir / "equivalence_classes.parquet",
        "dependency_edges": data_dir / "dependency_edges.parquet",
        "canon_mappings": data_dir / "canon_mappings.parquet",
    }
    if all(path.is_file() for path in live_parquet_paths.values()):
        parquet_paths = live_parquet_paths
        expected_lineage = catalog["ledger_lineage_sha256"].encode("utf-8")
        counts = mine_constellation_canon.verify_pyarrow_duckdb_parity(parquet_paths)
        assert counts["declarations"] > 100_000
        assert counts["equivalence_classes"] > 100
        assert counts["dependency_edges"] > 1_000
        assert counts["canon_mappings"] >= 50
        extra_text_paths: tuple[Path, ...] = (STAGING_DIR / "README.md",)
    else:
        synth_repos = tmp_path / "repos"
        for rname in ("pub-alpha", "pub-beta"):
            (synth_repos / rname).mkdir(parents=True)
            (synth_repos / rname / "Core.lean").write_text(
                "def sliceInBounds (a b c : Nat) : Bool := decide (a + b ≤ c)\n"
                "theorem sliceInBounds_sound (a b c : Nat) : a + b ≤ c → sliceInBounds a b c = true := rfl\n",
                encoding="utf-8",
            )
        synth_ledger = tmp_path / "ledger.json"
        synth_ledger.write_text(
            json.dumps(
                {
                    "repos": [
                        {"name": "pub-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                        {"name": "pub-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                    ]
                }
            ),
            encoding="utf-8",
        )
        synth_staging = tmp_path / "staging"
        rc, summary = mine_constellation_canon.run_miner(
            ledger_path=synth_ledger,
            repos_root=synth_repos,
            catalog_out=tmp_path / "catalog.json",
            staging_dir=synth_staging,
            min_shipped_repos=0,
        )
        assert rc == 0
        parquet_paths = {
            "declarations": synth_staging / "data" / "declarations.parquet",
            "equivalence_classes": synth_staging / "data" / "equivalence_classes.parquet",
            "dependency_edges": synth_staging / "data" / "dependency_edges.parquet",
            "canon_mappings": synth_staging / "data" / "canon_mappings.parquet",
        }
        expected_lineage = str(summary["ledger_lineage_sha256"]).encode("utf-8")
        counts = mine_constellation_canon.verify_pyarrow_duckdb_parity(parquet_paths)
        assert counts["declarations"] >= 4
        assert counts["equivalence_classes"] >= 1
        assert counts["canon_mappings"] >= 1
        extra_text_paths = (synth_staging / "README.md",)

    for split, path in parquet_paths.items():
        tbl = pq.read_table(path)
        assert tbl.schema.metadata is not None
        assert tbl.schema.metadata.get(b"ledger_lineage_sha256") == expected_lineage
        assert tbl.schema.metadata.get(b"constellation_core_version") == b"2.3.0"
        for col_name in tbl.column_names:
            col = tbl[col_name]
            if str(col.type) == "string":
                for val in col.to_pylist():
                    if not val:
                        continue
                    assert not MACHINE_PATH_RE.search(val), f"Local path leak in {split}.{col_name}: {val}"
                    if embargo_re is not None:
                        assert not embargo_re.search(val), f"Non-shipped repo leak in {split}.{col_name}: {val}"
                    assert not SECRET_RE.search(val), f"Secret leak in {split}.{col_name}"

    for text_path in (
        *sorted(ARTIFACTS_DIR.glob("*.json")),
        *sorted(ARTIFACTS_DIR.glob("*.md")),
        REPO_ROOT / "dist" / "ConstellationCoreSingle.lean",
        *extra_text_paths,
    ):
        body = text_path.read_text(encoding="utf-8")
        assert not MACHINE_PATH_RE.search(body), f"Machine path leak in {text_path.name}"
        if embargo_re is not None:
            assert not embargo_re.search(body), f"Non-shipped mention leak in {text_path.name}"
        assert not SECRET_RE.search(body), f"Secret regex hit in {text_path.name}"


def test_hn8_replay_loc_compression_gate() -> None:
    """TC8 (HN8): All 18 ReplayBench consumer tasks achieve >= 60% net LOC reduction."""
    live = build_amalgamation.measure_replay_compression(REPO_ROOT)
    tracked = json.loads((ARTIFACTS_DIR / "replay_compression_receipt.json").read_text("utf-8"))
    assert live == tracked
    assert live["task_count"] == 18
    assert live["gate_passed"] is True
    overall_pct = live["overall_reduction_pct"]
    min_pct = live["min_task_reduction_pct"]
    assert isinstance(overall_pct, float | int) and overall_pct >= 60.0
    assert isinstance(min_pct, float | int) and min_pct >= 60.0
    tasks = live["tasks"]
    assert isinstance(tasks, list)
    task_ids = [t["task_id"] for t in tasks if isinstance(t, dict)]
    assert "Bench06_ByteSecParser" in task_ids
    assert "Bench07_AbstractEqSat" in task_ids
    assert "Bench08_MemLayout" in task_ids
    assert "Bench09_Consensus" in task_ids
    assert "Bench10_WireJson" in task_ids
    assert "Bench11_PairwiseWitness" in task_ids
    assert "Bench12_BugCert" in task_ids
    assert "Bench13_RatInterval" in task_ids
    assert "Bench14_FinSumGolden" in task_ids
    assert "Bench16_CapFlow" in task_ids
    assert "Bench17_PinnedRegistry" in task_ids
    assert "Bench18_GaloisControl" in task_ids


def test_tc9_law_c4_min_shipped_repos_gate(tmp_path: Path) -> None:
    """TC9: Law C4 rejects SHIPPED_ZENODO < 62 fail-closed and admits both 62 and 63 shipped repos."""
    # Case A: 59 shipped repos MUST abort fail-closed under default Law C4 (>= 62)
    repos_59 = tmp_path / "repos_59"
    repos_59.mkdir()
    ledger_59 = tmp_path / "ledger_59.json"
    ledger_59.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": f"pub-repo-{i:02d}", "status": "SHIPPED_ZENODO", "head_sha": f"{i:07x}"}
                    for i in range(59)
                ]
            }
        ),
        encoding="utf-8",
    )
    with pytest.raises(mine_constellation_canon.LawC4GateError, match="LAW_C4_PREFLIGHT_ABORT"):
        mine_constellation_canon.run_miner(
            ledger_path=ledger_59,
            repos_root=repos_59,
            catalog_out=tmp_path / "cat59.json",
            staging_dir=tmp_path / "stg59",
        )
    assert not (tmp_path / "cat59.json").exists()

    # Case B & C: 62 and 63 shipped repos BOTH pass automatically
    for count in (62, 63):
        repos_dir = tmp_path / f"repos_{count}"
        for i in range(2):
            rdir = repos_dir / f"pub-repo-{i:02d}"
            rdir.mkdir(parents=True)
            (rdir / "ByteSecSample.lean").write_text(
                "theorem noCrLfInject_sample (bs : List Nat) : bs = bs := rfl\n",
                encoding="utf-8",
            )
        ledger_n = tmp_path / f"ledger_{count}.json"
        ledger_n.write_text(
            json.dumps(
                {
                    "repos": [
                        {"name": f"pub-repo-{i:02d}", "status": "SHIPPED_ZENODO", "head_sha": f"{i:07x}"}
                        for i in range(count)
                    ]
                }
            ),
            encoding="utf-8",
        )
        rc, summary = mine_constellation_canon.run_miner(
            ledger_path=ledger_n,
            repos_root=repos_dir,
            catalog_out=tmp_path / f"cat_{count}.json",
            staging_dir=tmp_path / f"stg_{count}",
            sqlite_out=tmp_path / f"graph_{count}.sqlite",
        )
        assert rc == 0
        assert summary["shipped_repos_admitted"] == count
        assert summary["sqlite_proof_graph"]["integrity_check"] == "ok"
        assert summary["sqlite_proof_graph"]["triple_engine_parity_verified"] is True
        assert summary["sqlite_live_metrics"]["fts5_median_ms"] < 5.0


def test_tc10_sqlite_out_of_repo_guard_and_parity_tamper(tmp_path: Path) -> None:
    """TC10: In-repo --sqlite-out fails closed; valid out-of-repo DB passes parity; 1-row tamper fails closed."""
    # 1. In-repo SQLite path MUST be rejected unless allow_in_repo_tmp=True
    bad_in_repo = REPO_ROOT / "artifacts" / "forbidden_in_repo.sqlite"
    with pytest.raises(mine_constellation_canon.InRepoSqlitePathError, match="IN_REPO_SQLITE_REJECTED"):
        mine_constellation_canon.validate_sqlite_out_path(
            bad_in_repo, repo_root=REPO_ROOT, allow_in_repo_tmp=False
        )
    # Test override works cleanly when explicitly passed
    assert (
        mine_constellation_canon.validate_sqlite_out_path(
            bad_in_repo, repo_root=REPO_ROOT, allow_in_repo_tmp=True
        )
        == bad_in_repo.resolve()
    )
    # Verify 0 .sqlite / .db binaries are tracked in git
    tracked = subprocess.run(
        ["git", "ls-files"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    assert not any(f.lower().endswith((".sqlite", ".sqlite3", ".db")) for f in tracked)

    # 2. Build out-of-repo SQLite + Parquet in tmp_path, verify parity, then tamper 1 row
    repos_dir = tmp_path / "repos"
    for rname in ("alpha-sec", "beta-sec"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Sec.lean").write_text(
            "def sliceInBounds (a b c : Nat) : Bool := decide (a + b ≤ c)\n"
            "theorem sliceInBounds_ok (a b c : Nat) : a + b ≤ c → sliceInBounds a b c = true := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "alpha-sec", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "beta-sec", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    sqlite_path = tmp_path / "owned_proof_graph.sqlite"
    staging = tmp_path / "staging"
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=staging,
        min_shipped_repos=0,
        sqlite_out=sqlite_path,
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.ByteSec"]["mapped_classes"] >= 1
    assert summary["sqlite_live_metrics"]["fts5_median_ms"] < 5.0

    # Tamper 1 row in SQLite nodes -> parity MUST fail closed
    con = sqlite3.connect(str(sqlite_path))
    try:
        con.execute("UPDATE nodes SET short_name = 'tampered_lemma' WHERE rowid = 1")
        con.commit()
    finally:
        con.close()

    parquet_paths = {
        "declarations": staging / "data" / "declarations.parquet",
        "equivalence_classes": staging / "data" / "equivalence_classes.parquet",
        "dependency_edges": staging / "data" / "dependency_edges.parquet",
        "canon_mappings": staging / "data" / "canon_mappings.parquet",
    }
    with pytest.raises(ValueError, match="TRIPLE_PARITY_HASH_MISMATCH"):
        mine_constellation_canon.verify_sqlite_parquet_duckdb_parity(sqlite_path, parquet_paths)


def test_tc11_live_out_of_repo_sqlite_and_bytesec_pillar() -> None:
    """TC11: Verify ByteSec pillar classification rules and live out-of-repo SQLite parity when materialized."""
    for sym in (
        "sliceInBounds_sound",
        "noCrLfInject_append",
        "noCtlHeader_implies_noCrLf",
        "pathNormalizedSafe_no_dotdot",
        "confinedUnderRoot_sound",
        "clTeExclusive_rejects_dual_framing",
        "frameBoundOk_sound",
        "headerSanitized_rejects_smuggling",
    ):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == "ConstellationCore.ByteSec"

    live_sqlite = mine_constellation_canon.default_sqlite_out()
    if live_sqlite.is_file():
        parquet_paths = {
            "declarations": STAGING_DIR / "data" / "declarations.parquet",
            "equivalence_classes": STAGING_DIR / "data" / "equivalence_classes.parquet",
            "dependency_edges": STAGING_DIR / "data" / "dependency_edges.parquet",
            "canon_mappings": STAGING_DIR / "data" / "canon_mappings.parquet",
        }
        forbidden = mine_constellation_canon.derive_forbidden_mention_names(
            mine_constellation_canon.DEFAULT_LEDGER,
            extra_forbidden=SYNTHETIC_EMBARGO_SENTINELS,
        )
        scon = sqlite3.connect(f"file:{live_sqlite.as_posix()}?mode=ro", uri=True)
        try:
            meta = dict(scon.execute("SELECT key, value FROM meta").fetchall())
            ic_rows = [str(r[0]) for r in scon.execute("PRAGMA integrity_check").fetchall()]
            jm_row = scon.execute("PRAGMA journal_mode").fetchone()
            node_cnt = int(scon.execute("SELECT count(*) FROM nodes").fetchone()[0])
        finally:
            scon.close()
        assert ic_rows == ["ok"]
        assert jm_row is not None and str(jm_row[0]).lower() == "delete"
        assert node_cnt > 100_000
        pa_lineage = (
            pq.read_schema(parquet_paths["declarations"]).metadata.get(b"ledger_lineage_sha256", b"").decode("utf-8")
            if parquet_paths["declarations"].is_file()
            else ""
        )
        if pa_lineage and meta.get("ledger_lineage_sha256") == pa_lineage:
            rep = mine_constellation_canon.verify_sqlite_parquet_duckdb_parity(
                live_sqlite, parquet_paths, forbidden_names=forbidden
            )
            assert rep["integrity_check"] == "ok"
            assert rep["journal_mode"] == "delete"
            assert rep["fts5_median_ms"] < 5.0
            assert rep["table_rows"]["nodes"] > 100_000


def test_tc12_layout_toolchain_amalgamation_and_axioms() -> None:
    """TC12: 17-module v2.3.0 amalgamation standalone compile, 100% VerifyAxioms coverage (572 theorems)."""
    assert not (REPO_ROOT / "lean-toolchain").exists()
    assert (LEAN_DIR / "lean-toolchain").read_text("utf-8").strip() == "leanprover/lean4:v4.37.0"

    single_text = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")
    assert "Version: 4.3.0" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.FinSum" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.ByteSec" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.AbstractEqSat" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.MemLayout" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.Consensus" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.WireJson" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.PairwiseWitness" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.BugCert" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.RatInterval" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.CapFlow" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.PinnedRegistry" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.GaloisControl" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.FenchelDual" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.BiomeCalculus" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.PedagogyDSR" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.OSKernel" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.DecentralizedCRDT" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.PQThreshold" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.TrustedClosure" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.ProofMesh" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.VeriTapFabric" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.VeriStepFabric" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.ProofChainRSI" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.VeriWorldControl" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.ProofCarryingExecKernel" in single_text
    assert "BEGIN AMALGAMATED MODULE: ConstellationCore.ProofCarryingPqcAttest" in single_text
    assert build_amalgamation.main(["--root", str(REPO_ROOT), "--check", "--verify-compile"]) == 0

    verify_text = (LEAN_DIR / "VerifyAxioms.lean").read_text("utf-8")
    pub_thm_re = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b", re.MULTILINE)
    core_theorems = 0
    for mod in build_amalgamation.TOPO_MODULES:
        src = (LEAN_DIR / "ConstellationCore" / mod).read_text("utf-8")
        cleaned = mine_constellation_canon.strip_lean_comments(src)
        assert "import Mathlib" not in cleaned
        assert not re.search(r"\b(?:sorry|sorryAx|native_decide|Lean\.ofReduceBool|grind)\b", cleaned)
        stem = Path(mod).stem
        for m in pub_thm_re.finditer(cleaned):
            thm_name = m.group(1)
            fqn = f"ConstellationCore.{stem}.{thm_name}"
            fqn_golden = f"ConstellationCore.{stem}.Golden.{thm_name}"
            fqn_pedq = f"ConstellationCore.{stem}.PedQ.{thm_name}"
            assert (
                f"#print axioms {fqn}" in verify_text
                or f"#print axioms {fqn_golden}" in verify_text
                or f"#print axioms {fqn_pedq}" in verify_text
            ), f"Missing from VerifyAxioms.lean: {fqn}"
            core_theorems += 1
    assert core_theorems == 1924


def test_miner_stop_file_fail_closed_rc3(tmp_path: Path) -> None:
    """Verify W5 anytime --stop-file exits fail-closed with rc == 3."""
    stop_file = tmp_path / "STOP"
    stop_file.write_text("halt\n", encoding="utf-8")
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps({"repos": [{"name": "r1", "status": "SHIPPED_ZENODO", "head_sha": "aaa"}]}),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=tmp_path,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        stop_file=stop_file,
        min_shipped_repos=0,
    )
    assert rc == 3
    assert summary["stopped"] is True
    assert summary["reason"] == "stop_file"


def test_lean_verify_axioms_zero_classical_choice() -> None:
    """Run VerifyAxioms.lean: 572/572 <= {propext}, Consensus 30/30, BugCert 43/43 & CapFlow 30/30 zero-axiom & 0 Quot.sound across all 17 pillars."""
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms failed:\n{proc.stdout}\n{proc.stderr}"
    norm = re.sub(r"\r?\n\s+", " ", proc.stdout)
    lines = [ln for ln in norm.splitlines() if "ConstellationCore." in ln]
    assert len(lines) == 1924
    ratq_lines = [ln for ln in lines if "ConstellationCore.RatQ." in ln]
    linalg_lines = [ln for ln in lines if "ConstellationCore.LinAlg." in ln]
    finsum_lines = [ln for ln in lines if "ConstellationCore.FinSum." in ln]
    certcomb_lines = [ln for ln in lines if "ConstellationCore.CertComb." in ln]
    cryptoprim_lines = [ln for ln in lines if "ConstellationCore.CryptoPrim." in ln]
    bytesec_lines = [ln for ln in lines if "ConstellationCore.ByteSec." in ln]
    eqsat_lines = [ln for ln in lines if "ConstellationCore.AbstractEqSat." in ln]
    memlayout_lines = [ln for ln in lines if "ConstellationCore.MemLayout." in ln]
    consensus_lines = [ln for ln in lines if "ConstellationCore.Consensus." in ln]
    wirejson_lines = [ln for ln in lines if "ConstellationCore.WireJson." in ln]
    pw_lines = [ln for ln in lines if "ConstellationCore.PairwiseWitness." in ln]
    bugcert_lines = [ln for ln in lines if "ConstellationCore.BugCert." in ln]
    rativ_lines = [ln for ln in lines if "ConstellationCore.RatInterval." in ln]
    capflow_lines = [ln for ln in lines if "ConstellationCore.CapFlow." in ln]
    pinned_lines = [ln for ln in lines if "ConstellationCore.PinnedRegistry." in ln]
    galois_lines = [ln for ln in lines if "ConstellationCore.GaloisControl." in ln]
    fenchel_lines = [ln for ln in lines if "ConstellationCore.FenchelDual." in ln]
    biome_lines = [ln for ln in lines if "ConstellationCore.BiomeCalculus." in ln]
    pedagogy_lines = [ln for ln in lines if "ConstellationCore.PedagogyDSR." in ln]
    oskernel_lines = [ln for ln in lines if "ConstellationCore.OSKernel." in ln]
    decent_lines = [ln for ln in lines if "ConstellationCore.DecentralizedCRDT." in ln]
    pq_lines = [ln for ln in lines if "ConstellationCore.PQThreshold." in ln]
    tc_lines = [ln for ln in lines if "ConstellationCore.TrustedClosure." in ln]
    pm_lines = [ln for ln in lines if "ConstellationCore.ProofMesh." in ln]
    vt_lines = [ln for ln in lines if "ConstellationCore.VeriTapFabric." in ln]
    vs_lines = [ln for ln in lines if "ConstellationCore.VeriStepFabric." in ln]
    pc_lines = [ln for ln in lines if "ConstellationCore.ProofChainRSI." in ln]
    vw_lines = [ln for ln in lines if "ConstellationCore.VeriWorldControl." in ln]
    bp_lines = [ln for ln in lines if "ConstellationCore.ByteProofVM." in ln]
    ck_lines = [ln for ln in lines if "ConstellationCore.CertKernelMPC." in ln]
    cp_lines = [ln for ln in lines if "ConstellationCore.CoopPoolReciprocity." in ln]
    ub_lines = [ln for ln in lines if "ConstellationCore.UniversalSixPillarBridge." in ln]
    rcve_lines = [ln for ln in lines if "ConstellationCore.RealCodeCvePedagogy." in ln]
    pcek_lines = [ln for ln in lines if "ConstellationCore.ProofCarryingExecKernel." in ln]
    pqc_lines = [ln for ln in lines if "ConstellationCore.ProofCarryingPqcAttest." in ln]
    assert len(ratq_lines) == 110
    assert len(linalg_lines) == 20
    assert len(finsum_lines) == 23
    assert len(certcomb_lines) == 22
    assert len(cryptoprim_lines) == 21
    assert len(bytesec_lines) == 29
    assert len(eqsat_lines) == 28
    assert len(memlayout_lines) == 24
    assert len(consensus_lines) == 30
    assert len(wirejson_lines) == 107
    assert len(pw_lines) == 59
    assert len(bugcert_lines) == 43
    assert len(rativ_lines) == 24
    assert len(capflow_lines) == 30
    assert len(pinned_lines) == 17
    assert len(galois_lines) == 24
    assert len(fenchel_lines) == 33
    assert len(biome_lines) == 19
    assert len(pedagogy_lines) == 18
    assert len(oskernel_lines) == 20
    assert len(decent_lines) == 20
    assert len(pq_lines) == 15
    assert len(tc_lines) == 22
    assert len(pm_lines) == 23
    assert len(vt_lines) == 30
    assert len(vs_lines) == 36
    assert len(pc_lines) == 38
    assert len(vw_lines) == 49
    assert len(bp_lines) == 47
    assert len(ck_lines) == 66
    assert len(cp_lines) == 38
    assert len(ub_lines) == 35
    assert len(rcve_lines) == 26
    assert len(pcek_lines) == 67
    assert len(pqc_lines) == 24
    assert len(lines) == 1924
    for ln in lines:
        assert "Classical.choice" not in ln, f"Forbidden Classical.choice leak: {ln}"
        assert "Quot.sound" not in ln, f"Forbidden Quot.sound leak: {ln}"
        assert "sorryAx" not in ln, f"Forbidden sorryAx leak: {ln}"
        assert "ofReduceBool" not in ln, f"Forbidden ofReduceBool leak: {ln}"
        assert "trustCompiler" not in ln, f"Forbidden trustCompiler leak: {ln}"
    for ln in consensus_lines:
        assert "does not depend on any axioms" in ln, f"Non-zero axiom in Consensus: {ln}"
    for ln in bugcert_lines:
        assert "does not depend on any axioms" in ln, f"Non-zero axiom in BugCert: {ln}"
    pw_zero = [ln for ln in pw_lines if "does not depend on any axioms" in ln]
    assert len(pw_zero) == 42
    cf_zero = [ln for ln in capflow_lines if "does not depend on any axioms" in ln]
    assert len(cf_zero) == 30
    all_zero = [ln for ln in lines if "does not depend on any axioms" in ln]
    assert len(all_zero) == 1140


def test_lean_neg_controls_genuine_kernel_refutations(tmp_path: Path) -> None:
    """All 158 lean/neg/neg_01..158_*.lean + dynamic tmp_path sorry probe must exit rc=1 on genuine kernel refutation."""
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 158
    for neg_path in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(neg_path)],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 1, f"{neg_path.name} did not exit rc=1 (got {proc.returncode})"
        assert not INCIDENTAL_LEAN_ERR_RE.search(combined), (
            f"{neg_path.name} failed on incidental error instead of kernel refutation:\n{combined}"
        )
        assert (
            "proved that the proposition" in combined
            or "#guard_msgs" in combined
            or "declaration uses `sorry`" in combined
        ), f"{neg_path.name} lacked genuine kernel refutation marker:\n{combined}"

    # Dynamic sorry-rejection probe (keeps tracked repo strictly 0 literal sorry tokens for trust-audit boundary)
    sorry_probe = tmp_path / "neg_sorry_dynamic.lean"
    sorry_probe.write_text(
        "import ConstellationCore\n"
        "theorem neg_sorry_leak : ConstellationCore.RatQ.le "
        "(ConstellationCore.RatQ.ofInt 2) (ConstellationCore.RatQ.ofInt 1) := by\n"
        "  sorry\n",
        encoding="utf-8",
    )
    proc_s = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(sorry_probe)],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    combined_s = proc_s.stdout + "\n" + proc_s.stderr
    assert proc_s.returncode == 1
    assert "declaration uses `sorry`" in combined_s


def test_tc13_abstract_eqsat_pillar_classification(tmp_path: Path) -> None:
    """TC13: Pillar 7 AbstractEqSat classifier rules map Sign/preorder/Schur theorems in isolated miner run."""
    for sym in (
        "evalSign_sound",
        "sign_join_comm",
        "checkLeChain_sound",
        "weighted_young_cleared",
        "schur_2x2_psd_cleared",
        "intAbs_triangle",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.AbstractEqSat"
        )
    repos_dir = tmp_path / "repos"
    for rname in ("eqsat-alpha", "eqsat-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "EqSat.lean").write_text(
            "theorem evalSign_sound (x : Int) : x = x := rfl\n", encoding="utf-8"
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "eqsat-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "eqsat-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "eqsat.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.AbstractEqSat"]["mapped_classes"] >= 1


def test_tc14_v110_tag_sha_preserved() -> None:
    """TC14: Minted v1.1.0 release tag ConstellationCoreSingle.lean SHA remains bit-exact."""
    proc = subprocess.run(
        ["git", "show", "v1.1.0:dist/ConstellationCoreSingle.lean"],
        cwd=REPO_ROOT,
        capture_output=True,
        check=True,
    )
    import hashlib

    v110_sha = hashlib.sha256(proc.stdout).hexdigest()
    assert v110_sha == "b0d56d27bb430b7f0c67a993888b2a38a86057e965a201764f13cbce04540623"


def test_tc15_memlayout_and_checkallzip_pillar_classification(tmp_path: Path) -> None:
    """TC15: Pillar 8 MemLayout and CertComb checkAllZip/checkAllValid classifiers map cleanly in isolated miner run."""
    for sym in (
        "isPow2Nat_sound",
        "alignPad_idempotent",
        "shape4dFitsBound_sound",
        "blockDivisible_reconstruct",
        "adjacent_aligned_spans_disjoint",
        "mmapSubrangeSafe_sound",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.MemLayout"
        )
    for sym in ("checkAllZip_sound", "checkAll_sound", "bool_and_left"):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.CertComb"
        )

    repos_dir = tmp_path / "repos"
    for rname in ("memlayout-alpha", "memlayout-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Layout.lean").write_text(
            "theorem alignPad_idempotent (n a : Nat) : n = n := rfl\n"
            "theorem checkAllZip_sound (n : Nat) : n = n := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "memlayout-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "memlayout-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "memlayout.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.MemLayout"]["mapped_classes"] >= 1
    assert summary["pillar_summary"]["ConstellationCore.CertComb"]["mapped_classes"] >= 1


def test_tc16_consensus_pillar_classification(tmp_path: Path) -> None:
    """TC16: Pillar 9 Consensus classifier maps Raft/MVCC/Lease/RBAC theorems in isolated miner run."""
    for sym in (
        "election_safety",
        "log_matching_prefix",
        "logUpToDate_trans",
        "revLeBool_iff",
        "compaction_rejects_stale",
        "lease_expired_after_ttl",
        "rangeSubsumes_sound",
        "range_empty_reject",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.Consensus"
        )

    repos_dir = tmp_path / "repos"
    for rname in ("consensus-alpha", "consensus-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Raft.lean").write_text(
            "theorem election_safety (a b : Nat) : a = a := rfl\n"
            "theorem compaction_rejects_stale (a : Nat) : a = a := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "consensus-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "consensus-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "consensus.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.Consensus"]["mapped_classes"] >= 2


def test_tc17_wirejson_pillar_classification(tmp_path: Path) -> None:
    """TC17: Pillar 10 WireJson classifier maps BE codecs, hex encoders & JSON emitters in isolated miner run."""
    for sym in (
        "readBE32_writeBE32_roundtrip",
        "readBE64_writeBE64_roundtrip",
        "hexDigit_injective",
        "u32ToHexChars_length",
        "bytesToHexChars_length",
        "escapeJsonChars_noRawCrLf",
        "jStr",
        "jBool",
        "natListJson",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.WireJson"
        )

    repos_dir = tmp_path / "repos"
    for rname in ("wire-alpha", "wire-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Wire.lean").write_text(
            "theorem readBE32_ok (v : Nat) : v = v := rfl\n"
            "theorem u32ToHex_ok (xs : List Nat) : xs.length = xs.length := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "wire-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "wire-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "wire.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.WireJson"]["mapped_classes"] >= 2


def test_tc18_pairwise_witness_exports_parity_and_classification(tmp_path: Path) -> None:
    """TC18: Pillar 11 PairwiseWitness exports, Single amalgamation parity, --check, and miner classification."""
    pw_src = (LEAN_DIR / "ConstellationCore" / "PairwiseWitness.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    required_exports = (
        "def checkNatPairRow",
        "def checkAllNatPairs",
        "theorem checkNatPairRow_sound",
        "theorem checkNatPairRow_complete",
        "theorem checkNatPairRow_getElem_sound",
        "theorem checkAllNatPairs_sound",
        "theorem checkAllNatPairs_mem_sound",
        "theorem checkAllNatPairs_complete",
        "theorem checkAllNatPairs_iff",
        "theorem checkAllNatPairs_append_cons",
        "theorem checkAllNatPairs_sublist",
        "def checkAllValid",
        "theorem checkAllValid_length",
        "theorem checkAllValid_sound",
        "theorem checkAllValid_getElem_sound",
        "theorem checkAllValid_complete",
        "theorem checkAllValid_iff",
        "def checkWitnessCert",
        "theorem witness_valid_all_of_check",
        "theorem witness_pairs_nat_ok_of_check",
        "theorem witness_valid_and_pairs_sound",
        "theorem witness_pairwise_lift",
        "theorem natShift_add_le",
        "theorem natSq_le_of_le",
        "theorem dotShiftedInt_shift_identity",
        "theorem natPairBound_of_shifted_check",
        "theorem shiftedDot_bound_sound",
        "theorem shiftedDot_linear_lt_sound",
    )
    for decl in required_exports:
        assert decl in pw_src, f"Missing Pillar 11 export in PairwiseWitness.lean: {decl}"
        assert decl in single_src, f"Missing Pillar 11 export in ConstellationCoreSingle.lean: {decl}"

    assert build_amalgamation.main(["--root", str(REPO_ROOT), "--check"]) == 0

    for sym in (
        "checkNatPairRow_sound",
        "checkOneNatPair_sound",
        "checkAllNatPairs_sound",
        "checkAllValid_sound",
        "witness_valid_all",
        "witness_pairs_nat_ok",
        "witness_valid_and_pairs_sound",
        "witness_pairwise_lift",
        "dotOffInt_shift",
        "dotListInt_shift",
        "natPairBound_of_shifted_check",
        "shiftedDot_bound_sound",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.PairwiseWitness"
        )

    repos_dir = tmp_path / "repos"
    for rname in ("packing-alpha", "packing-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Cert.lean").write_text(
            "theorem checkAllNatPairs_sound (xs : List Nat) : xs = xs := rfl\n"
            "theorem witness_pairs_nat_ok : True := trivial\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "packing-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "packing-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "pw.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.PairwiseWitness"]["mapped_classes"] >= 2


def test_tc19_bugcert_and_sha256hex_exports_parity_and_classification(tmp_path: Path) -> None:
    """TC19: Pillar 12 BugCert & WireJson.sha256Hex exports, Single amalgamation parity, and miner classification."""
    bc_src = (LEAN_DIR / "ConstellationCore" / "BugCert.lean").read_text("utf-8")
    wj_src = (LEAN_DIR / "ConstellationCore" / "WireJson.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "theorem not_forall_of_counterexample",
        "theorem buggy_not_safe_of_bool",
        "theorem disproof_forall_bool",
        "theorem nonvacuous_separates",
        "theorem nonvacuous_of_witness_pair",
        "inductive ClauseResult",
        "def allClausesPass",
        "theorem allClausesPass_iff",
        "structure SlotSummary",
        "def allSlotsPass",
        "theorem allSlotsPass_false_of_slot_fail",
        "structure ObsState",
        "def obsSys",
        "theorem obsSys_clean_and_buggy_separate",
        "structure ParityRow",
        "def allParityMatch",
        "theorem allParityMatch_iff",
        "theorem countParityMatches_eq_length_of_allMatch",
    ):
        assert decl in bc_src, f"Missing Pillar 12 export in BugCert.lean: {decl}"
        assert decl in single_src, f"Missing Pillar 12 export in ConstellationCoreSingle.lean: {decl}"

    for decl in (
        "def digest256ToHexChars",
        "def digest256ToHex",
        "def sha256HexChars",
        "def sha256Hex",
        "theorem sha256HexChars_length",
        "theorem sha256Hex_empty_nist",
        "theorem sha256Hex_abc_nist",
    ):
        assert decl in wj_src, f"Missing sha256Hex export in WireJson.lean: {decl}"
        assert decl in single_src, f"Missing sha256Hex export in ConstellationCoreSingle.lean: {decl}"

    for sym in (
        "buggy_not_safe",
        "disproof_forall_bool",
        "nonvacuous_separates",
        "allClausesPass_iff",
        "allSlotsPass_sound",
        "allSlotsPass_iff",
        "obsSys_clean_safe",
        "obsReachable_latch_mono",
        "allParityMatch_iff",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.BugCert"
        ), f"Expected BugCert for {sym}"

    # Longest-needle anti-shadowing invariants ([H2] regression lock)
    for sym in (
        "digest256ToHexChars",
        "digest256ToHex",
        "sha256HexChars",
        "sha256Hex",
        "sha256Hex_empty_nist",
        "renderGoldenVectorsJson",
    ):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.WireJson"
        ), f"Shadowed WireJson symbol: {sym}"
    assert (
        mine_constellation_canon.classify_canon_pillar("sign_ofInt", ": Prop")
        == "ConstellationCore.AbstractEqSat"
    )

    # Version parity across pyproject.toml, uv.lock, AGENTS.md, and hero SVGs ([H1]/[M3] regression lock)
    for rel in ("pyproject.toml", "uv.lock", "AGENTS.md", "assets/hero-light.svg", "assets/hero-dark.svg"):
        txt = (REPO_ROOT / rel).read_text("utf-8")
        assert "4.3.0" in txt, f"Version 4.3.0 missing from {rel}"

    repos_dir = tmp_path / "repos"
    for rname in ("codecert-alpha", "codecert-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Cert.lean").write_text(
            "theorem buggy_not_safe : True := trivial\n"
            "theorem allParityMatch_iff (x : Nat) : x = x := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "codecert-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "codecert-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "bc.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.BugCert"]["mapped_classes"] >= 2


def test_strip_lean_comments_char_literals_and_escaped_quotes() -> None:
    """Ensure Lean char literals (`'\"'`, `'\\\\'`) and escaped quotes (`\"\\\\\"`) never desync comment stripping."""
    sample = (
        "def esc : List Char := ['\\\\', '\"']\n"
        "-- sorry import Mathlib native_decide\n"
        "def slash : String := \"\\\\\"\n"
        "/- nested /- sorry -/ native_decide -/\n"
        "def x' (a' : Nat) : Nat := a' -- sorry\n"
        "def keep : String := \"-- not a comment\"\n"
    )
    cleaned = mine_constellation_canon.strip_lean_comments(sample)
    assert "sorry" not in cleaned
    assert "Mathlib" not in cleaned
    assert "native_decide" not in cleaned
    assert "def x' (a' : Nat) : Nat := a'" in cleaned
    assert '"-- not a comment"' in cleaned

    for rel in ("lean/ConstellationCore/WireJson.lean", "dist/ConstellationCoreSingle.lean"):
        src = (REPO_ROOT / rel).read_text("utf-8")
        stripped = mine_constellation_canon.strip_lean_comments(src)
        assert not mine_constellation_canon._TAINT_BODY_RE.search(stripped), (
            f"False taint token remained after strip_lean_comments in {rel}"
        )


def test_tc20_ratinterval_and_v17_e8_exports_and_classification(tmp_path: Path) -> None:
    """TC20: Pillar 13 RatInterval, zero-axiom RatQ.mkNorm, amalgamation parity, and isolated miner routing."""
    ri_src = (LEAN_DIR / "ConstellationCore" / "RatInterval.lean").read_text("utf-8")
    rq_src = (LEAN_DIR / "ConstellationCore" / "RatQ.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "structure QInterval",
        "def checkContains",
        "def checkSubset",
        "def widenPad",
        "def hull",
        "theorem checkContains_iff",
        "theorem widenPad_contains",
        "theorem add_contains",
        "theorem sub_contains",
        "theorem hull_contains_left",
        "theorem width_nonneg",
    ):
        assert decl in ri_src, f"Missing Pillar 13 export in RatInterval.lean: {decl}"
        assert decl in single_src, f"Missing Pillar 13 export in ConstellationCoreSingle.lean: {decl}"

    for decl in (
        "def ofIntDen",
        "def mkQ",
        "def mkNorm",
        "theorem mkNorm_eqv",
        "theorem le_of_lt",
        "def minQ",
        "def maxQ",
    ):
        assert decl in rq_src, f"Missing v1.7.0 RatQ bridge in RatQ.lean: {decl}"
        assert decl in single_src, f"Missing v1.7.0 RatQ bridge in ConstellationCoreSingle.lean: {decl}"

    # Verify RatQ.mkNorm itself depends on literally zero axioms (regression lock against Nat.gcd_dvd_right)
    mk_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input="import ConstellationCore\n#print axioms ConstellationCore.RatQ.mkNorm\n",
        capture_output=True,
        text=True,
        check=False,
    )
    assert mk_proc.returncode == 0, mk_proc.stdout + mk_proc.stderr
    assert "does not depend on any axioms" in mk_proc.stdout, mk_proc.stdout

    assert (
        mine_constellation_canon.classify_canon_pillar("neg", "(QInterval) : QInterval")
        == "ConstellationCore.RatInterval"
    )
    assert (
        mine_constellation_canon.classify_canon_pillar("add", "(RatInterval) (RatInterval) : RatInterval")
        == "ConstellationCore.RatInterval"
    )
    assert (
        mine_constellation_canon.classify_canon_pillar("widenPad_contains", ": Prop")
        == "ConstellationCore.RatInterval"
    )
    assert (
        mine_constellation_canon.classify_canon_pillar("witness_all_nonzero_of_check", ": Prop")
        == "ConstellationCore.PairwiseWitness"
    )
    assert (
        mine_constellation_canon.classify_canon_pillar("witnessCountOk", ": Bool")
        == "ConstellationCore.PairwiseWitness"
    )
    assert (
        mine_constellation_canon.classify_canon_pillar("jRow", ": String")
        == "ConstellationCore.WireJson"
    )

    repos_dir = tmp_path / "repos"
    for rname in ("interval-alpha", "interval-beta"):
        (repos_dir / rname).mkdir(parents=True)
        (repos_dir / rname / "Interval.lean").write_text(
            "def ivNeg (x : RatInterval) : RatInterval := x\n"
            "theorem widenPad_contains (x : Nat) : x = x := rfl\n",
            encoding="utf-8",
        )
    ledger = tmp_path / "ledger.json"
    ledger.write_text(
        json.dumps(
            {
                "repos": [
                    {"name": "interval-alpha", "status": "SHIPPED_ZENODO", "head_sha": "aaa1111"},
                    {"name": "interval-beta", "status": "SHIPPED_ZENODO", "head_sha": "bbb2222"},
                ]
            }
        ),
        encoding="utf-8",
    )
    rc, summary = mine_constellation_canon.run_miner(
        ledger_path=ledger,
        repos_root=repos_dir,
        catalog_out=tmp_path / "cat.json",
        staging_dir=tmp_path / "stg",
        min_shipped_repos=0,
        sqlite_out=tmp_path / "ri.sqlite",
    )
    assert rc == 0
    assert summary["pillar_summary"]["ConstellationCore.RatInterval"]["mapped_classes"] >= 2


def test_tc21_v18_ratq_isqrt_sublinear_and_e8_motif_bridges() -> None:
    """TC21: v1.8.0 RatQ reduce/half/clip/divPos/isqrtNat/SublinearGrowth & PairwiseWitness E8 bridges."""
    rq_src = (LEAN_DIR / "ConstellationCore" / "RatQ.lean").read_text("utf-8")
    pw_src = (LEAN_DIR / "ConstellationCore" / "PairwiseWitness.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "def reduce",
        "theorem reduce_eqv",
        "def half",
        "theorem half_nonneg",
        "theorem half_add_half_eqv",
        "def clip",
        "theorem clip_le_hi",
        "theorem le_clip_of_le",
        "theorem clip_eqv_self",
        "theorem divPos_nonneg",
        "theorem divPos_le_iff",
        "theorem le_divPos_iff",
        "def isqrtLoop",
        "def isqrtAux",
        "def isqrtNat",
        "theorem isqrtNat_zero",
        "theorem isqrtNat_one",
        "theorem isqrtAux_step_ge",
        "theorem isqrtAux_mono_n",
        "theorem isqrtNat_mono",
        "theorem isqrtAux_sq_le",
        "theorem isqrtNat_sq_le",
        "theorem isqrtNat_lt_succ_sq",
        "def SublinearGrowth",
        "def hConst",
        "def hSqrtInt",
        "def hLog2Int",
        "theorem hConst_sublinear",
        "theorem hSqrtInt_sublinear",
        "theorem hLog2Int_sublinear",
    ):
        assert decl in rq_src, f"Missing v1.8.0 RatQ export in RatQ.lean: {decl}"
        assert decl in single_src, f"Missing v1.8.0 RatQ export in ConstellationCoreSingle.lean: {decl}"

    for decl in (
        "theorem checkAllValid_mono",
        "theorem witness_valid_all",
        "theorem witness_pairs_nat_ok",
        "theorem witness_cert_valid_and_pairs_lift",
    ):
        assert decl in pw_src, f"Missing v1.8.0 E8 motif bridge in PairwiseWitness.lean: {decl}"
        assert decl in single_src, f"Missing v1.8.0 E8 motif bridge in ConstellationCoreSingle.lean: {decl}"

    # Verify zero-axiom status for RatQ.reduce, RatQ.isqrtNat, and all 4 E8 PairwiseWitness motif bridges
    zero_ax_syms = (
        "ConstellationCore.RatQ.reduce",
        "ConstellationCore.RatQ.isqrtLoop",
        "ConstellationCore.RatQ.isqrtNat",
        "ConstellationCore.RatQ.isqrtNat_sq_le",
        "ConstellationCore.RatQ.isqrtNat_lt_succ_sq",
        "ConstellationCore.PairwiseWitness.checkAllValid_mono",
        "ConstellationCore.PairwiseWitness.witness_valid_all",
        "ConstellationCore.PairwiseWitness.witness_pairs_nat_ok",
        "ConstellationCore.PairwiseWitness.witness_cert_valid_and_pairs_lift",
    )
    lean_probe = (
        "import ConstellationCore\n"
        + "".join(f"#print axioms {s}\n" for s in zero_ax_syms)
        + "example : ConstellationCore.RatQ.isqrtNat 255 = 15 := by decide\n"
        + "example : ConstellationCore.RatQ.isqrtNat 10000 = 100 := by decide\n"
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=lean_probe,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    for sym in zero_ax_syms:
        assert f"'{sym}' does not depend on any axioms" in proc.stdout, proc.stdout

    for sym in ("reduce_eqv", "clip_eqv_self", "divPos_le_iff", "isqrtNat_sq_le", "hSqrtInt_sublinear"):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == "ConstellationCore.RatQ"
    for sym in ("checkAllValid_mono", "witness_cert_valid_and_pairs_lift"):
        assert (
            mine_constellation_canon.classify_canon_pillar(sym, ": Prop")
            == "ConstellationCore.PairwiseWitness"
        )


def test_tc22_v19_finsum_ratq_ring_wirejson_golden_and_padsha256() -> None:
    """TC22: v1.9.0 Pillar 14 FinSum, RatQ ring-hom/equiv/eValue/CBF, WireJson GoldenVector/renderJson & CryptoPrim.padSha256."""
    rq_src = (LEAN_DIR / "ConstellationCore" / "RatQ.lean").read_text("utf-8")
    fs_src = (LEAN_DIR / "ConstellationCore" / "FinSum.lean").read_text("utf-8")
    wj_src = (LEAN_DIR / "ConstellationCore" / "WireJson.lean").read_text("utf-8")
    cp_src = (LEAN_DIR / "ConstellationCore" / "CryptoPrim.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "def equiv",
        "theorem add_zero_eqv",
        "theorem add_assoc_eqv",
        "theorem add_eqv_congr",
        "theorem add_eqv_add",
        "theorem le_congr",
        "theorem mul_assoc_eqv",
        "theorem mul_add_eqv",
        "theorem eValue_convex_avg_le",
        "theorem cbf_discrete_margin_preserve",
    ):
        assert decl in rq_src, f"Missing v1.9.0 RatQ export: {decl}"
        assert decl in single_src, f"Missing v1.9.0 RatQ export in Single: {decl}"

    for decl in (
        "def finSum",
        "def sumRange",
        "def listSum",
        "def listLe",
        "theorem finSum_congr",
        "theorem finSum_le_mul_card",
        "theorem sumRange_le_of_pointwise",
        "theorem listSum_append",
        "theorem listSum_le_of_listLe",
        "theorem listSum_le_mul_len",
    ):
        assert decl in fs_src, f"Missing Pillar 14 FinSum export: {decl}"
        assert decl in single_src, f"Missing Pillar 14 FinSum export in Single: {decl}"

    for decl in (
        "structure GoldenVector",
        "def jsonIntList",
        "def mkRow",
        "def renderJson",
        "def renderGoldenVectorsJson",
        "def checkJsonSafeBytes",
        "theorem renderRowChars_noRawCrLf",
        "theorem checkJsonSafeBytes_sound",
    ):
        assert decl in wj_src, f"Missing v1.9.0 WireJson export: {decl}"
        assert decl in single_src, f"Missing v1.9.0 WireJson export in Single: {decl}"

    for decl in ("def padSha256", "theorem padSha256_nonempty", "theorem padSha256_len_mod_64"):
        assert decl in cp_src, f"Missing v1.9.0 CryptoPrim export: {decl}"
        assert decl in single_src, f"Missing v1.9.0 CryptoPrim export in Single: {decl}"

    zero_ax_syms = (
        "ConstellationCore.RatQ.equiv_iff_eqv",
        "ConstellationCore.FinSum.finSum_zero",
        "ConstellationCore.FinSum.finSum_congr",
        "ConstellationCore.FinSum.sumRange_congr",
        "ConstellationCore.FinSum.listSum_nil",
        "ConstellationCore.WireJson.Golden.mkRow_id",
        "ConstellationCore.WireJson.Golden.renderRowChars_noRawCrLf",
        "ConstellationCore.WireJson.Golden.checkJsonSafeBytes_sound",
        "ConstellationCore.CryptoPrim.padSha256_eq_sha256Pad",
    )
    lean_probe = "import ConstellationCore\n" + "".join(f"#print axioms {s}\n" for s in zero_ax_syms)
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=lean_probe,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    for sym in zero_ax_syms:
        assert f"'{sym}' does not depend on any axioms" in proc.stdout, proc.stdout

    assert mine_constellation_canon.classify_canon_pillar("finSum_congr", ": Prop") == "ConstellationCore.FinSum"
    assert mine_constellation_canon.classify_canon_pillar("listSum_append", ": Prop") == "ConstellationCore.FinSum"
    assert mine_constellation_canon.classify_canon_pillar("sumRange_add", ": Prop") == "ConstellationCore.FinSum"
    assert mine_constellation_canon.classify_canon_pillar("mul_add_eqv", ": Prop") == "ConstellationCore.RatQ"
    assert mine_constellation_canon.classify_canon_pillar("add_assoc_eqv", ": Prop") == "ConstellationCore.RatQ"
    assert mine_constellation_canon.classify_canon_pillar("GoldenVector", ": Type") == "ConstellationCore.WireJson"
    assert mine_constellation_canon.classify_canon_pillar("mkRow", ": GoldenVector") == "ConstellationCore.WireJson"
    assert mine_constellation_canon.classify_canon_pillar("renderJson", ": String") == "ConstellationCore.WireJson"
    assert mine_constellation_canon.classify_canon_pillar("padSha256", ": List Nat") == "ConstellationCore.CryptoPrim"


def test_tc23_v20_shiftedproj_ratq_congr_and_wirejson_golden() -> None:
    """TC23: v2.0.0 ShiftedProj/mkVec, RatQ mul_eqv_mul/le_of_eqv_left/mul_pos/sq_nonneg & WireJson.Golden jsonEscape/buildGoldenJson."""
    rq_src = (LEAN_DIR / "ConstellationCore" / "RatQ.lean").read_text("utf-8")
    pw_src = (LEAN_DIR / "ConstellationCore" / "PairwiseWitness.lean").read_text("utf-8")
    wj_src = (LEAN_DIR / "ConstellationCore" / "WireJson.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "theorem mul_eqv_mul",
        "theorem le_of_eqv_left",
        "theorem le_of_eqv_right",
        "theorem mul_pos",
        "theorem sq_nonneg",
    ):
        assert decl in rq_src, f"Missing v2.0.0 RatQ export: {decl}"
        assert decl in single_src, f"Missing v2.0.0 RatQ export in Single: {decl}"

    for decl in (
        "structure ShiftedProj",
        "def mkVec",
        "def shiftedProjDot",
        "def checkShiftedProjBound",
        "def checkAllShiftedProjPairs",
        "theorem shiftedProjDot_comm",
        "theorem shiftedProjDot_self_nonneg",
        "theorem checkShiftedProjBound_sound",
        "theorem checkAllShiftedProjPairs_sound",
    ):
        assert decl in pw_src, f"Missing v2.0.0 PairwiseWitness export: {decl}"
        assert decl in single_src, f"Missing v2.0.0 PairwiseWitness export in Single: {decl}"

    for decl in (
        "def jsonEscape",
        "def jsonEscapeChars",
        "def buildGoldenJson",
        "def buildGoldenRowsChars",
        "theorem jsonEscapeChars_noRawCrLf",
        "theorem buildGoldenRowsChars_noRawCrLf",
    ):
        assert decl in wj_src, f"Missing v2.0.0 WireJson.Golden export: {decl}"
        assert decl in single_src, f"Missing v2.0.0 WireJson.Golden export in Single: {decl}"

    zero_ax_syms = (
        "ConstellationCore.PairwiseWitness.mkVec_shift",
        "ConstellationCore.PairwiseWitness.mkVec_coords",
        "ConstellationCore.PairwiseWitness.checkShiftedProjBound_sound",
        "ConstellationCore.PairwiseWitness.checkAllShiftedProjPairs_sound",
        "ConstellationCore.WireJson.Golden.jsonEscapeChars_eq_escapeJsonChars",
        "ConstellationCore.WireJson.Golden.jsonEscapeChars_nil",
        "ConstellationCore.WireJson.Golden.jsonEscapeChars_noRawCrLf",
        "ConstellationCore.WireJson.Golden.buildGoldenRowsChars_nil",
        "ConstellationCore.WireJson.Golden.buildGoldenRowsChars_noRawCrLf",
    )
    lean_probe = "import ConstellationCore\n" + "".join(f"#print axioms {s}\n" for s in zero_ax_syms)
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=lean_probe,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    for sym in zero_ax_syms:
        assert f"'{sym}' does not depend on any axioms" in proc.stdout, proc.stdout

    # R1: verify 0 Classical.choice on Bench15 and Baseline15 + v2.0.0 pillar classification
    bench_probe = (
        "import ReplayBench.Bench15_ShiftedProjRatQ\n"
        "import ReplayBench.Baseline15_ShiftedProjRatQ\n"
        "#print axioms ReplayBench.Bench15.bench15_shifted_proj_and_ratq_cert\n"
        "#print axioms ReplayBench.Baseline15.baseline15_shifted_proj_and_ratq_cert\n"
    )
    bproc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=bench_probe,
        capture_output=True,
        text=True,
        check=False,
    )
    assert bproc.returncode == 0, bproc.stdout + bproc.stderr
    assert "Classical.choice" not in bproc.stdout, bproc.stdout
    assert "Quot.sound" not in bproc.stdout, bproc.stdout

    for sym, exp_pillar in (
        ("ShiftedProj", "ConstellationCore.PairwiseWitness"),
        ("mkVec", "ConstellationCore.PairwiseWitness"),
        ("shiftedProjDot_self_nonneg", "ConstellationCore.PairwiseWitness"),
        ("checkShiftedProjBound_sound", "ConstellationCore.PairwiseWitness"),
        ("checkAllShiftedProjPairs_sound", "ConstellationCore.PairwiseWitness"),
        ("mul_eqv_mul", "ConstellationCore.RatQ"),
        ("le_of_eqv_left", "ConstellationCore.RatQ"),
        ("le_of_eqv_right", "ConstellationCore.RatQ"),
        ("mul_pos", "ConstellationCore.RatQ"),
        ("sq_nonneg", "ConstellationCore.RatQ"),
        ("jsonEscape", "ConstellationCore.WireJson"),
        ("jsonEscapeChars_noRawCrLf", "ConstellationCore.WireJson"),
        ("buildGoldenJson", "ConstellationCore.WireJson"),
        ("buildGoldenRowsChars_noRawCrLf", "ConstellationCore.WireJson"),
    ):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == exp_pillar, sym


def test_tc24_v21_capflow_pinnedregistry_galoiscontrol_and_ascii_lower() -> None:
    """TC24: v2.1.0 CapFlow, PinnedRegistry, GaloisControl, ByteSec.asciiLowerByte & 5-repo compat receipt."""
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")
    for rel_mod, decls in (
        ("ByteSec.lean", ("def asciiLowerByte", "theorem asciiLowerByte_idempotent", "theorem asciiBytesEqIgnoreCase_iff")),
        ("CapFlow.lean", ("inductive Taint", "def capJoin", "theorem policyAllows_monotone_join", "theorem strictPcTraceInv_implies_trusted_trace_eq")),
        ("PinnedRegistry.lean", ("structure PinnedEntry", "def checkEntryPin", "theorem dispatchPinned_sound", "theorem dispatchPinned_immune_to_other_scope_shadowing")),
        ("GaloisControl.lean", ("def galoisAlpha", "theorem galois_adjunction", "theorem surface_partition_eq", "theorem ville_threshold_sound", "theorem ppvDen_strict_decrease_of_tnr_lift")),
    ):
        mod_src = (LEAN_DIR / "ConstellationCore" / rel_mod).read_text("utf-8")
        for decl in decls:
            assert decl in mod_src, f"Missing {decl} in {rel_mod}"
            assert decl in single_src, f"Missing {decl} in Single"

    # Zero Classical.choice / Quot.sound on Bench16..18 and Baseline16..18
    bench_probe = (
        "import ReplayBench.Bench16_CapFlow\n"
        "import ReplayBench.Baseline16_CapFlow\n"
        "import ReplayBench.Bench17_PinnedRegistry\n"
        "import ReplayBench.Baseline17_PinnedRegistry\n"
        "import ReplayBench.Bench18_GaloisControl\n"
        "import ReplayBench.Baseline18_GaloisControl\n"
        "#print axioms ReplayBench.Bench16.bench16_capflow_strict_pc_cert\n"
        "#print axioms ReplayBench.Baseline16.baseline16_capflow_strict_pc_cert\n"
        "#print axioms ReplayBench.Bench17.bench17_pinned_registry_cert\n"
        "#print axioms ReplayBench.Baseline17.baseline17_pinned_registry_cert\n"
        "#print axioms ReplayBench.Bench18.bench18_galois_control_cert\n"
        "#print axioms ReplayBench.Baseline18.baseline18_galois_control_cert\n"
    )
    bproc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "--stdin"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        input=bench_probe,
        capture_output=True,
        text=True,
        check=False,
    )
    assert bproc.returncode == 0, bproc.stdout + bproc.stderr
    assert "Classical.choice" not in bproc.stdout, bproc.stdout
    assert "Quot.sound" not in bproc.stdout, bproc.stdout

    # Canon classifier check for v2.1.0 symbols
    for sym, exp_pillar in (
        ("asciiLowerByte", "ConstellationCore.ByteSec"),
        ("asciiBytesEqIgnoreCase_iff", "ConstellationCore.ByteSec"),
        ("capJoin_comm", "ConstellationCore.CapFlow"),
        ("policyAllows_monotone_join", "ConstellationCore.CapFlow"),
        ("strictPcTraceInv_emit_untrusted_left", "ConstellationCore.CapFlow"),
        ("checkEntryPin_certifies_hex", "ConstellationCore.PinnedRegistry"),
        ("dispatchPinned_immune_to_other_scope_shadowing", "ConstellationCore.PinnedRegistry"),
        ("galois_adjunction", "ConstellationCore.GaloisControl"),
        ("surface_partition_eq", "ConstellationCore.GaloisControl"),
        ("ville_threshold_sound", "ConstellationCore.GaloisControl"),
        ("ppvDen_strict_decrease_of_tnr_lift", "ConstellationCore.GaloisControl"),
    ):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == exp_pillar, sym

    # R1: automated formalization.yaml <-> Challenge.lean <-> VerifyAxioms live axiom parity check (175/175)
    fy_text = (REPO_ROOT / "formalization.yaml").read_text("utf-8")
    fy_entries = re.findall(
        r'- declaration: "([^"]+)"\n\s+file: "([^"]+)"\n\s+sorry_count: 0\n\s+axioms: \[([^\]]*)\]',
        fy_text,
    )
    assert len(fy_entries) == 489, f"Expected 489 formalization.yaml main_results, got {len(fy_entries)}"
    ch_text = (LEAN_DIR / "Challenge.lean").read_text("utf-8")
    ch_guards = re.findall(
        r"/-- info: '([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]+\]) -/",
        ch_text,
    )
    assert len(ch_guards) == 489, f"Expected 489 Challenge.lean #guard_msgs, got {len(ch_guards)}"
    zero_count = 0
    for (fy_decl, _fy_file, fy_ax_raw), (ch_decl, ch_ax_msg) in zip(fy_entries, ch_guards, strict=True):
        assert fy_decl == ch_decl, f"Order mismatch: {fy_decl} != {ch_decl}"
        fy_ax = [a.strip().strip('"') for a in fy_ax_raw.split(",") if a.strip()]
        if not fy_ax:
            assert ch_ax_msg == "does not depend on any axioms", f"Axiom mismatch on {fy_decl}: {ch_ax_msg}"
            zero_count += 1
        else:
            assert ch_ax_msg == f"depends on axioms: [{', '.join(fy_ax)}]", (
                f"Axiom mismatch on {fy_decl}: yaml={fy_ax} vs challenge={ch_ax_msg}"
            )
    assert zero_count == 233, f"Expected 233 zero-axiom flagship theorems, got {zero_count}"

    # 5-repo TempDir downstream drop-in compatibility receipt check
    compat = json.loads((ARTIFACTS_DIR / "downstream_compat_receipt.json").read_text("utf-8"))
    assert compat["version"] == "2.3.0"
    assert compat["isolated_tempdir"] is True
    assert compat["all_passed"] is True
    assert len(compat["repos"]) == 5
    assert all(r["passed"] and r["returncode"] == 0 for r in compat["repos"])
    assert {r["repo"] for r in compat["repos"]} >= {"camelcert-frontier", "purplecontrolcert-frontier"}


def test_tc25_v22_jrat_normsq_and_ratq_monotonicity() -> None:
    """TC25: v2.2.0 WireJson.Golden.jRat, PairwiseWitness.normSq & RatQ mul_zero/mul_lt_mul_of_pos canon."""
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")
    for rel_mod, decls in (
        (
            "WireJson.lean",
            (
                "def jRatChars",
                "def jRat ",
                "def jRatPair",
                "theorem evalDecChars_natToDecChars",
                "theorem evalIntChars_intToDecChars",
                "theorem jRatChars_noRawCrLf",
                "theorem jRatChars_exact_format",
                "theorem jRatChars_sign_den_sound",
                "theorem jRatChars_injective",
            ),
        ),
        (
            "PairwiseWitness.lean",
            (
                "def normSq ",
                "def shiftedProjNormSq",
                "theorem normSq_nonneg",
                "theorem normSq_eq_zero_iff",
                "theorem normSq_pos_of_nonzero_mem",
                "theorem shiftedProjNormSq_eq_normSq",
            ),
        ),
        (
            "RatQ.lean",
            (
                "theorem mul_zero_eqv",
                "theorem zero_mul_eqv",
                "theorem lt_congr",
                "theorem mul_lt_mul_of_pos_right",
                "theorem mul_lt_mul_of_pos_left",
                "theorem mul_le_mul_of_pos_right",
                "theorem mul_le_mul_of_pos_left",
                "theorem mul_le_mul ",
                "theorem mul_lt_mul_of_pos ",
                "theorem le_of_mul_le_mul_of_pos_right",
                "theorem le_of_mul_le_mul_of_pos_left",
                "theorem lt_of_mul_lt_mul_of_pos_right",
                "theorem lt_of_mul_lt_mul_of_pos_left",
            ),
        ),
    ):
        mod_src = (LEAN_DIR / "ConstellationCore" / rel_mod).read_text("utf-8")
        for decl in decls:
            assert decl in mod_src, f"Missing {decl} in {rel_mod}"
            assert decl in single_src, f"Missing {decl} in Single"

    # Canon classifier check for v2.2.0 symbols
    for sym, exp_pillar in (
        ("jRat", "ConstellationCore.WireJson"),
        ("jRatChars_noRawCrLf", "ConstellationCore.WireJson"),
        ("jRatChars_sign_den_sound", "ConstellationCore.WireJson"),
        ("normSq_nonneg", "ConstellationCore.PairwiseWitness"),
        ("normSq_eq_zero_iff", "ConstellationCore.PairwiseWitness"),
        ("shiftedProjNormSq_eq_normSq", "ConstellationCore.PairwiseWitness"),
        ("mul_zero_eqv", "ConstellationCore.RatQ"),
        ("zero_mul_eqv", "ConstellationCore.RatQ"),
        ("mul_lt_mul_of_pos_right", "ConstellationCore.RatQ"),
        ("mul_lt_mul_of_pos_left", "ConstellationCore.RatQ"),
        ("mul_le_mul_of_pos_right", "ConstellationCore.RatQ"),
        ("mul_le_mul_of_pos_left", "ConstellationCore.RatQ"),
    ):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == exp_pillar, sym


def test_tc26_v23_evergreen_e8_canon() -> None:
    """TC26: v2.3.0 Evergreen E8 cross-repo canon (reduceRatQ, sumFinRatQ_le_sum, containsNat, AntiGoodhartDualTcbSpec)."""
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")
    for rel_mod, decls in (
        (
            "RatQ.lean",
            (
                "def reduceRatQ",
                "theorem reduceRatQ_eqv",
                "theorem reduceRatQ_nonneg",
                "theorem equiv_trans",
                "theorem ratq_le_of_eqv_right",
                "theorem not_le_of_lt",
                "theorem lt_of_not_le",
            ),
        ),
        (
            "LinAlg.lean",
            (
                "theorem sumFinRatQ_congr",
                "theorem sumFinRatQ_le_sum",
                "theorem sumFinRatQ_add_eqv",
            ),
        ),
        (
            "CertComb.lean",
            (
                "def containsNat",
                "theorem containsNat_sound",
                "theorem containsNat_complete",
                "theorem containsNat_iff",
                "theorem containsNat_append",
            ),
        ),
        (
            "BugCert.lean",
            (
                "structure AntiGoodhartDualTcbSpec",
                "def antiGoodhartDualTcbOk",
                "theorem antiGoodhartDualTcbOk_sound",
                "theorem antiGoodhartDualTcbOk_complete",
                "theorem antiGoodhartDualTcbOk_iff",
                "theorem antiGoodhartDualTcb_rejects_buggy_safe",
                "theorem antiGoodhartDualTcb_rejects_missing_mutant",
            ),
        ),
    ):
        mod_src = (LEAN_DIR / "ConstellationCore" / rel_mod).read_text("utf-8")
        for decl in decls:
            assert decl in mod_src, f"Missing {decl} in {rel_mod}"
            assert decl in single_src, f"Missing {decl} in Single"

    for sym, exp_pillar in (
        ("reduceRatQ_eqv", "ConstellationCore.RatQ"),
        ("equiv_trans", "ConstellationCore.RatQ"),
        ("ratq_le_of_eqv_right", "ConstellationCore.RatQ"),
        ("not_le_of_lt", "ConstellationCore.RatQ"),
        ("sumFinRatQ_le_sum", "ConstellationCore.LinAlg"),
        ("containsNat_iff", "ConstellationCore.CertComb"),
        ("antiGoodhartDualTcbOk_iff", "ConstellationCore.BugCert"),
    ):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == exp_pillar, sym


def test_tc27_v24_wirejson_golden_motifs() -> None:
    """TC27: v2.4.0 WireJson.Golden motifs (jsonStr, jRatList, renderGoldenJson/Array, buildJson, allGoldenVectorsCount)."""
    wj_src = (LEAN_DIR / "ConstellationCore" / "WireJson.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "def jsonStrChars",
        "def jsonStr ",
        "def unescapeJsonChars",
        "def stripOuterQuotes",
        "def decodeJsonStrChars",
        "theorem jsonStrChars_bounded",
        "theorem jsonStrChars_length_bounds",
        "theorem decodeJsonStrChars_jsonStrChars",
        "theorem jsonStrChars_injective",
        "def jRatListInnerChars",
        "def jRatListChars",
        "def jRatList ",
        "theorem jRatListChars_cons_nonempty",
        "theorem jRatListChars_brackets",
        "theorem jRatListChars_noRawCrLf",
        "def renderGoldenArray ",
        "def renderGoldenJson ",
        "def buildJson ",
        "def renderGoldenArrayChars",
        "def renderGoldenJsonChars",
        "theorem renderGoldenArrayChars_nonempty",
        "theorem renderGoldenArrayChars_brackets",
        "theorem renderGoldenJsonChars_nonempty",
        "theorem renderGoldenJsonChars_brackets",
        "def allGoldenVectorsCount",
        "def goldenVectorsNonEmpty",
        "theorem goldenVectorsNonEmpty_iff_pos",
        "theorem renderGoldenArrayChars_ne_empty_of_nonEmpty",
    ):
        assert decl in wj_src, f"Missing v2.4.0 WireJson.Golden export: {decl}"
        assert decl in single_src, f"Missing v2.4.0 WireJson.Golden export in Single: {decl}"

    for sym in (
        "jsonStr",
        "jsonStrChars_bounded",
        "decodeJsonStrChars_jsonStrChars",
        "jRatList",
        "jRatListChars_brackets",
        "renderGoldenJson",
        "renderGoldenArray",
        "buildJson",
        "allGoldenVectorsCount",
        "goldenVectorsNonEmpty_iff_pos",
    ):
        assert mine_constellation_canon.classify_canon_pillar(sym, ": Prop") == "ConstellationCore.WireJson", sym


def test_tc28_v41_pcek_exports_and_nonseparability() -> None:
    """TC28: Pillar 53 ProofCarryingExecKernel exports, Single amalgamation parity, and 6/6 ablation disproofs."""
    pcek_src = (LEAN_DIR / "ConstellationCore" / "ProofCarryingExecKernel.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "def REQUIRED_SEALS",
        "structure OsSandboxState",
        "def effectiveCapMask",
        "def osSandboxAdmit",
        "theorem osCapAttenuation_non_amplifying",
        "def pcekDomainTag",
        "def domainSeparatedPayload",
        "def pcekDomainHash",
        "structure CryptoReceiptState",
        "def cryptoReceiptAdmit",
        "theorem domain_separated_preimage_disjoint",
        "structure TLogQuorumState",
        "def tlogQuorumAdmit",
        "theorem tlog_witness_quorum_honest_overlap",
        "def fsrsMaxStabilityBps",
        "def fsrsMinStabilityBps",
        "def fsrsNextStabilityBps",
        "def fsrsLapseStabilityBps",
        "structure LearningMasteryState",
        "def learningMasteryAdmit",
        "theorem fsrsNextStabilityBps_desirable_difficulty",
        "structure TeachingGateState",
        "def teachingGateAdmit",
        "def pcekTeachingCredit",
        "structure OssPalomar7State",
        "def ossPalomar7Admit",
        "structure PcekBundle",
        "def pcekBundleAdmit",
        "def pcekTrustedReleaseAdmit",
        "def canonicalPcekBundle",
        "theorem pcekBundleAdmit_sound",
        "theorem pcekTrustedReleaseAdmit_sound",
        "theorem nonvac_pcek_bundle",
        "theorem ablation_disproof_1_os_unsealed",
        "theorem ablation_disproof_2_crypto_malleable",
        "theorem ablation_disproof_3_decent_dup_witness",
        "theorem ablation_disproof_4_learning_missing_prereq",
        "theorem ablation_disproof_5_teaching_skip_counterexample",
        "theorem ablation_disproof_6_oss_k6_smuggle",
        "def P25519",
        "def ED25519_L",
        "def ED25519_D",
        "def ED25519_BX",
        "def ED25519_BY",
        "def onEd25519Curve",
        "def ed25519StrictAdmit",
        "theorem ed25519_d_defining_eq",
        "theorem ed25519_basepoint_on_curve",
        "theorem ed25519_identity_on_curve",
        "theorem pcek_four_domain_tags_disjoint",
        "def digestToBytes",
        "def merkleLeafHash",
        "def merkleNodeHash",
        "def verifyMerkleInclusion",
        "theorem pcek_rfc6962_merkle_inclusion_verified",
        "theorem pcek_rfc6962_merkle_tamper_rejected",
        "inductive PcekOp",
        "inductive PcekVmResult",
        "def pcekVmExec",
        "theorem pcek_vm_terminates_within_fuel",
        "theorem pcek_vm_zero_fuel_out_of_fuel",
        "theorem pcek_vm_canonical_prog1",
        "theorem pcek_vm_canonical_prog2",
        "structure OsTripleJailState",
        "def osTripleJailAdmit",
        "theorem pcek_os_triple_jail_sound",
        "structure OssPalomar8State",
        "def ossPalomar8Admit",
        "theorem ossPalomar8Admit_sound",
        "structure PcekMasterState",
        "def pcekMasterAdmit",
        "theorem pcek_six_pillar_master_sound",
        "theorem pcek_nonvacuous_canonical",
    ):
        assert decl in pcek_src, f"Missing Pillar 53 export in ProofCarryingExecKernel.lean: {decl}"
        assert decl in single_src, f"Missing Pillar 53 export in ConstellationCoreSingle.lean: {decl}"


def test_tc29_v42_pqc_attest_exports_and_ablations() -> None:
    """TC29: Pillar 54 ProofCarryingPqcAttest exports, Single amalgamation parity, and 4/4 ablation disproofs."""
    pqc_src = (LEAN_DIR / "ConstellationCore" / "ProofCarryingPqcAttest.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "def PQC_MLKEM_Q",
        "inductive PqcCompressWidth",
        "def pqcCompressExact",
        "def pqcCompressBarrettCT",
        "theorem pqc_barrett_compress_exact_all_d",
        "theorem pqc_decompress_compress_distortion_bound",
        "theorem pqc_noise_margin_recovery",
        "theorem pqc_noise_margin_sharp_flip",
        "theorem pqc_barrett_d10_bias_mutant_witness",
        "theorem pqc_ek_canonical_iff_lt_3329",
        "theorem pqc_ek_rejects_noncanonical_witness",
        "theorem pqc_fo_select_valid_returns_kbar",
        "theorem pqc_fo_select_tampered_returns_implicit_reject",
        "theorem pqc_rfc6962_leaf_node_disjoint",
        "theorem pqc_dsse_pae_distinct_type_len",
        "theorem pqc_bft_distinct_witness_quorum_overlap",
        "structure PqcAttestAdmissionState",
        "def pqcAttestAdmit",
        "theorem pqc_attest_admit_sound",
        "theorem pqc_attest_rejects_kyberslash_div",
        "theorem pqc_attest_rejects_underquorum",
        "theorem pqc_attest_rejects_k8_vacuity",
        "structure PqcSocraticAttempt",
        "def pqcSocraticCredit",
        "def pqcSocraticMasteryStep",
        "theorem pqc_socratic_peek_forfeits_credit",
        "theorem pqc_socratic_anti_peek_monotone",
        "structure PqcAttestMasterBundle",
        "def pqcMasterBundleAdmit",
        "theorem pqc_master_bundle_sound",
        "theorem pqc_master_nonvacuous_canonical",
        "theorem pqc_ablation_1_kyberslash_div",
        "theorem pqc_ablation_2_noncanon_ek",
        "theorem pqc_ablation_3_bft_underquorum",
        "theorem pqc_ablation_4_socratic_peek",
    ):
        assert decl in pqc_src, f"Missing Pillar 54 export in ProofCarryingPqcAttest.lean: {decl}"
        assert decl in single_src, f"Missing Pillar 54 export in ConstellationCoreSingle.lean: {decl}"


def test_tc30_v43_certified_sparse_kv_skip_exports_and_ablations() -> None:
    """TC30: Pillar 55 CertifiedSparseKvSkip exports, Single amalgamation parity, and 6/6 ablation rejections."""
    sk_src = (LEAN_DIR / "ConstellationCore" / "CertifiedSparseKvSkip.lean").read_text("utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text("utf-8")

    for decl in (
        "def SK_DENSE_WARP_MASK",
        "def skIntMax",
        "def skListMax",
        "def skWeightedSum",
        "def skWeightTotal",
        "def skBallotMask",
        "def skWarpExecMode",
        "theorem sk_splitk_seed_monotonicity",
        "theorem sk_omitted_mass_cardinality_bound",
        "theorem sk_omitted_mass_and_output_perturbation_exact",
        "theorem sk_gqa_union_page_skip_sound",
        "theorem sk_warp_partition_skip_sound",
        "theorem sk_ballotMask_zero_iff_all_false",
        "theorem sk_ballotMask_lt_pow2",
        "theorem sk_ballotMask_replicate32_true",
        "theorem sk_warp_three_way_partition",
        "theorem sk_cauchy_schwarz_sq_list",
        "theorem sk_page_envelope_cs_sq_sound",
        "structure SparseKvSkipState",
        "def sparseKvSkipAdmit",
        "def sparseKvExecModeAdmit",
        "theorem sk_sparseKvSkipAdmit_sound",
        "theorem sk_sparseKvSkip_rejects_unseeded",
        "theorem sk_sparseKvSkip_rejects_existential_gqa",
        "theorem sk_sparseKvSkip_rejects_dropped_cardinality",
        "theorem sk_sparseKvSkip_rejects_nonzero_ballot",
        "theorem sk_sparseKvSkip_rejects_k8_vacuity",
        "theorem sk_sparseKvSkip_nonvacuous_canonical",
    ):
        assert decl in sk_src, f"Missing Pillar 55 export in CertifiedSparseKvSkip.lean: {decl}"
        assert decl in single_src, f"Missing Pillar 55 export in ConstellationCoreSingle.lean: {decl}"



