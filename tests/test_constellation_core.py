"""Offline hard-negative (HN1-HN8) and structural test suite for ConstellationCore v1.0.0."""

from __future__ import annotations

import json
import os
import re
import shutil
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
    """HN1: Injecting any synthetic embargoed sentinel into ledger fails closed with 0 rows emitted."""
    for idx, forbidden in enumerate(sorted(SYNTHETIC_EMBARGO_SENTINELS)):
        repos_root = tmp_path / f"repos_{forbidden}"
        (repos_root / forbidden).mkdir(parents=True)
        (repos_root / forbidden / "Leak.lean").write_text(
            "theorem leaked (x : Int) : 0 ≤ x * x := by decide\n", encoding="utf-8"
        )
        ledger = tmp_path / f"ledger_{forbidden}.json"
        if idx == 0:
            # Case A: repo appears both as embargoed and promoted to SHIPPED_ZENODO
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
            # Case B: repo flagged embargoed / passed in dynamic forbidden set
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
            )
        assert not catalog.exists()
        assert not (staging / "data" / "declarations.parquet").exists()


def test_hn2_frozen_repo_excluded(tmp_path: Path) -> None:
    """HN2: Injecting a FREEZE_IMMUTABLE repo yields 0 indexed declarations in public Parquet."""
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
    )
    assert rc == 0
    assert summary["shipped_repos_admitted"] == 2
    decls = pq.read_table(staging / "data" / "declarations.parquet").to_pydict()
    assert "frozen-secret" not in decls["repo"]
    assert set(decls["repo"]) == {"shipped-a", "shipped-b"}


def test_hn3_synthetic_taint_leak_fail_closed() -> None:
    """HN3: Synthetic edge from Mathlib/tainted decl to canon candidate fires PROOF_TAINT_LEAK_DETECTED."""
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

    # Also verify live mined catalog has clean_taint_leaks == 0
    live_catalog = json.loads((ARTIFACTS_DIR / "constellation_canon_catalog.json").read_text("utf-8"))
    assert live_catalog["clean_taint_leaks"] == 0


def test_hn4_binder_modulo_equivalence_and_non_collision() -> None:
    """HN4: Alpha/binder-equivalent theorems merge while `<` vs `<=` stay strictly distinct."""
    sig1, h1 = mine_constellation_canon.canonicalize_signature("(x : Int) : 0 ≤ x * x")
    sig2, h2 = mine_constellation_canon.canonicalize_signature("(a : Int) : 0 <= a * a")
    sig3, h3 = mine_constellation_canon.canonicalize_signature("(z : Int) : z * z ≥ 0")
    sig_strict, h_strict = mine_constellation_canon.canonicalize_signature("(x : Int) : 0 < x * x")

    assert sig1 == sig2 == sig3
    assert h1 == h2 == h3
    assert h_strict != h1
    assert sig_strict != sig1

    # Commutative + binder permutation check
    _, h_add1 = mine_constellation_canon.canonicalize_signature("(a b : Int) : a + b = b + a")
    _, h_add2 = mine_constellation_canon.canonicalize_signature("(y : Int) (x : Int) : x + y = y + x")
    assert h_add1 == h_add2


def test_hn5_amalgamation_drift_rejection(tmp_path: Path) -> None:
    """HN5: Mutating 1 byte of any module causes build_amalgamation.py --check to fail closed."""
    tmp_core = tmp_path / "lean" / "ConstellationCore"
    tmp_dist = tmp_path / "dist"
    shutil.copytree(LEAN_DIR / "ConstellationCore", tmp_core)
    tmp_dist.mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "dist" / "ConstellationCoreSingle.lean", tmp_dist / "ConstellationCoreSingle.lean")

    # Unmodified copy passes --check
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 0

    # Mutate 1 byte in RatQ.lean
    ratq = tmp_core / "RatQ.lean"
    orig = ratq.read_bytes()
    ratq.write_bytes(orig + b"\n")
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 1


def test_hn6_golden_vector_corruption_rejection(tmp_path: Path) -> None:
    """HN6: Mutating 1 SHA-256 hex digit or 1 RatQ numerator causes verify_golden_vectors to fail closed."""
    golden_src = ARTIFACTS_DIR / "golden_vectors.json"
    assert verify_golden_vectors.main(["--input", str(golden_src)]) == 0

    base = json.loads(golden_src.read_text(encoding="utf-8"))

    # Case A: flip 1 hex digit in NIST SHA-256 "abc"
    bad_sha = json.loads(json.dumps(base))
    for vec in bad_sha["crypto_cases"]["sha256_vectors"]:
        if vec["name"] == "nist_abc":
            h = vec["digest_hex"]
            flipped = ("0" if h[0] != "0" else "1") + h[1:]
            vec["digest_hex"] = flipped
    bad_sha_path = tmp_path / "bad_sha.json"
    bad_sha_path.write_text(json.dumps(bad_sha), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_sha_path)]) == 1

    # Case B: mutate 1 RatQ numerator
    bad_rat = json.loads(json.dumps(base))
    bad_rat["ratq_cases"][0]["add"]["num"] += 1
    bad_rat_path = tmp_path / "bad_rat.json"
    bad_rat_path.write_text(json.dumps(bad_rat), encoding="utf-8")
    assert verify_golden_vectors.main(["--input", str(bad_rat_path)]) == 1


def test_hn7_parquet_roundtrip_and_hygiene() -> None:
    """HN7: PyArrow == DuckDB parity across all 4 Parquet tables, 0 local paths, 0 secrets, 0 embargo leaks."""
    data_dir = STAGING_DIR / "data"
    parquet_paths = {
        "declarations": data_dir / "declarations.parquet",
        "equivalence_classes": data_dir / "equivalence_classes.parquet",
        "dependency_edges": data_dir / "dependency_edges.parquet",
        "canon_mappings": data_dir / "canon_mappings.parquet",
    }
    for path in parquet_paths.values():
        assert path.is_file(), f"Missing Parquet split: {path}"

    counts = mine_constellation_canon.verify_pyarrow_duckdb_parity(parquet_paths)
    assert counts["declarations"] > 100_000
    assert counts["equivalence_classes"] > 100
    assert counts["dependency_edges"] > 1_000
    assert counts["canon_mappings"] >= 50

    forbidden_names = mine_constellation_canon.derive_forbidden_mention_names(
        mine_constellation_canon.DEFAULT_LEDGER,
        extra_forbidden=SYNTHETIC_EMBARGO_SENTINELS,
    )
    embargo_re = mine_constellation_canon.build_forbidden_mention_re(forbidden_names)

    catalog = json.loads((ARTIFACTS_DIR / "constellation_canon_catalog.json").read_text("utf-8"))
    expected_lineage = catalog["ledger_lineage_sha256"].encode("utf-8")
    for split, path in parquet_paths.items():
        tbl = pq.read_table(path)
        assert tbl.schema.metadata is not None
        assert tbl.schema.metadata.get(b"ledger_lineage_sha256") == expected_lineage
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
        ARTIFACTS_DIR / "constellation_canon_catalog.json",
        ARTIFACTS_DIR / "golden_vectors.json",
        ARTIFACTS_DIR / "replay_compression_receipt.json",
        STAGING_DIR / "README.md",
        REPO_ROOT / "dist" / "ConstellationCoreSingle.lean",
    ):
        body = text_path.read_text(encoding="utf-8")
        assert not MACHINE_PATH_RE.search(body), f"Machine path leak in {text_path.name}"
        if embargo_re is not None:
            assert not embargo_re.search(body), f"Non-shipped mention leak in {text_path.name}"
        assert not SECRET_RE.search(body), f"Secret regex hit in {text_path.name}"


def test_hn8_replay_loc_compression_gate() -> None:
    """HN8: All 5 ReplayBench consumer tasks achieve >= 60% net proof-LOC reduction and match receipt."""
    live = build_amalgamation.measure_replay_compression(REPO_ROOT)
    tracked = json.loads((ARTIFACTS_DIR / "replay_compression_receipt.json").read_text("utf-8"))
    assert live == tracked
    assert live["task_count"] == 5
    assert live["gate_passed"] is True
    overall_pct = live["overall_reduction_pct"]
    min_pct = live["min_task_reduction_pct"]
    assert isinstance(overall_pct, float | int) and overall_pct >= 60.0
    assert isinstance(min_pct, float | int) and min_pct >= 60.0


def test_layout_toolchain_and_zero_mathlib_invariants() -> None:
    """Verify W3 layout: no root lean-toolchain, pinned lean/lean-toolchain, 0 Mathlib, 100% VerifyAxioms coverage."""
    assert not (REPO_ROOT / "lean-toolchain").exists()
    assert (LEAN_DIR / "lean-toolchain").read_text("utf-8").strip() == "leanprover/lean4:v4.37.0"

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
            fqn = f"ConstellationCore.{stem}.{m.group(1)}"
            assert f"#print axioms {fqn}" in verify_text, f"Missing from VerifyAxioms.lean: {fqn}"
            core_theorems += 1
    assert core_theorems >= 80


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
    )
    assert rc == 3
    assert summary["stopped"] is True
    assert summary["reason"] == "stop_file"


def test_lean_verify_axioms_zero_classical_choice() -> None:
    """Run VerifyAxioms.lean and enforce strictly <= {propext, Quot.sound} with 0 Classical.choice."""
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms failed:\n{proc.stdout}\n{proc.stderr}"
    lines = [ln for ln in proc.stdout.splitlines() if "ConstellationCore." in ln]
    assert len(lines) >= 83
    for ln in lines:
        assert "Classical.choice" not in ln, f"Forbidden Classical.choice leak: {ln}"
        assert "sorryAx" not in ln, f"Forbidden sorryAx leak: {ln}"
        assert "ofReduceBool" not in ln, f"Forbidden ofReduceBool leak: {ln}"
        assert "trustCompiler" not in ln, f"Forbidden trustCompiler leak: {ln}"


def test_lean_neg_controls_genuine_kernel_refutations() -> None:
    """All 8 lean/neg/neg_01..08_*.lean must exit rc=1 on genuine Lean kernel/axiom refutation."""
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 8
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
