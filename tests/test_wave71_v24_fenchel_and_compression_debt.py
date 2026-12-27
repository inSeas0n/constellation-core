"""Wave 71-C verification suite: Pillar 18 FenchelDual, neg_54..56, amalgamation & Compression-Debt Auditor."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from scripts import build_amalgamation, compression_debt_audit

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
ARTIFACTS_DIR = REPO_ROOT / "artifacts"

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


def _sample_catalog() -> dict[str, Any]:
    return {
        "schema": "constellation_core.canon_catalog.v1",
        "version": "2.4.0-fixture",
        "total_declarations": 10_000,
        "shared_equivalence_classes": 20,
        "positive_mdl_classes": 18,
        "total_positive_mdl_chars": 100_000.0,
        "total_catalog_chars": 500_000.0,
        "canon_mappings_exported": 12,
        "clean_taint_leaks": 0,
        "pillar_count": 2,
        "pillar_summary": {
            "ConstellationCore.RatQ": {"mapped_classes": 8, "positive_mdl_chars": 45_000.0},
            "ConstellationCore.LinAlg": {"mapped_classes": 4, "positive_mdl_chars": 25_000.0},
        },
        "top_equivalence_classes": [
            {
                "canon_sig_hash": "hash_fenchel_1",
                "representative_name": "fenchel_dual_single_lag_lb",
                "canon_sig": "(M w K lin quad L q : Int) : Prop",
                "repo_count": 6,
                "instance_count": 12,
                "avg_char_len": 1500.0,
                "babble_mdl_delta_chars": 15_000.0,
                "mdl_weighted_score": 30_000.0,
                "target_pillar": "catalog_only",
            },
            {
                "canon_sig_hash": "hash_cs_1",
                "representative_name": "cauchy_schwarz_sq_list",
                "canon_sig": "(xs ys : List Int) : Prop",
                "repo_count": 5,
                "instance_count": 10,
                "avg_char_len": 1200.0,
                "babble_mdl_delta_chars": 10_000.0,
                "mdl_weighted_score": 20_000.0,
                "target_pillar": "catalog_only",
            },
            {
                "canon_sig_hash": "hash_ratq_1",
                "representative_name": "le_trans",
                "canon_sig": "(a b c : RatQ) : Prop",
                "repo_count": 10,
                "instance_count": 12,
                "avg_char_len": 900.0,
                "babble_mdl_delta_chars": 9_000.0,
                "mdl_weighted_score": 25_000.0,
                "target_pillar": "ConstellationCore.RatQ",
            },
        ],
    }


def test_w71c_lake_build_all_targets_clean() -> None:
    """`lake build` builds ConstellationCore (18 pillars), Challenge, VerifyAxioms & ReplayBench cleanly."""
    proc = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}"


def test_w71c_fenchel_dual_axioms_clean_and_zero_axiom_witnesses() -> None:
    """Pillar 18 FenchelDual has 33 public theorems, <= {propext}, 0 forbidden axioms, and 4 zero-axiom witnesses."""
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
    fenchel_lines = [ln for ln in norm.splitlines() if "ConstellationCore.FenchelDual." in ln]
    assert len(fenchel_lines) == 33

    for ln in fenchel_lines:
        assert "Classical.choice" not in ln, f"Classical.choice leak: {ln}"
        assert "Quot.sound" not in ln, f"Quot.sound leak: {ln}"
        assert "sorryAx" not in ln, f"sorryAx leak: {ln}"
        assert "ofReduceBool" not in ln, f"ofReduceBool leak: {ln}"
        assert "trustCompiler" not in ln, f"trustCompiler leak: {ln}"

    zero_witnesses = (
        "ConstellationCore.FenchelDual.fenchel_dual_concrete_witness",
        "ConstellationCore.FenchelDual.cauchy_schwarz_concrete_witness",
        "ConstellationCore.FenchelDual.xor_residual_concrete_witness",
        "ConstellationCore.FenchelDual.step8_mod8_concrete_witness",
    )
    for sym in zero_witnesses:
        assert any(f"'{sym}' does not depend on any axioms" in ln for ln in fenchel_lines), (
            f"Expected zero-axiom witness for {sym}"
        )


def test_w71c_neg_54_to_56_genuine_proof_errors() -> None:
    """Negative controls neg_54..56 MUST fail `lake env lean` with rc=1 and genuine kernel refutations."""
    expected_negs = (
        "neg_54_fenchel_drop_quad_term.lean",
        "neg_55_cauchy_schwarz_reversed.lean",
        "neg_56_step8_mod8_wrong_gap.lean",
    )
    for name in expected_negs:
        neg_path = LEAN_DIR / "neg" / name
        assert neg_path.is_file(), f"Missing negative control: {neg_path}"
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(neg_path)],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            check=False,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 1, f"{name} did not exit rc=1 (got {proc.returncode}):\n{combined}"
        assert not INCIDENTAL_LEAN_ERR_RE.search(combined), f"{name} failed on incidental error:\n{combined}"
        assert "proved that the proposition" in combined, f"{name} lacked kernel refutation marker:\n{combined}"


def test_w71c_amalgamation_includes_fenchel_dual_and_detects_drift(tmp_path: Path) -> None:
    """build_amalgamation --check passes with Pillar 18 FenchelDual and fails closed on 1-byte mutation."""
    assert "FenchelDual.lean" in build_amalgamation.TOPO_MODULES
    assert build_amalgamation.main(["--root", str(REPO_ROOT), "--check"]) == 0

    single_text = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text(encoding="utf-8")
    for needle in (
        "BEGIN AMALGAMATED MODULE: ConstellationCore.FenchelDual",
        "theorem fenchel_sq_ineq",
        "theorem fenchel_dual_single_lag_lb",
        "theorem fenchel_dual_list_sum_lb",
        "theorem cauchy_schwarz_sq_list",
        "theorem cauchy_schwarz_sq_nat",
        "theorem xor_residual_u16_roundtrip",
        "theorem bitplane_u16_split_join_exact",
        "theorem step_improvement_of_mod_eq",
        "theorem fenchel_dual_concrete_witness",
    ):
        assert needle in single_text, f"Missing {needle} in ConstellationCoreSingle.lean"

    # Hard-negative: 1-byte drift in FenchelDual.lean must fail --check
    tmp_core = tmp_path / "lean" / "ConstellationCore"
    tmp_dist = tmp_path / "dist"
    shutil.copytree(LEAN_DIR / "ConstellationCore", tmp_core)
    tmp_dist.mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "dist" / "ConstellationCoreSingle.lean", tmp_dist / "ConstellationCoreSingle.lean")
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 0

    fd_path = tmp_core / "FenchelDual.lean"
    fd_path.write_bytes(fd_path.read_bytes() + b"\n")
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 1


def test_w71c_compression_debt_live_catalog_and_readonly() -> None:
    """compression_debt_audit.py reads live catalog read-only and verifies exact metrics & Pillar 18 reduction."""
    catalog_path = ARTIFACTS_DIR / "constellation_canon_catalog.json"
    before_sha = hashlib.sha256(catalog_path.read_bytes()).hexdigest()

    data = compression_debt_audit.load_catalog(catalog_path)
    report = compression_debt_audit.compute_compression_debt(data)
    assert report["schema"] == "constellation_core.compression_debt_audit.v1"
    assert report["paper_ref"] == "arXiv:2612.04372"
    assert report["total_declarations"] == 212_297
    assert report["shared_equivalence_classes"] == 1_332
    assert report["positive_mdl_classes"] == 1_330
    assert report["mapped_classes"] == 942
    assert report["unfactored_positive_mdl_classes"] == 388
    assert report["factored_mdl_chars"] + report["unfactored_mdl_chars"] == pytest.approx(
        report["total_positive_mdl_chars"], abs=0.05
    )
    assert report["compression_debt_ratio"] + report["factored_coverage_ratio"] == pytest.approx(1.0, abs=1e-5)
    assert 0.0 < report["compression_debt_ratio"] < 1.0
    assert len(report["per_pillar_reuse"]) == 17
    assert len(report["top_unfactored_candidates"]) >= 1
    assert report["top_unfactored_candidates"][0]["target_pillar"] == "catalog_only"

    proj = compression_debt_audit.verify_fenchel_pillar_debt_reduction(data)
    assert proj["strictly_reduced"] is True
    assert proj["delta_unfactored_mdl_chars"] > 0.0
    assert proj["delta_compression_debt_ratio"] > 0.0

    # CLI execution (--json --include-fenchel-projection)
    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "compression_debt_audit.py"),
            "--catalog",
            str(catalog_path),
            "--json",
            "--include-fenchel-projection",
        ],
        cwd=REPO_ROOT,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    cli_report = json.loads(proc.stdout)
    assert cli_report["total_declarations"] == report["total_declarations"]
    assert cli_report["fenchel_dual_projection"]["strictly_reduced"] is True

    # Strictly read-only invariant: catalog file bytes untouched
    after_sha = hashlib.sha256(catalog_path.read_bytes()).hexdigest()
    assert before_sha == after_sha


def test_w71c_compression_debt_monotone_factoring_reduction(tmp_path: Path) -> None:
    """Factoring unfactored duplicate motif classes into Pillar 18 FenchelDual strictly reduces compression debt."""
    fixture = _sample_catalog()
    fixture_path = tmp_path / "fixture_catalog.json"
    fixture_path.write_text(json.dumps(fixture, indent=2) + "\n", encoding="utf-8", newline="\n")

    loaded = compression_debt_audit.load_catalog(fixture_path)
    before = compression_debt_audit.compute_compression_debt(loaded)
    assert before["unfactored_mdl_chars"] == pytest.approx(30_000.0)
    assert before["compression_debt_ratio"] == pytest.approx(0.30)
    assert before["duplicate_mdl_to_catalog_ratio"] == pytest.approx(0.06)
    assert len(before["top_unfactored_candidates"]) == 2
    assert all(c["fenchel_dual_candidate"] for c in before["top_unfactored_candidates"])

    # Step 1: factor 1 duplicate motif into FenchelDual -> strict reduction
    step1_data = compression_debt_audit.factor_classes_into_pillar(
        loaded,
        pillar_name=compression_debt_audit.FENCHEL_PILLAR,
        class_hashes={"hash_fenchel_1"},
    )
    step1 = compression_debt_audit.compute_compression_debt(step1_data)
    assert step1["unfactored_mdl_chars"] == pytest.approx(15_000.0)
    assert step1["compression_debt_ratio"] < before["compression_debt_ratio"]
    assert step1["duplicate_mdl_to_catalog_ratio"] < before["duplicate_mdl_to_catalog_ratio"]
    assert step1["unfactored_positive_mdl_classes"] == before["unfactored_positive_mdl_classes"] - 1
    assert step1["fenchel_dual_pillar_present"] is True

    # Step 2: factor remaining FenchelDual motif automatically -> further strict reduction
    step2_data = compression_debt_audit.factor_classes_into_pillar(
        step1_data,
        pillar_name=compression_debt_audit.FENCHEL_PILLAR,
    )
    step2 = compression_debt_audit.compute_compression_debt(step2_data)
    assert step2["unfactored_mdl_chars"] == pytest.approx(5_000.0)
    assert step2["compression_debt_ratio"] < step1["compression_debt_ratio"]
    assert step2["duplicate_mdl_to_catalog_ratio"] < step1["duplicate_mdl_to_catalog_ratio"]
    assert step2["top_unfactored_candidates"] == []

    # Motif classifier precision check
    assert compression_debt_audit.matches_fenchel_dual_motif("xor_residual_u16_roundtrip")
    assert compression_debt_audit.matches_fenchel_dual_motif("step8_improvement_of_mod8_eq")
    assert not compression_debt_audit.matches_fenchel_dual_motif("sha256_abc_nist")


def test_w71c_compression_debt_fail_closed_hard_negatives(tmp_path: Path) -> None:
    """Hard-negative tests: missing, malformed, inconsistent, or overflowing catalogs MUST fail closed (rc=1)."""
    # 1. Missing file
    missing = tmp_path / "does_not_exist.json"
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NOT_FOUND"):
        compression_debt_audit.load_catalog(missing)
    assert compression_debt_audit.main(["--catalog", str(missing)]) == 1

    # 2. Malformed JSON syntax
    bad_json = tmp_path / "bad_syntax.json"
    bad_json.write_text("{not valid json", encoding="utf-8")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_PARSE_ERROR"):
        compression_debt_audit.load_catalog(bad_json)
    assert compression_debt_audit.main(["--catalog", str(bad_json)]) == 1

    # 3. Non-object root
    bad_root = tmp_path / "list_root.json"
    bad_root.write_text("[1, 2, 3]\n", encoding="utf-8")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_ROOT_NOT_OBJECT"):
        compression_debt_audit.load_catalog(bad_root)

    # 4. Missing required field
    missing_key = _sample_catalog()
    del missing_key["total_positive_mdl_chars"]
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_MISSING_FIELD"):
        compression_debt_audit.validate_catalog(missing_key)

    # 5. Negative number rejected
    neg_val = _sample_catalog()
    neg_val["total_declarations"] = -5
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NEGATIVE_INT"):
        compression_debt_audit.validate_catalog(neg_val)

    # 6. Inconsistent class count (positive_mdl_classes > shared_equivalence_classes)
    bad_classes = _sample_catalog()
    bad_classes["positive_mdl_classes"] = bad_classes["shared_equivalence_classes"] + 1
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INCONSISTENT_CLASSES"):
        compression_debt_audit.validate_catalog(bad_classes)

    # 7. Inconsistent factored MDL exceeding total_positive_mdl_chars
    bad_mdl = _sample_catalog()
    bad_mdl["pillar_summary"]["ConstellationCore.RatQ"]["positive_mdl_chars"] = 999_999.0
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INCONSISTENT_MDL"):
        compression_debt_audit.validate_catalog(bad_mdl)

    # 8. Factor overflow rejected fail-closed
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="FACTOR_OVERFLOW"):
        compression_debt_audit.factor_classes_into_pillar(
            _sample_catalog(),
            pillar_name=compression_debt_audit.FENCHEL_PILLAR,
            additional_unfactored_motifs=[
                {
                    "canon_sig_hash": "overflow_hash",
                    "representative_name": "fenchel_overflow",
                    "babble_mdl_delta_chars": 999_999.0,
                }
            ],
        )


def test_w71c_compression_debt_strict_json_and_edge_hard_negatives(tmp_path: Path) -> None:
    """Regression locks for HIGH-1, HIGH-2 & MEDIUM-3 strict JSON, MDL bounds, overflow & accounting."""
    # HIGH-1: JSON NaN / Infinity / -Infinity rejected via parse_constant
    for bad_const in ("NaN", "Infinity", "-Infinity"):
        raw = json.dumps(_sample_catalog()).replace("30000.0", bad_const, 1)
        bad_const_path = tmp_path / f"bad_const_{bad_const.replace('-', 'neg')}.json"
        bad_const_path.write_text(raw + "\n", encoding="utf-8", newline="\n")
        with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INVALID_JSON_CONSTANT"):
            compression_debt_audit.load_catalog(bad_const_path)
        assert compression_debt_audit.main(["--catalog", str(bad_const_path), "--json"]) == 1

    # HIGH-1: mdl_weighted_score validated for NaN / null / string / negative
    for bad_score, expected_code in (
        (float("nan"), "CATALOG_NONFINITE_OR_NEGATIVE"),
        (None, "CATALOG_INVALID_NUMBER"),
        ("bad", "CATALOG_INVALID_NUMBER"),
        (-10.0, "CATALOG_NONFINITE_OR_NEGATIVE"),
    ):
        bad_cat = _sample_catalog()
        bad_cat["top_equivalence_classes"][0]["mdl_weighted_score"] = bad_score
        with pytest.raises(compression_debt_audit.CatalogValidationError, match=expected_code):
            compression_debt_audit.validate_catalog(bad_cat)

    # HIGH-2: zero tolerance when total_positive_mdl_chars == 0.0 (0.005 > 0.0 must fail closed)
    zero_mdl = _sample_catalog()
    zero_mdl["total_positive_mdl_chars"] = 0.0
    zero_mdl["total_catalog_chars"] = 0.0
    zero_mdl["pillar_summary"] = {
        "ConstellationCore.RatQ": {"mapped_classes": 1, "positive_mdl_chars": 0.005}
    }
    zero_mdl["top_equivalence_classes"] = []
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INCONSISTENT_MDL"):
        compression_debt_audit.validate_catalog(zero_mdl)

    # HIGH-2: top_equivalence_classes item babble_mdl_delta_chars (500 > 100) fails closed
    top_over = _sample_catalog()
    top_over["total_positive_mdl_chars"] = 100.0
    top_over["total_catalog_chars"] = 500.0
    top_over["pillar_summary"] = {"ConstellationCore.RatQ": {"mapped_classes": 2, "positive_mdl_chars": 20.0}}
    top_over["top_equivalence_classes"] = [
        {
            "canon_sig_hash": "over_1",
            "representative_name": "fenchel_big",
            "target_pillar": "catalog_only",
            "repo_count": 3,
            "instance_count": 4,
            "avg_char_len": 100.0,
            "babble_mdl_delta_chars": 500.0,
        }
    ]
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INCONSISTENT_TOP_CLASS_MDL"):
        compression_debt_audit.validate_catalog(top_over)

    # HIGH-2: sum of unfactored top_equivalence_classes > unfactored_mdl_chars fails closed
    unfactored_over = _sample_catalog()
    unfactored_over["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = 25_000.0
    unfactored_over["top_equivalence_classes"][1]["babble_mdl_delta_chars"] = 10_000.0  # sum 35k > 30k unfactored
    with pytest.raises(
        compression_debt_audit.CatalogValidationError,
        match="CATALOG_INCONSISTENT_UNFACTORED_TOP_MDL",
    ):
        compression_debt_audit.validate_catalog(unfactored_over)

    # HIGH-2: FACTOR_OVERFLOW inside top_equivalence_classes loop (0 remaining unfactored classes)
    full_mapped = _sample_catalog()
    full_mapped["positive_mdl_classes"] = 12
    full_mapped["total_positive_mdl_chars"] = 70_000.0
    full_mapped["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = 0.0
    full_mapped["top_equivalence_classes"][1]["babble_mdl_delta_chars"] = 0.0
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="FACTOR_OVERFLOW"):
        compression_debt_audit.factor_classes_into_pillar(
            full_mapped,
            pillar_name=compression_debt_audit.FENCHEL_PILLAR,
            class_hashes={"hash_fenchel_1"},
        )

    # HIGH-2: bad canon_mappings_exported rejected fail-closed
    bad_exported = _sample_catalog()
    bad_exported["canon_mappings_exported"] = "not-an-int"
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INVALID_INT"):
        compression_debt_audit.validate_catalog(bad_exported)

    # MEDIUM-3: total_declarations == 0 or positive_mdl_classes == 0 with total_positive_mdl_chars > 0
    zero_decls_mdl = _sample_catalog()
    zero_decls_mdl["total_declarations"] = 0
    zero_decls_mdl["shared_equivalence_classes"] = 0
    zero_decls_mdl["positive_mdl_classes"] = 0
    zero_decls_mdl["pillar_summary"] = {}
    zero_decls_mdl["top_equivalence_classes"] = []
    with pytest.raises(
        compression_debt_audit.CatalogValidationError,
        match="CATALOG_INCONSISTENT_ZERO_COUNT_WITH_MDL",
    ):
        compression_debt_audit.validate_catalog(zero_decls_mdl)

    # MEDIUM-3: total_catalog_chars < total_positive_mdl_chars (including 0 when mdl > 0)
    for bad_total_chars in (50_000.0, 0.0):
        low_total = _sample_catalog()
        low_total["total_catalog_chars"] = bad_total_chars
        with pytest.raises(
            compression_debt_audit.CatalogValidationError,
            match="CATALOG_INCONSISTENT_TOTAL_CHARS",
        ):
            compression_debt_audit.validate_catalog(low_total)

    # MEDIUM-3: huge int 10**400 triggers OverflowError -> CatalogValidationError
    huge_int_cat = _sample_catalog()
    huge_int_cat["total_positive_mdl_chars"] = 10**400
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NUMBER_OVERFLOW"):
        compression_debt_audit.validate_catalog(huge_int_cat)

    # MEDIUM-3: sum(mapped_classes) > positive_mdl_classes (even when <= shared_equivalence_classes)
    over_mapped_pos = _sample_catalog()
    over_mapped_pos["shared_equivalence_classes"] = 20
    over_mapped_pos["positive_mdl_classes"] = 10  # mapped is 8 + 4 = 12 > 10
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INCONSISTENT_MAPPED"):
        compression_debt_audit.validate_catalog(over_mapped_pos)

    # MEDIUM-3: non-matching class_hashes MUST NOT create a phantom empty pillar entry
    no_match = compression_debt_audit.factor_classes_into_pillar(
        _sample_catalog(),
        pillar_name=compression_debt_audit.FENCHEL_PILLAR,
        class_hashes={"nonexistent_hash"},
    )
    assert compression_debt_audit.FENCHEL_PILLAR not in no_match["pillar_summary"]
    assert no_match["pillar_count"] == 2

    # MEDIUM-3: verify_fenchel_pillar_debt_reduction reports EXACT total motifs_factored
    # (_sample_catalog has 2 matching unfactored FenchelDual top classes + 1 additional motif => 3 exact!)
    proj = compression_debt_audit.verify_fenchel_pillar_debt_reduction(
        _sample_catalog(),
        fenchel_motifs=[
            {
                "canon_sig_hash": "extra_p18_step8",
                "representative_name": "step8_improvement_of_mod8_eq",
                "babble_mdl_delta_chars": 2_000.0,
            }
        ],
    )
    assert proj["motifs_factored"] == 3
    assert proj["delta_unfactored_mdl_chars"] == pytest.approx(27_000.0)
    assert proj["strictly_reduced"] is True


def test_w71c_lf_line_endings_hygiene() -> None:
    """All Wave 71-C files MUST be strictly 100% LF (zero CR bytes)."""
    paths = (
        LEAN_DIR / "ConstellationCore.lean",
        LEAN_DIR / "ConstellationCore" / "FenchelDual.lean",
        LEAN_DIR / "Challenge.lean",
        LEAN_DIR / "VerifyAxioms.lean",
        LEAN_DIR / "neg" / "neg_54_fenchel_drop_quad_term.lean",
        LEAN_DIR / "neg" / "neg_55_cauchy_schwarz_reversed.lean",
        LEAN_DIR / "neg" / "neg_56_step8_mod8_wrong_gap.lean",
        REPO_ROOT / "dist" / "ConstellationCoreSingle.lean",
        REPO_ROOT / "formalization.yaml",
        REPO_ROOT / "scripts" / "build_amalgamation.py",
        REPO_ROOT / "scripts" / "compression_debt_audit.py",
        REPO_ROOT / "tests" / "test_constellation_core.py",
        REPO_ROOT / "tests" / "test_wave71_v24_fenchel_and_compression_debt.py",
    )
    for p in paths:
        assert b"\r" not in p.read_bytes(), f"CRLF detected in {p}"
