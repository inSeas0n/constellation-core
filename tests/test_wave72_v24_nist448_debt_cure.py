"""Wave 72-C verification suite: CryptoPrim NIST-448 58-repo debt cure, neg_57..59, amalgamation & audit."""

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


def _nist448_fixture() -> dict[str, Any]:
    return {
        "schema": "constellation_core.canon_catalog.v1",
        "version": "2.4.0-nist448-fixture",
        "total_declarations": 20_000,
        "shared_equivalence_classes": 30,
        "positive_mdl_classes": 25,
        "total_positive_mdl_chars": 1_000_000.0,
        "total_catalog_chars": 2_500_000.0,
        "canon_mappings_exported": 15,
        "clean_taint_leaks": 0,
        "pillar_count": 2,
        "pillar_summary": {
            "ConstellationCore.CryptoPrim": {"mapped_classes": 10, "positive_mdl_chars": 500_000.0},
            "ConstellationCore.RatQ": {"mapped_classes": 5, "positive_mdl_chars": 200_000.0},
        },
        "top_equivalence_classes": [
            {
                "canon_sig_hash": compression_debt_audit.NIST448_CANON_SIG_HASH,
                "representative_name": "nist448States0",
                "canon_sig": ": List Digest256",
                "repo_count": 58,
                "instance_count": 238,
                "avg_char_len": 6449.5,
                "babble_mdl_delta_chars": 200_000.0,
                "mdl_weighted_score": 800_000.0,
                "target_pillar": "catalog_only",
            }
        ],
    }


def test_w72c_lake_build_clean() -> None:
    """`lake build` builds all 18 ConstellationCore modules, Challenge, VerifyAxioms & ReplayBench cleanly."""
    proc = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}"


def test_w72c_cryptoprim_nist448_exports_and_zero_axioms() -> None:
    """CryptoPrim exports all NIST-448 motifs and pins all 7 new theorems strictly at [] (zero axioms)."""
    cp_src = (LEAN_DIR / "ConstellationCore" / "CryptoPrim.lean").read_text(encoding="utf-8")
    single_src = (REPO_ROOT / "dist" / "ConstellationCoreSingle.lean").read_text(encoding="utf-8")

    for decl in (
        "def nist448Msg",
        "def nist448Block0",
        "def nist448Block1",
        "def nist448States0",
        "def nist448States1",
        "def nist448Mid0",
        "def nistEmptyBlock0",
        "def nistAbcBlock0",
        "def nistEmptyStates0",
        "def nistAbcStates0",
        "theorem nist448_block0_compress_exact",
        "theorem nist448_two_block_chain_exact",
        "theorem nist448States0_head_eq_init",
        "theorem nist448States0_len_exact",
        "theorem nist256_empty_block_compress_exact",
        "theorem nist256_abc_block_compress_exact",
        "theorem nist448_golden_state_witness",
    ):
        assert decl in cp_src, f"Missing export in CryptoPrim.lean: {decl}"
        assert decl in single_src, f"Missing export in ConstellationCoreSingle.lean: {decl}"
        assert f"private {decl}" not in cp_src, f"Export must be public, not private: {decl}"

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
    cp_lines = [ln for ln in norm.splitlines() if "ConstellationCore.CryptoPrim." in ln]
    assert len(cp_lines) == 21

    for ln in cp_lines:
        assert "Classical.choice" not in ln, f"Forbidden Classical.choice leak: {ln}"
        assert "Quot.sound" not in ln, f"Forbidden Quot.sound leak: {ln}"
        assert "sorryAx" not in ln, f"Forbidden sorryAx leak: {ln}"
        assert "ofReduceBool" not in ln, f"Forbidden ofReduceBool leak: {ln}"
        assert "trustCompiler" not in ln, f"Forbidden trustCompiler leak: {ln}"

    zero_new_thms = (
        "ConstellationCore.CryptoPrim.nist448_block0_compress_exact",
        "ConstellationCore.CryptoPrim.nist448_two_block_chain_exact",
        "ConstellationCore.CryptoPrim.nist448States0_head_eq_init",
        "ConstellationCore.CryptoPrim.nist448States0_len_exact",
        "ConstellationCore.CryptoPrim.nist256_empty_block_compress_exact",
        "ConstellationCore.CryptoPrim.nist256_abc_block_compress_exact",
        "ConstellationCore.CryptoPrim.nist448_golden_state_witness",
    )
    for sym in zero_new_thms:
        assert any(f"'{sym}' does not depend on any axioms" in ln for ln in cp_lines), (
            f"Expected zero-axiom pin for {sym}"
        )

    cp_zero = [ln for ln in cp_lines if "does not depend on any axioms" in ln]
    assert len(cp_zero) == 13


def test_w72c_neg_57_to_59_genuine_kernel_refutations() -> None:
    """Negative controls neg_57..59 MUST fail `lake env lean` with rc=1 and genuine `decide` refutations."""
    expected_negs = (
        "neg_57_cryptoprim_nist448_corrupt_state.lean",
        "neg_58_cryptoprim_nist448_wrong_len.lean",
        "neg_59_cryptoprim_abc_digest_mismatch.lean",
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
        assert re.search(r"Tactic [`']decide[`'] proved that the proposition", combined), (
            f"{name} lacked kernel decide refutation marker:\n{combined}"
        )
        assert "is false" in combined, f"{name} lacked 'is false' refutation marker:\n{combined}"


def test_w72c_amalgamation_byte_exact_and_drift_detection(tmp_path: Path) -> None:
    """`build_amalgamation --check --verify-compile` passes byte-exact and fails closed on 1-byte drift."""
    assert build_amalgamation.main(["--root", str(REPO_ROOT), "--check", "--verify-compile"]) == 0

    tmp_core = tmp_path / "lean" / "ConstellationCore"
    tmp_dist = tmp_path / "dist"
    shutil.copytree(LEAN_DIR / "ConstellationCore", tmp_core)
    tmp_dist.mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "dist" / "ConstellationCoreSingle.lean", tmp_dist / "ConstellationCoreSingle.lean")
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 0

    cp_path = tmp_core / "CryptoPrim.lean"
    cp_path.write_bytes(cp_path.read_bytes() + b"\n")
    assert build_amalgamation.main(["--root", str(tmp_path), "--check"]) == 1


def test_w72c_live_nist448_and_combined_debt_reduction() -> None:
    """Live `--include-nist448-projection` reduces unfactored MDL by 32.43% (coverage 86.82% -> 91.09%) read-only."""
    catalog_path = ARTIFACTS_DIR / "constellation_canon_catalog.json"
    before_sha = hashlib.sha256(catalog_path.read_bytes()).hexdigest()

    data = compression_debt_audit.load_catalog(catalog_path)
    base_report = compression_debt_audit.compute_compression_debt(data)
    assert base_report["top_unfactored_candidates"][0]["representative_name"] == "nist448States0"
    assert base_report["top_unfactored_candidates"][0]["nist448_candidate"] is True

    proj = compression_debt_audit.verify_nist448_debt_reduction(data)
    assert proj["pillar"] == compression_debt_audit.CRYPTOPRIM_PILLAR
    assert proj["canon_sig_hashes"] == [compression_debt_audit.NIST448_CANON_SIG_HASH]
    assert proj["representative_names"] == ["nist448States0"]
    assert proj["repo_count"] == 58
    assert proj["instance_count"] == 238
    assert proj["motifs_factored"] == 1
    assert proj["before_unfactored_mdl_chars"] == pytest.approx(1_129_428.65, abs=0.02)
    assert proj["after_unfactored_mdl_chars"] == pytest.approx(763_198.91, abs=0.02)
    assert proj["delta_unfactored_mdl_chars"] == pytest.approx(366_229.74, abs=0.02)
    assert proj["unfactored_mdl_reduction_pct"] >= 32.0
    assert proj["unfactored_mdl_reduction_pct"] == pytest.approx(32.43, abs=0.02)
    assert proj["before_factored_coverage_pct"] == pytest.approx(86.82, abs=0.02)
    assert proj["after_factored_coverage_pct"] >= 91.0
    assert proj["after_factored_coverage_pct"] == pytest.approx(91.09, abs=0.02)
    assert proj["strictly_reduced"] is True

    combined = compression_debt_audit.verify_combined_cryptoprim_fenchel_debt_reduction(data)
    assert combined["pillars"] == [
        compression_debt_audit.CRYPTOPRIM_PILLAR,
        compression_debt_audit.FENCHEL_PILLAR,
    ]
    assert combined["nist448_motifs_factored"] == 1
    assert combined["fenchel_motifs_factored"] == 4
    assert combined["total_motifs_factored"] == 5
    assert combined["after_nist448_unfactored_mdl_chars"] == pytest.approx(763_198.91, abs=0.02)
    assert combined["after_combined_unfactored_mdl_chars"] == pytest.approx(699_708.91, abs=0.02)
    assert combined["delta_unfactored_mdl_chars"] == pytest.approx(429_719.74, abs=0.02)
    assert combined["unfactored_mdl_reduction_pct"] >= 38.0
    assert combined["after_combined_factored_coverage_pct"] == pytest.approx(91.83, abs=0.02)
    assert combined["monotone_strictly_reduced"] is True

    # CLI check: --include-nist448-projection alone
    proc1 = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "compression_debt_audit.py"),
            "--catalog",
            str(catalog_path),
            "--json",
            "--include-nist448-projection",
        ],
        cwd=REPO_ROOT,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc1.returncode == 0, proc1.stderr
    cli1 = json.loads(proc1.stdout)
    assert cli1["nist448_projection"]["strictly_reduced"] is True
    assert cli1["nist448_projection"]["unfactored_mdl_reduction_pct"] >= 32.0
    assert cli1["nist448_projection"]["after_factored_coverage_pct"] >= 91.0
    assert "combined_cryptoprim_fenchel_projection" not in cli1

    # CLI check: combined --include-nist448-projection --include-fenchel-projection
    proc2 = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "compression_debt_audit.py"),
            "--catalog",
            str(catalog_path),
            "--json",
            "--include-nist448-projection",
            "--include-fenchel-projection",
        ],
        cwd=REPO_ROOT,
        env=_lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc2.returncode == 0, proc2.stderr
    cli2 = json.loads(proc2.stdout)
    assert cli2["nist448_projection"]["strictly_reduced"] is True
    assert cli2["fenchel_dual_projection"]["strictly_reduced"] is True
    assert cli2["combined_cryptoprim_fenchel_projection"]["monotone_strictly_reduced"] is True

    after_sha = hashlib.sha256(catalog_path.read_bytes()).hexdigest()
    assert before_sha == after_sha


def test_w72c_nist448_hard_negative_tampered_and_malformed_catalogs(tmp_path: Path) -> None:
    """Hard-negative tests: tampered, malformed, NaN, overflow, and already-factored catalogs behave fail-closed."""
    # 1. Inflated babble_mdl_delta_chars > unfactored pool fails closed
    inflated = _nist448_fixture()
    inflated["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = 350_000.0  # > 300k unfactored
    inflated_path = tmp_path / "inflated_nist448.json"
    inflated_path.write_text(json.dumps(inflated) + "\n", encoding="utf-8", newline="\n")
    with pytest.raises(
        compression_debt_audit.CatalogValidationError,
        match="CATALOG_INCONSISTENT_UNFACTORED_TOP_MDL",
    ):
        compression_debt_audit.load_catalog(inflated_path)
    assert (
        compression_debt_audit.main(["--catalog", str(inflated_path), "--include-nist448-projection", "--json"])
        == 1
    )

    # 2. Malformed JSON constant NaN in nist448States0 delta rejected fail-closed
    nan_raw = json.dumps(_nist448_fixture()).replace("200000.0", "NaN", 1)
    nan_path = tmp_path / "nan_nist448.json"
    nan_path.write_text(nan_raw + "\n", encoding="utf-8", newline="\n")
    with pytest.raises(
        compression_debt_audit.CatalogValidationError,
        match="CATALOG_INVALID_JSON_CONSTANT",
    ):
        compression_debt_audit.load_catalog(nan_path)
    assert compression_debt_audit.main(["--catalog", str(nan_path), "--include-nist448-projection"]) == 1

    # 3. Negative babble_mdl_delta_chars rejected fail-closed
    neg_cat = _nist448_fixture()
    neg_cat["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = -1.0
    with pytest.raises(
        compression_debt_audit.CatalogValidationError,
        match="CATALOG_NONFINITE_OR_NEGATIVE",
    ):
        compression_debt_audit.verify_nist448_debt_reduction(neg_cat)

    # 4. Huge integer overflow 10**400 rejected fail-closed
    overflow_cat = _nist448_fixture()
    overflow_cat["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = 10**400
    with pytest.raises(
        compression_debt_audit.CatalogValidationError,
        match="CATALOG_NUMBER_OVERFLOW",
    ):
        compression_debt_audit.verify_nist448_debt_reduction(overflow_cat)

    # 5. Already-factored nist448States0 is idempotent (0 reduction, strictly_reduced is False)
    already = _nist448_fixture()
    already["top_equivalence_classes"][0]["target_pillar"] = compression_debt_audit.CRYPTOPRIM_PILLAR
    rep_already = compression_debt_audit.verify_nist448_debt_reduction(already)
    assert rep_already["motifs_factored"] == 0
    assert rep_already["delta_unfactored_mdl_chars"] == 0.0
    assert rep_already["strictly_reduced"] is False

    # 6. Zero-MDL nist448States0 cannot claim strict reduction
    zero_delta = _nist448_fixture()
    zero_delta["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = 0.0
    rep_zero = compression_debt_audit.verify_nist448_debt_reduction(zero_delta)
    assert rep_zero["delta_unfactored_mdl_chars"] == 0.0
    assert rep_zero["strictly_reduced"] is False

    # 7. Combined projection rejects FACTOR_OVERFLOW when remaining pool after nist448 < Fenchel motifs
    tight = _nist448_fixture()
    tight["top_equivalence_classes"][0]["babble_mdl_delta_chars"] = 290_000.0  # leaves only 10k < 63,490
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="FACTOR_OVERFLOW"):
        compression_debt_audit.verify_combined_cryptoprim_fenchel_debt_reduction(tight)


def test_w72c_regression_overflow_duplicate_hash_and_stray_nan(tmp_path: Path) -> None:
    """Regression locks: product/int float overflow, duplicate canon_sig_hash & stray in-memory NaN fail closed."""
    # (a) instance_count=10**200, avg_char_len=1e200 overflows float product -> CatalogValidationError & CLI rc=1
    prod_ovf = _nist448_fixture()
    del prod_ovf["total_catalog_chars"]
    prod_ovf["top_equivalence_classes"][0]["instance_count"] = 10**200
    prod_ovf["top_equivalence_classes"][0]["avg_char_len"] = 1e200
    prod_path = tmp_path / "prod_overflow.json"
    prod_path.write_text(json.dumps(prod_ovf) + "\n", encoding="utf-8", newline="\n")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NUMBER_OVERFLOW"):
        compression_debt_audit.load_catalog(prod_path)
    assert compression_debt_audit.main(["--catalog", str(prod_path), "--include-nist448-projection", "--json"]) == 1

    # Running observed_top_chars sum overflow across two finite products also fails closed
    sum_ovf = _nist448_fixture()
    sum_ovf["top_equivalence_classes"][0]["instance_count"] = 10**154
    sum_ovf["top_equivalence_classes"][0]["avg_char_len"] = 1e154
    sum_ovf["top_equivalence_classes"].append(
        {
            "canon_sig_hash": "hash_second_huge",
            "representative_name": "other_motif",
            "canon_sig": ": Prop",
            "repo_count": 2,
            "instance_count": 10**154,
            "avg_char_len": 1e154,
            "babble_mdl_delta_chars": 1000.0,
            "target_pillar": "catalog_only",
        }
    )
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NUMBER_OVERFLOW"):
        compression_debt_audit.validate_catalog(sum_ovf)

    # (b) instance_count=10**400 and total_declarations=10**400 -> CatalogValidationError & CLI rc=1
    inst_ovf = _nist448_fixture()
    inst_ovf["top_equivalence_classes"][0]["instance_count"] = 10**400
    inst_path = tmp_path / "inst_overflow.json"
    inst_path.write_text(json.dumps(inst_ovf) + "\n", encoding="utf-8", newline="\n")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NUMBER_OVERFLOW"):
        compression_debt_audit.load_catalog(inst_path)
    assert compression_debt_audit.main(["--catalog", str(inst_path), "--include-nist448-projection", "--json"]) == 1

    decls_ovf = _nist448_fixture()
    decls_ovf["total_declarations"] = 10**400
    decls_path = tmp_path / "decls_overflow.json"
    decls_path.write_text(json.dumps(decls_ovf) + "\n", encoding="utf-8", newline="\n")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_NUMBER_OVERFLOW"):
        compression_debt_audit.load_catalog(decls_path)
    assert compression_debt_audit.main(["--catalog", str(decls_path), "--include-nist448-projection", "--json"]) == 1

    # (c) Duplicate canon_sig_hash across top_equivalence_classes rejected fail-closed
    dup_cat = _nist448_fixture()
    dup_item = dict(dup_cat["top_equivalence_classes"][0])
    dup_item["babble_mdl_delta_chars"] = 10_000.0
    dup_cat["top_equivalence_classes"].append(dup_item)
    dup_path = tmp_path / "dup_sig_hash.json"
    dup_path.write_text(json.dumps(dup_cat) + "\n", encoding="utf-8", newline="\n")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_DUPLICATE_SIG_HASH"):
        compression_debt_audit.load_catalog(dup_path)
    assert compression_debt_audit.main(["--catalog", str(dup_path), "--include-nist448-projection", "--json"]) == 1

    # (d) Stray in-memory NaN extra field raises CatalogValidationError (not raw ValueError)
    stray_nan = _nist448_fixture()
    stray_nan["extra_unvalidated_metric"] = float("nan")
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INVALID_JSON_CONSTANT"):
        compression_debt_audit.factor_classes_into_pillar(
            stray_nan,
            pillar_name=compression_debt_audit.CRYPTOPRIM_PILLAR,
            class_hashes={compression_debt_audit.NIST448_CANON_SIG_HASH},
        )
    with pytest.raises(compression_debt_audit.CatalogValidationError, match="CATALOG_INVALID_JSON_CONSTANT"):
        compression_debt_audit.verify_nist448_debt_reduction(stray_nan)


def test_w72c_lf_line_endings_hygiene() -> None:
    """All Wave 72-C touched and created files MUST be strictly 100% LF (zero CR bytes)."""
    paths = (
        LEAN_DIR / "ConstellationCore" / "CryptoPrim.lean",
        LEAN_DIR / "Challenge.lean",
        LEAN_DIR / "VerifyAxioms.lean",
        LEAN_DIR / "neg" / "neg_57_cryptoprim_nist448_corrupt_state.lean",
        LEAN_DIR / "neg" / "neg_58_cryptoprim_nist448_wrong_len.lean",
        LEAN_DIR / "neg" / "neg_59_cryptoprim_abc_digest_mismatch.lean",
        REPO_ROOT / "dist" / "ConstellationCoreSingle.lean",
        REPO_ROOT / "formalization.yaml",
        REPO_ROOT / "scripts" / "compression_debt_audit.py",
        REPO_ROOT / "tests" / "test_constellation_core.py",
        REPO_ROOT / "tests" / "test_wave72_v24_nist448_debt_cure.py",
    )
    for p in paths:
        assert b"\r" not in p.read_bytes(), f"CRLF detected in {p}"
