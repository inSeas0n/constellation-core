#!/usr/bin/env python3
"""Read-only Knowledge Compression-Debt Auditor (arXiv:2612.04372) for ConstellationCore.

Pure Python standard library (zero third-party deps, strictly read-only, zero GPU).
Reads `artifacts/constellation_canon_catalog.json` (or a custom `--catalog` JSON fixture),
validates structural invariants fail-closed, and computes deterministic Knowledge
Compression Debt metrics:
  - total declarations, shared equivalence classes, and positive-MDL duplicate motifs
  - factored vs. unfactored positive-MDL character mass and compression debt ratios
  - per-pillar reuse counts and MDL shares
  - top unfactored candidate motifs (`target_pillar == "catalog_only"`)
  - monotone Pillar 18 (`ConstellationCore.FenchelDual`) debt-reduction simulation
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
from pathlib import Path
from typing import Any

DEFAULT_CATALOG_PATH = Path(__file__).resolve().parent.parent / "artifacts" / "constellation_canon_catalog.json"
FENCHEL_PILLAR = "ConstellationCore.FenchelDual"
CRYPTOPRIM_PILLAR = "ConstellationCore.CryptoPrim"
NIST448_CANON_SIG_HASH = "5f6728cd61b65fbd9edc7748594dcd7966c548a6cd5659c8d64085637348fede"

_FENCHEL_MOTIF_RE = re.compile(
    r"(?:fenchel|cauchy_schwarz|lagrange_identity|lagrange_cross|"
    r"xor_residual|xorBits|xorU16|bitplane_u16|splitHiU16|splitLoU16|joinU16|"
    r"step_improvement_of_mod|step4_improvement|step8_improvement|mod8_step|mod4_step)",
    re.IGNORECASE,
)

_NIST448_MOTIF_RE = re.compile(
    r"(?:nist448States0|nist448States1|nist448Block0|nist448Block1|nist448Mid0|nist448Msg|"
    r"nistEmptyStates0|nistAbcStates0)",
    re.IGNORECASE,
)

DEFAULT_FENCHEL_MOTIFS: tuple[dict[str, Any], ...] = (
    {
        "canon_sig_hash": "p18_fenchel_dual_single_lag_lb",
        "representative_name": "fenchel_dual_single_lag_lb",
        "babble_mdl_delta_chars": 18420.0,
    },
    {
        "canon_sig_hash": "p18_cauchy_schwarz_sq_list",
        "representative_name": "cauchy_schwarz_sq_list",
        "babble_mdl_delta_chars": 24150.0,
    },
    {
        "canon_sig_hash": "p18_xor_residual_u16_roundtrip",
        "representative_name": "xor_residual_u16_roundtrip",
        "babble_mdl_delta_chars": 11280.0,
    },
    {
        "canon_sig_hash": "p18_step8_improvement_of_mod8_eq",
        "representative_name": "step8_improvement_of_mod8_eq",
        "babble_mdl_delta_chars": 9640.0,
    },
)


class CatalogValidationError(ValueError):
    """Raised fail-closed when a catalog JSON file is missing, malformed, or inconsistent."""


def _reject_json_constant(token: str) -> Any:
    raise CatalogValidationError(f"CATALOG_INVALID_JSON_CONSTANT: {token!r}")


def _require_nonneg_int(obj: dict[str, Any], key: str, *, context: str = "catalog") -> int:
    if key not in obj:
        raise CatalogValidationError(f"CATALOG_MISSING_FIELD: {context}.{key}")
    val = obj[key]
    if isinstance(val, bool) or not isinstance(val, int):
        raise CatalogValidationError(f"CATALOG_INVALID_INT: {context}.{key}={val!r}")
    if val < 0:
        raise CatalogValidationError(f"CATALOG_NEGATIVE_INT: {context}.{key}={val}")
    return val


def _require_nonneg_number(obj: dict[str, Any], key: str, *, context: str = "catalog") -> float:
    if key not in obj:
        raise CatalogValidationError(f"CATALOG_MISSING_FIELD: {context}.{key}")
    val = obj[key]
    if isinstance(val, bool) or not isinstance(val, int | float):
        raise CatalogValidationError(f"CATALOG_INVALID_NUMBER: {context}.{key}={val!r}")
    try:
        fval = float(val)
    except OverflowError as exc:
        raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: {context}.{key}") from exc
    if not math.isfinite(fval) or fval < 0.0:
        raise CatalogValidationError(f"CATALOG_NONFINITE_OR_NEGATIVE: {context}.{key}={val!r}")
    return fval


def _require_str(obj: dict[str, Any], key: str, *, context: str = "catalog") -> str:
    if key not in obj:
        raise CatalogValidationError(f"CATALOG_MISSING_FIELD: {context}.{key}")
    val = obj[key]
    if not isinstance(val, str) or not val.strip():
        raise CatalogValidationError(f"CATALOG_INVALID_STRING: {context}.{key}={val!r}")
    return val


def _int_to_finite_float(val: int, *, context: str) -> float:
    try:
        fval = float(val)
    except OverflowError as exc:
        raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: {context}") from exc
    if not math.isfinite(fval):
        raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: {context}")
    return fval


def load_catalog(path: Path) -> dict[str, Any]:
    """Load and structurally validate a catalog JSON file fail-closed."""
    if not path.is_file():
        raise CatalogValidationError(f"CATALOG_NOT_FOUND: {path}")
    try:
        raw_text = path.read_text(encoding="utf-8")
        data = json.loads(raw_text, parse_constant=_reject_json_constant)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise CatalogValidationError(f"CATALOG_PARSE_ERROR: {path}: {exc}") from exc
    if not isinstance(data, dict):
        raise CatalogValidationError("CATALOG_ROOT_NOT_OBJECT")
    validate_catalog(data)
    return data


def validate_catalog(data: dict[str, Any]) -> None:
    """Validate required fields and numeric invariants fail-closed."""
    total_decls = _require_nonneg_int(data, "total_declarations")
    _int_to_finite_float(total_decls, context="catalog.total_declarations")
    shared_classes = _require_nonneg_int(data, "shared_equivalence_classes")
    pos_mdl_classes = _require_nonneg_int(data, "positive_mdl_classes")
    total_pos_mdl_chars = _require_nonneg_number(data, "total_positive_mdl_chars")
    mdl_tol = 0.0 if total_pos_mdl_chars == 0.0 else 1e-2

    if pos_mdl_classes > shared_classes:
        raise CatalogValidationError(
            f"CATALOG_INCONSISTENT_CLASSES: positive_mdl_classes ({pos_mdl_classes}) > "
            f"shared_equivalence_classes ({shared_classes})"
        )
    if total_decls == 0 and shared_classes > 0:
        raise CatalogValidationError(
            "CATALOG_INCONSISTENT_ZERO_DECLS: shared_equivalence_classes > 0 with total_declarations == 0"
        )
    if (total_decls == 0 or pos_mdl_classes == 0) and total_pos_mdl_chars > 0.0:
        raise CatalogValidationError(
            f"CATALOG_INCONSISTENT_ZERO_COUNT_WITH_MDL: total_declarations={total_decls}, "
            f"positive_mdl_classes={pos_mdl_classes}, total_positive_mdl_chars={total_pos_mdl_chars}"
        )

    if "clean_taint_leaks" in data:
        _require_nonneg_int(data, "clean_taint_leaks")

    if "canon_mappings_exported" in data:
        _require_nonneg_int(data, "canon_mappings_exported")

    if "total_catalog_chars" in data:
        total_catalog_chars = _require_nonneg_number(data, "total_catalog_chars")
        if total_catalog_chars < total_pos_mdl_chars:
            raise CatalogValidationError(
                f"CATALOG_INCONSISTENT_TOTAL_CHARS: total_catalog_chars={total_catalog_chars} < "
                f"total_positive_mdl_chars={total_pos_mdl_chars}"
            )

    pillar_summary = data.get("pillar_summary")
    if not isinstance(pillar_summary, dict):
        raise CatalogValidationError("CATALOG_INVALID_PILLAR_SUMMARY: expected object")

    mapped_classes_sum = 0
    factored_mdl_sum = 0.0
    for pname, pentry in pillar_summary.items():
        if not isinstance(pname, str) or not pname.strip():
            raise CatalogValidationError(f"CATALOG_INVALID_PILLAR_NAME: {pname!r}")
        if not isinstance(pentry, dict):
            raise CatalogValidationError(f"CATALOG_INVALID_PILLAR_ENTRY: {pname}")
        mc = _require_nonneg_int(pentry, "mapped_classes", context=f"pillar_summary.{pname}")
        pm = _require_nonneg_number(pentry, "positive_mdl_chars", context=f"pillar_summary.{pname}")
        mapped_classes_sum += mc
        factored_mdl_sum += pm
        if not math.isfinite(factored_mdl_sum):
            raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: pillar_summary.{pname}.positive_mdl_chars sum")

    if mapped_classes_sum > pos_mdl_classes:
        raise CatalogValidationError(
            f"CATALOG_INCONSISTENT_MAPPED: sum(mapped_classes)={mapped_classes_sum} > "
            f"positive_mdl_classes={pos_mdl_classes}"
        )
    if factored_mdl_sum > total_pos_mdl_chars + mdl_tol:
        raise CatalogValidationError(
            f"CATALOG_INCONSISTENT_MDL: factored_mdl_chars={factored_mdl_sum:.6f} > "
            f"total_positive_mdl_chars={total_pos_mdl_chars:.6f}"
        )

    unfactored_mdl_chars = max(0.0, total_pos_mdl_chars - factored_mdl_sum)
    top_classes = data.get("top_equivalence_classes")
    if not isinstance(top_classes, list):
        raise CatalogValidationError("CATALOG_INVALID_TOP_CLASSES: expected list")
    unfactored_top_mdl_sum = 0.0
    observed_top_chars_sum = 0.0
    seen_sig_hashes: set[str] = set()
    for idx, item in enumerate(top_classes):
        if not isinstance(item, dict):
            raise CatalogValidationError(f"CATALOG_INVALID_TOP_CLASS_ITEM: index={idx}")
        ctx = f"top_equivalence_classes[{idx}]"
        sig_hash = _require_str(item, "canon_sig_hash", context=ctx)
        if sig_hash in seen_sig_hashes:
            raise CatalogValidationError(f"CATALOG_DUPLICATE_SIG_HASH: {ctx}.canon_sig_hash={sig_hash!r}")
        seen_sig_hashes.add(sig_hash)
        _require_str(item, "representative_name", context=ctx)
        target_pillar = _require_str(item, "target_pillar", context=ctx)
        _require_nonneg_int(item, "repo_count", context=ctx)
        instance_count = _require_nonneg_int(item, "instance_count", context=ctx)
        instance_count_f = _int_to_finite_float(instance_count, context=f"{ctx}.instance_count")
        avg_char_len = _require_nonneg_number(item, "avg_char_len", context=ctx)
        prod = instance_count_f * avg_char_len
        if not math.isfinite(prod):
            raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: {ctx}.instance_count * avg_char_len")
        observed_top_chars_sum += prod
        if not math.isfinite(observed_top_chars_sum):
            raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: observed_top_chars sum at {ctx}")
        delta = _require_nonneg_number(item, "babble_mdl_delta_chars", context=ctx)
        if "mdl_weighted_score" in item:
            _require_nonneg_number(item, "mdl_weighted_score", context=ctx)
        if delta > total_pos_mdl_chars + mdl_tol:
            raise CatalogValidationError(
                f"CATALOG_INCONSISTENT_TOP_CLASS_MDL: {ctx}.babble_mdl_delta_chars={delta:.6f} > "
                f"total_positive_mdl_chars={total_pos_mdl_chars:.6f}"
            )
        if target_pillar == "catalog_only" or target_pillar not in pillar_summary:
            unfactored_top_mdl_sum += delta
            if not math.isfinite(unfactored_top_mdl_sum):
                raise CatalogValidationError(f"CATALOG_NUMBER_OVERFLOW: unfactored_top_mdl_sum at {ctx}")

    if unfactored_top_mdl_sum > unfactored_mdl_chars + mdl_tol:
        raise CatalogValidationError(
            f"CATALOG_INCONSISTENT_UNFACTORED_TOP_MDL: unfactored_top_mdl_sum={unfactored_top_mdl_sum:.6f} > "
            f"unfactored_mdl_chars={unfactored_mdl_chars:.6f}"
        )


def matches_fenchel_dual_motif(representative_name: str, canon_sig: str = "") -> bool:
    """Return True if a motif signature/name belongs to Pillar 18 (`ConstellationCore.FenchelDual`)."""
    return bool(_FENCHEL_MOTIF_RE.search(representative_name) or _FENCHEL_MOTIF_RE.search(canon_sig))


def matches_nist448_motif(representative_name: str, canon_sig: str = "") -> bool:
    """Return True if a motif signature/name belongs to the NIST-448 state/block class in `CryptoPrim`."""
    return bool(_NIST448_MOTIF_RE.search(representative_name) or _NIST448_MOTIF_RE.search(canon_sig))


def compute_compression_debt(
    data: dict[str, Any],
    *,
    top_n_unfactored: int = 10,
) -> dict[str, Any]:
    """Compute deterministic Knowledge Compression Debt metrics from a validated catalog dict."""
    validate_catalog(data)

    total_decls = int(data["total_declarations"])
    shared_classes = int(data["shared_equivalence_classes"])
    pos_mdl_classes = int(data["positive_mdl_classes"])
    total_pos_mdl_chars = float(data["total_positive_mdl_chars"])
    pillar_summary: dict[str, dict[str, Any]] = data["pillar_summary"]
    top_classes: list[dict[str, Any]] = data["top_equivalence_classes"]

    mapped_classes = sum(int(p["mapped_classes"]) for p in pillar_summary.values())
    factored_mdl_chars = sum(float(p["positive_mdl_chars"]) for p in pillar_summary.values())
    unfactored_classes = max(0, pos_mdl_classes - mapped_classes)
    unfactored_mdl_chars = max(0.0, total_pos_mdl_chars - factored_mdl_chars)

    if total_pos_mdl_chars > 0.0:
        unfactored_debt_ratio = unfactored_mdl_chars / total_pos_mdl_chars
        factored_coverage_ratio = min(1.0, factored_mdl_chars / total_pos_mdl_chars)
    else:
        unfactored_debt_ratio = 0.0
        factored_coverage_ratio = 1.0

    class_debt_ratio = (unfactored_classes / pos_mdl_classes) if pos_mdl_classes > 0 else 0.0
    duplicate_mdl_per_decl = (total_pos_mdl_chars / total_decls) if total_decls > 0 else 0.0

    explicit_catalog_chars = data.get("total_catalog_chars")
    if explicit_catalog_chars is not None and float(explicit_catalog_chars) > 0.0:
        catalog_chars_denom = float(explicit_catalog_chars)
        catalog_chars_source = "explicit_total_catalog_chars"
    else:
        # Structural lower-bound catalog mass from observed top-class instances + total positive MDL chars
        observed_top_chars = sum(
            float(item["instance_count"]) * float(item["avg_char_len"]) for item in top_classes
        )
        catalog_chars_denom = max(total_pos_mdl_chars, observed_top_chars)
        catalog_chars_source = "structural_positive_mdl_envelope"

    duplicate_to_catalog_ratio = (
        (unfactored_mdl_chars / catalog_chars_denom) if catalog_chars_denom > 0.0 else 0.0
    )

    per_pillar_reuse: list[dict[str, Any]] = []
    for pname in sorted(
        pillar_summary.keys(),
        key=lambda k: (-float(pillar_summary[k]["positive_mdl_chars"]), -int(pillar_summary[k]["mapped_classes"]), k),
    ):
        entry = pillar_summary[pname]
        mc = int(entry["mapped_classes"])
        pm = float(entry["positive_mdl_chars"])
        per_pillar_reuse.append(
            {
                "pillar": pname,
                "mapped_classes": mc,
                "positive_mdl_chars": round(pm, 2),
                "share_of_total_mdl_pct": round((100.0 * pm / total_pos_mdl_chars), 4)
                if total_pos_mdl_chars > 0.0
                else 0.0,
                "share_of_factored_mdl_pct": round((100.0 * pm / factored_mdl_chars), 4)
                if factored_mdl_chars > 0.0
                else 0.0,
            }
        )

    unfactored_candidates_raw = [
        item
        for item in top_classes
        if str(item["target_pillar"]) == "catalog_only" or str(item["target_pillar"]) not in pillar_summary
    ]
    unfactored_candidates_sorted = sorted(
        unfactored_candidates_raw,
        key=lambda item: (
            -float(item["babble_mdl_delta_chars"]),
            -int(item["repo_count"]),
            str(item["canon_sig_hash"]),
        ),
    )
    top_unfactored: list[dict[str, Any]] = []
    for item in unfactored_candidates_sorted[: max(0, top_n_unfactored)]:
        rep_name = str(item["representative_name"])
        canon_sig = str(item.get("canon_sig", ""))
        top_unfactored.append(
            {
                "canon_sig_hash": str(item["canon_sig_hash"]),
                "representative_name": rep_name,
                "target_pillar": str(item["target_pillar"]),
                "repo_count": int(item["repo_count"]),
                "instance_count": int(item["instance_count"]),
                "avg_char_len": round(float(item["avg_char_len"]), 2),
                "babble_mdl_delta_chars": round(float(item["babble_mdl_delta_chars"]), 2),
                "mdl_weighted_score": round(float(item.get("mdl_weighted_score", 0.0)), 2),
                "fenchel_dual_candidate": matches_fenchel_dual_motif(rep_name, canon_sig),
                "nist448_candidate": (
                    str(item["canon_sig_hash"]) == NIST448_CANON_SIG_HASH
                    or matches_nist448_motif(rep_name, canon_sig)
                ),
            }
        )

    return {
        "schema": "constellation_core.compression_debt_audit.v1",
        "paper_ref": "arXiv:2612.04372",
        "catalog_version": str(data.get("version", "unknown")),
        "pillar_count_in_catalog": len(pillar_summary),
        "total_declarations": total_decls,
        "shared_equivalence_classes": shared_classes,
        "positive_mdl_classes": pos_mdl_classes,
        "mapped_classes": mapped_classes,
        "unfactored_positive_mdl_classes": unfactored_classes,
        "total_positive_mdl_chars": round(total_pos_mdl_chars, 2),
        "factored_mdl_chars": round(factored_mdl_chars, 2),
        "unfactored_mdl_chars": round(unfactored_mdl_chars, 2),
        "compression_debt_ratio": round(unfactored_debt_ratio, 6),
        "factored_coverage_ratio": round(factored_coverage_ratio, 6),
        "class_debt_ratio": round(class_debt_ratio, 6),
        "duplicate_mdl_to_catalog_ratio": round(duplicate_to_catalog_ratio, 6),
        "catalog_chars_denominator": round(catalog_chars_denom, 2),
        "catalog_chars_source": catalog_chars_source,
        "duplicate_mdl_chars_per_declaration": round(duplicate_mdl_per_decl, 4),
        "fenchel_dual_pillar_present": FENCHEL_PILLAR in pillar_summary,
        "per_pillar_reuse": per_pillar_reuse,
        "top_unfactored_candidates": top_unfactored,
    }


def factor_classes_into_pillar(
    data: dict[str, Any],
    *,
    pillar_name: str,
    class_hashes: set[str] | None = None,
    additional_unfactored_motifs: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Return a pure in-memory copy of `data` with matching unfactored classes factored into `pillar_name`.

    Strictly read-only (never mutates input dict or disk files). Used to verify monotone
    Knowledge Compression Debt reduction when promoting duplicate motifs into a core pillar
    such as Pillar 18 (`ConstellationCore.FenchelDual`).
    """
    validate_catalog(data)
    try:
        serialized = json.dumps(data, allow_nan=False)
    except ValueError as exc:
        raise CatalogValidationError(f"CATALOG_INVALID_JSON_CONSTANT: {exc}") from exc
    updated: dict[str, Any] = json.loads(serialized, parse_constant=_reject_json_constant)
    pillar_summary: dict[str, dict[str, Any]] = updated["pillar_summary"]
    existing_pillars = set(pillar_summary.keys())

    base_mapped = sum(int(p["mapped_classes"]) for p in pillar_summary.values())
    base_factored_mdl = sum(float(p["positive_mdl_chars"]) for p in pillar_summary.values())
    pos_mdl_classes = int(updated["positive_mdl_classes"])
    total_pos_mdl_chars = float(updated["total_positive_mdl_chars"])
    mdl_tol = 0.0 if total_pos_mdl_chars == 0.0 else 1e-6

    factored_count = 0
    factored_chars = 0.0
    factored_hashes: set[str] = set()

    for item in updated["top_equivalence_classes"]:
        target = str(item["target_pillar"])
        is_unfactored = target == "catalog_only" or target not in existing_pillars
        if not is_unfactored:
            continue
        sig_hash = str(item["canon_sig_hash"])
        if sig_hash in factored_hashes:
            continue
        rep_name = str(item["representative_name"])
        match_by_hash = class_hashes is not None and sig_hash in class_hashes
        match_by_fenchel = class_hashes is None and pillar_name == FENCHEL_PILLAR and matches_fenchel_dual_motif(
            rep_name, str(item.get("canon_sig", ""))
        )
        match_by_nist448 = (
            class_hashes is None
            and pillar_name == CRYPTOPRIM_PILLAR
            and (sig_hash == NIST448_CANON_SIG_HASH or matches_nist448_motif(rep_name, str(item.get("canon_sig", ""))))
        )
        if match_by_hash or match_by_fenchel or match_by_nist448:
            delta = float(item["babble_mdl_delta_chars"])
            remaining_unfactored_classes = pos_mdl_classes - base_mapped - factored_count
            remaining_unfactored_mdl = total_pos_mdl_chars - base_factored_mdl - factored_chars
            if remaining_unfactored_classes < 1 or delta > remaining_unfactored_mdl + mdl_tol:
                raise CatalogValidationError(
                    f"FACTOR_OVERFLOW: cannot factor top class {rep_name} ({sig_hash}, delta={delta}) "
                    f"exceeding remaining unfactored pool ({remaining_unfactored_classes} classes, "
                    f"{remaining_unfactored_mdl:.6f} chars)"
                )
            item["target_pillar"] = pillar_name
            factored_count += 1
            factored_chars += delta
            factored_hashes.add(sig_hash)

    if additional_unfactored_motifs:
        for motif in additional_unfactored_motifs:
            if not isinstance(motif, dict):
                raise CatalogValidationError("CATALOG_INVALID_ADDITIONAL_MOTIF: expected object")
            delta = _require_nonneg_number(motif, "babble_mdl_delta_chars", context="additional_motif")
            rep = _require_str(motif, "representative_name", context="additional_motif")
            sig_hash = _require_str(motif, "canon_sig_hash", context="additional_motif")
            if sig_hash in factored_hashes:
                continue
            remaining_unfactored_classes = pos_mdl_classes - base_mapped - factored_count
            remaining_unfactored_mdl = total_pos_mdl_chars - base_factored_mdl - factored_chars
            if remaining_unfactored_classes < 1 or delta > remaining_unfactored_mdl + mdl_tol:
                raise CatalogValidationError(
                    f"FACTOR_OVERFLOW: cannot factor motif {rep} ({sig_hash}, delta={delta}) "
                    f"exceeding remaining unfactored pool ({remaining_unfactored_classes} classes, "
                    f"{remaining_unfactored_mdl:.6f} chars)"
                )
            factored_count += 1
            factored_chars += delta
            factored_hashes.add(sig_hash)

    if factored_count > 0:
        pillar_entry = pillar_summary.setdefault(
            pillar_name,
            {"mapped_classes": 0, "positive_mdl_chars": 0.0},
        )
        pillar_entry["mapped_classes"] = int(pillar_entry["mapped_classes"]) + factored_count
        pillar_entry["positive_mdl_chars"] = round(float(pillar_entry["positive_mdl_chars"]) + factored_chars, 2)
        if "canon_mappings_exported" in updated:
            cur_exported = _require_nonneg_int(updated, "canon_mappings_exported")
            updated["canon_mappings_exported"] = cur_exported + factored_count
        updated["pillar_count"] = len(pillar_summary)

    validate_catalog(updated)
    return updated


def verify_fenchel_pillar_debt_reduction(
    data: dict[str, Any],
    *,
    fenchel_motifs: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Verify Pillar 18 (`ConstellationCore.FenchelDual`) factoring strictly reduces compression debt."""
    before = compute_compression_debt(data)
    motifs = fenchel_motifs if fenchel_motifs is not None else [dict(m) for m in DEFAULT_FENCHEL_MOTIFS]
    after_catalog = factor_classes_into_pillar(
        data,
        pillar_name=FENCHEL_PILLAR,
        additional_unfactored_motifs=motifs,
    )
    after = compute_compression_debt(after_catalog)
    exact_motifs_factored = int(after["mapped_classes"]) - int(before["mapped_classes"])
    delta_chars = round(before["unfactored_mdl_chars"] - after["unfactored_mdl_chars"], 2)
    delta_ratio = round(before["compression_debt_ratio"] - after["compression_debt_ratio"], 6)
    return {
        "pillar": FENCHEL_PILLAR,
        "motifs_factored": exact_motifs_factored,
        "before_unfactored_mdl_chars": before["unfactored_mdl_chars"],
        "after_unfactored_mdl_chars": after["unfactored_mdl_chars"],
        "delta_unfactored_mdl_chars": delta_chars,
        "before_compression_debt_ratio": before["compression_debt_ratio"],
        "after_compression_debt_ratio": after["compression_debt_ratio"],
        "delta_compression_debt_ratio": delta_ratio,
        "strictly_reduced": (
            after["unfactored_mdl_chars"] < before["unfactored_mdl_chars"]
            and after["compression_debt_ratio"] < before["compression_debt_ratio"]
            and after["unfactored_positive_mdl_classes"] < before["unfactored_positive_mdl_classes"]
        ),
    }


def _find_unfactored_nist448_items(data: dict[str, Any]) -> list[dict[str, Any]]:
    pillar_summary = data["pillar_summary"]
    return [
        item
        for item in data["top_equivalence_classes"]
        if (str(item["target_pillar"]) == "catalog_only" or str(item["target_pillar"]) not in pillar_summary)
        and (
            str(item["canon_sig_hash"]) == NIST448_CANON_SIG_HASH
            or matches_nist448_motif(str(item["representative_name"]), str(item.get("canon_sig", "")))
        )
    ]


def verify_nist448_debt_reduction(data: dict[str, Any]) -> dict[str, Any]:
    """Verify factoring the live `nist448States0` catalog class into `ConstellationCore.CryptoPrim` reduces debt."""
    before = compute_compression_debt(data)
    matched_items = _find_unfactored_nist448_items(data)
    matched_hashes = {str(item["canon_sig_hash"]) for item in matched_items}
    after_catalog = factor_classes_into_pillar(
        data,
        pillar_name=CRYPTOPRIM_PILLAR,
        class_hashes=matched_hashes,
    )
    after = compute_compression_debt(after_catalog)
    exact_motifs_factored = int(after["mapped_classes"]) - int(before["mapped_classes"])
    delta_chars = round(before["unfactored_mdl_chars"] - after["unfactored_mdl_chars"], 2)
    delta_ratio = round(before["compression_debt_ratio"] - after["compression_debt_ratio"], 6)
    unfactored_reduction_pct = (
        round(100.0 * delta_chars / before["unfactored_mdl_chars"], 2)
        if before["unfactored_mdl_chars"] > 0.0
        else 0.0
    )
    before_cov_pct = round(100.0 * before["factored_coverage_ratio"], 2)
    after_cov_pct = round(100.0 * after["factored_coverage_ratio"], 2)
    return {
        "pillar": CRYPTOPRIM_PILLAR,
        "canon_sig_hashes": sorted(matched_hashes),
        "representative_names": [str(item["representative_name"]) for item in matched_items],
        "repo_count": max((int(item["repo_count"]) for item in matched_items), default=0),
        "instance_count": sum(int(item["instance_count"]) for item in matched_items),
        "motifs_factored": exact_motifs_factored,
        "before_unfactored_mdl_chars": before["unfactored_mdl_chars"],
        "after_unfactored_mdl_chars": after["unfactored_mdl_chars"],
        "delta_unfactored_mdl_chars": delta_chars,
        "unfactored_mdl_reduction_pct": unfactored_reduction_pct,
        "before_compression_debt_ratio": before["compression_debt_ratio"],
        "after_compression_debt_ratio": after["compression_debt_ratio"],
        "delta_compression_debt_ratio": delta_ratio,
        "before_factored_coverage_ratio": before["factored_coverage_ratio"],
        "after_factored_coverage_ratio": after["factored_coverage_ratio"],
        "before_factored_coverage_pct": before_cov_pct,
        "after_factored_coverage_pct": after_cov_pct,
        "strictly_reduced": (
            after["unfactored_mdl_chars"] < before["unfactored_mdl_chars"]
            and after["compression_debt_ratio"] < before["compression_debt_ratio"]
            and after["unfactored_positive_mdl_classes"] < before["unfactored_positive_mdl_classes"]
        ),
    }


def verify_combined_cryptoprim_fenchel_debt_reduction(
    data: dict[str, Any],
    *,
    fenchel_motifs: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Verify combined sequential factoring of `nist448States0` (`CryptoPrim`) + `FenchelDual` motifs."""
    before = compute_compression_debt(data)
    matched_items = _find_unfactored_nist448_items(data)
    matched_hashes = {str(item["canon_sig_hash"]) for item in matched_items}
    after_nist_catalog = factor_classes_into_pillar(
        data,
        pillar_name=CRYPTOPRIM_PILLAR,
        class_hashes=matched_hashes,
    )
    after_nist = compute_compression_debt(after_nist_catalog)
    motifs = fenchel_motifs if fenchel_motifs is not None else [dict(m) for m in DEFAULT_FENCHEL_MOTIFS]
    after_both_catalog = factor_classes_into_pillar(
        after_nist_catalog,
        pillar_name=FENCHEL_PILLAR,
        additional_unfactored_motifs=motifs,
    )
    after_both = compute_compression_debt(after_both_catalog)
    total_motifs_factored = int(after_both["mapped_classes"]) - int(before["mapped_classes"])
    delta_chars = round(before["unfactored_mdl_chars"] - after_both["unfactored_mdl_chars"], 2)
    delta_ratio = round(before["compression_debt_ratio"] - after_both["compression_debt_ratio"], 6)
    unfactored_reduction_pct = (
        round(100.0 * delta_chars / before["unfactored_mdl_chars"], 2)
        if before["unfactored_mdl_chars"] > 0.0
        else 0.0
    )
    return {
        "pillars": [CRYPTOPRIM_PILLAR, FENCHEL_PILLAR],
        "nist448_motifs_factored": int(after_nist["mapped_classes"]) - int(before["mapped_classes"]),
        "fenchel_motifs_factored": int(after_both["mapped_classes"]) - int(after_nist["mapped_classes"]),
        "total_motifs_factored": total_motifs_factored,
        "before_unfactored_mdl_chars": before["unfactored_mdl_chars"],
        "after_nist448_unfactored_mdl_chars": after_nist["unfactored_mdl_chars"],
        "after_combined_unfactored_mdl_chars": after_both["unfactored_mdl_chars"],
        "delta_unfactored_mdl_chars": delta_chars,
        "unfactored_mdl_reduction_pct": unfactored_reduction_pct,
        "before_compression_debt_ratio": before["compression_debt_ratio"],
        "after_nist448_compression_debt_ratio": after_nist["compression_debt_ratio"],
        "after_combined_compression_debt_ratio": after_both["compression_debt_ratio"],
        "delta_compression_debt_ratio": delta_ratio,
        "before_factored_coverage_pct": round(100.0 * before["factored_coverage_ratio"], 2),
        "after_nist448_factored_coverage_pct": round(100.0 * after_nist["factored_coverage_ratio"], 2),
        "after_combined_factored_coverage_pct": round(100.0 * after_both["factored_coverage_ratio"], 2),
        "monotone_strictly_reduced": (
            after_both["unfactored_mdl_chars"] < after_nist["unfactored_mdl_chars"] < before["unfactored_mdl_chars"]
            and after_both["compression_debt_ratio"]
            < after_nist["compression_debt_ratio"]
            < before["compression_debt_ratio"]
            and after_both["unfactored_positive_mdl_classes"]
            < after_nist["unfactored_positive_mdl_classes"]
            < before["unfactored_positive_mdl_classes"]
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--catalog",
        type=Path,
        default=DEFAULT_CATALOG_PATH,
        help="Path to constellation_canon_catalog.json (read-only).",
    )
    parser.add_argument(
        "--top-unfactored",
        type=int,
        default=10,
        help="Number of top unfactored candidate motifs to include.",
    )
    parser.add_argument(
        "--include-fenchel-projection",
        action="store_true",
        help="Include counterfactual Pillar 18 FenchelDual debt-reduction projection.",
    )
    parser.add_argument(
        "--include-nist448-projection",
        action="store_true",
        help="Include NIST-448 58-repo CryptoPrim factoring debt-reduction projection.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full deterministic JSON report to stdout.",
    )
    args = parser.parse_args(argv)

    try:
        data = load_catalog(args.catalog)
        report = compute_compression_debt(data, top_n_unfactored=args.top_unfactored)
        if args.include_fenchel_projection:
            report["fenchel_dual_projection"] = verify_fenchel_pillar_debt_reduction(data)
        if args.include_nist448_projection:
            report["nist448_projection"] = verify_nist448_debt_reduction(data)
        if args.include_nist448_projection and args.include_fenchel_projection:
            report["combined_cryptoprim_fenchel_projection"] = verify_combined_cryptoprim_fenchel_debt_reduction(data)
    except CatalogValidationError as exc:
        print(f"COMPRESSION_DEBT_AUDIT_ERROR: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    else:
        print(
            f"COMPRESSION_DEBT_OK: decls={report['total_declarations']} "
            f"shared_classes={report['shared_equivalence_classes']} "
            f"pos_mdl_classes={report['positive_mdl_classes']} "
            f"mapped={report['mapped_classes']} "
            f"unfactored={report['unfactored_positive_mdl_classes']} "
            f"debt_ratio={report['compression_debt_ratio']:.6f} "
            f"coverage_ratio={report['factored_coverage_ratio']:.6f} "
            f"unfactored_mdl_chars={report['unfactored_mdl_chars']:.2f}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
