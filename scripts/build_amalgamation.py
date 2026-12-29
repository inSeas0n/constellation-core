#!/usr/bin/env python3
"""Deterministic zero-network single-file amalgamator for ConstellationCore v3.2.0.

Topologically merges all 48 Pure-Init Lean 4.37.0 modules:
  RatQ.lean -> LinAlg.lean -> FinSum.lean -> CertComb.lean -> Protocol.lean -> CryptoPrim.lean ->
  ByteSec.lean -> AbstractEqSat.lean -> MemLayout.lean -> Consensus.lean -> WireJson.lean ->
  PairwiseWitness.lean -> BugCert.lean -> RatInterval.lean -> CapFlow.lean ->
  PinnedRegistry.lean -> GaloisControl.lean -> FenchelDual.lean -> BiomeCalculus.lean ->
  PedagogyDSR.lean -> OSKernel.lean -> DecentralizedCRDT.lean -> PQThreshold.lean ->
  TrustedClosure.lean -> ProofMesh.lean -> VeriTapFabric.lean -> VeriStepFabric.lean ->
  ProofChainRSI.lean
into `dist/ConstellationCoreSingle.lean` with a SHA-256 manifest header, drift
checking (`--check`), standalone compilation check (`--verify-compile`), and
ReplayBench LOC compression receipt emission (`--write-replay-receipt`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

TOPO_MODULES: tuple[str, ...] = (
    "RatQ.lean",
    "LinAlg.lean",
    "FinSum.lean",
    "CertComb.lean",
    "Protocol.lean",
    "CryptoPrim.lean",
    "ByteSec.lean",
    "AbstractEqSat.lean",
    "MemLayout.lean",
    "Consensus.lean",
    "WireJson.lean",
    "PairwiseWitness.lean",
    "BugCert.lean",
    "RatInterval.lean",
    "CapFlow.lean",
    "PinnedRegistry.lean",
    "GaloisControl.lean",
    "FenchelDual.lean",
    "BiomeCalculus.lean",
    "PedagogyDSR.lean",
    "OSKernel.lean",
    "DecentralizedCRDT.lean",
    "PQThreshold.lean",
    "TrustedClosure.lean",
    "ProofMesh.lean",
    "VeriTapFabric.lean",
    "VeriStepFabric.lean",
    "ProofChainRSI.lean",
    "Wave87Canon.lean",
    "VeriEpoch.lean",
    "VeriStack.lean",
    "ProofLedger.lean",
    "CertiTreeOS.lean",
    "CoopProof.lean",
    "KeyTileFabric.lean",
    "FoldWasmProof.lean",
    "PeerLeadV2.lean",
    "PeerLeadFabric.lean",
    "GrandUnification.lean",
    "WasmQuorumCert.lean",
    "DecompVault.lean",
    "ResiliCompress.lean",
    "VeriRefine.lean",
    "VeriContinuum.lean",
    "CrossPillarFibration.lean",
    "GrandSynthesis.lean",
    "ByteProofVM.lean",
    "CertKernelMPC.lean",
)

REPLAY_PAIRS: tuple[tuple[str, str, str], ...] = (
    ("Bench01_RatQMargin", "Bench01_RatQMargin.lean", "Baseline01_RatQMargin.lean"),
    ("Bench02_CauchyGram", "Bench02_CauchyGram.lean", "Baseline02_CauchyGram.lean"),
    ("Bench03_WitnessCert", "Bench03_WitnessCert.lean", "Baseline03_WitnessCert.lean"),
    ("Bench04_QuorumEpoch", "Bench04_QuorumEpoch.lean", "Baseline04_QuorumEpoch.lean"),
    ("Bench05_Sha256Limb", "Bench05_Sha256Limb.lean", "Baseline05_Sha256Limb.lean"),
    ("Bench06_ByteSecParser", "Bench06_ByteSecParser.lean", "Baseline06_ByteSecParser.lean"),
    ("Bench07_AbstractEqSat", "Bench07_AbstractEqSat.lean", "Baseline07_AbstractEqSat.lean"),
    ("Bench08_MemLayout", "Bench08_MemLayout.lean", "Baseline08_MemLayout.lean"),
    ("Bench09_Consensus", "Bench09_Consensus.lean", "Baseline09_Consensus.lean"),
    ("Bench10_WireJson", "Bench10_WireJson.lean", "Baseline10_WireJson.lean"),
    ("Bench11_PairwiseWitness", "Bench11_PairwiseWitness.lean", "Baseline11_PairwiseWitness.lean"),
    ("Bench12_BugCert", "Bench12_BugCert.lean", "Baseline12_BugCert.lean"),
    ("Bench13_RatInterval", "Bench13_RatInterval.lean", "Baseline13_RatInterval.lean"),
    ("Bench14_FinSumGolden", "Bench14_FinSumGolden.lean", "Baseline14_FinSumGolden.lean"),
    ("Bench15_ShiftedProjRatQ", "Bench15_ShiftedProjRatQ.lean", "Baseline15_ShiftedProjRatQ.lean"),
    ("Bench16_CapFlow", "Bench16_CapFlow.lean", "Baseline16_CapFlow.lean"),
    ("Bench17_PinnedRegistry", "Bench17_PinnedRegistry.lean", "Baseline17_PinnedRegistry.lean"),
    ("Bench18_GaloisControl", "Bench18_GaloisControl.lean", "Baseline18_GaloisControl.lean"),
)

_INTERNAL_IMPORT_RE = re.compile(r"^\s*import\s+ConstellationCore(?:\.[A-Za-z0-9_]+)?\s*$")


def _read_lf(path: Path) -> str:
    return path.read_text(encoding="utf-8").replace("\r\n", "\n")


def compute_sources_manifest(repo_root: Path) -> tuple[str, dict[str, str], list[tuple[str, str]]]:
    """Return (manifest_sha256, per_file_sha256, [(rel_posix, lf_text), ...])."""
    core_dir = repo_root / "lean" / "ConstellationCore"
    h = hashlib.sha256()
    h.update(b"constellation-core-amalgamation-v1\x00")
    per_file: dict[str, str] = {}
    items: list[tuple[str, str]] = []
    for mod in TOPO_MODULES:
        src_path = core_dir / mod
        if not src_path.is_file():
            raise FileNotFoundError(f"Missing core module: {src_path}")
        rel_posix = f"lean/ConstellationCore/{mod}"
        text = _read_lf(src_path)
        raw = text.encode("utf-8")
        file_sha = hashlib.sha256(raw).hexdigest()
        per_file[rel_posix] = file_sha
        h.update(rel_posix.encode("utf-8") + b"\x00" + raw + b"\x00")
        items.append((rel_posix, text))
    return h.hexdigest(), per_file, items


def render_amalgamation(repo_root: Path) -> tuple[str, str, dict[str, str]]:
    """Build deterministic LF single-file Lean source in memory."""
    manifest_sha, per_file, items = compute_sources_manifest(repo_root)
    header_lines = [
        "/-",
        "  ConstellationCoreSingle.lean — Deterministic Zero-Network Single-File Amalgamation",
        "  Version: 3.2.0 · Lean Toolchain: leanprover/lean4:v4.37.0 (Pure-Init, 0 Mathlib)",
        "  Axiom Ceiling: strictly <= {propext} (ZERO Classical.choice, ZERO Quot.sound, ZERO sorryAx)",
        "  Author: Jordan D. Endres (Independent Researcher, Madison, WI; ORCID 0009-0007-1081-324X)",
        "  License: MIT",
        f"  sources_manifest_sha256: {manifest_sha}",
    ]
    for rel_posix, digest in per_file.items():
        header_lines.append(f"  source_sha256[{rel_posix}]: {digest}")
    header_lines.extend(
        [
            "  Generated deterministically by scripts/build_amalgamation.py — DO NOT EDIT BY HAND.",
            "-/",
            "",
        ]
    )

    body_parts: list[str] = ["\n".join(header_lines)]
    for rel_posix, text in items:
        mod_name = Path(rel_posix).stem
        filtered_lines = [
            line for line in text.splitlines() if not _INTERNAL_IMPORT_RE.match(line)
        ]
        # Trim leading/trailing blank lines inside each stitched section for clean determinism.
        while filtered_lines and not filtered_lines[0].strip():
            filtered_lines.pop(0)
        while filtered_lines and not filtered_lines[-1].strip():
            filtered_lines.pop()
        section_banner = (
            f"-- ============================================================================\n"
            f"-- BEGIN AMALGAMATED MODULE: ConstellationCore.{mod_name} ({rel_posix})\n"
            f"-- sha256: {per_file[rel_posix]}\n"
            f"-- ============================================================================\n"
        )
        section_footer = (
            f"\n-- END AMALGAMATED MODULE: ConstellationCore.{mod_name}\n"
        )
        body_parts.append(section_banner + "\n".join(filtered_lines) + section_footer)

    output = "\n".join(body_parts).rstrip("\n") + "\n"
    return output, manifest_sha, per_file


def count_lean_code_loc(text: str) -> int:
    """Count non-blank, non-comment Lean lines (handles nested /- ... -/ and --)."""
    out_lines: list[str] = []
    depth = 0
    for raw_line in text.replace("\r\n", "\n").splitlines():
        i = 0
        n = len(raw_line)
        buf: list[str] = []
        while i < n:
            if depth == 0 and raw_line[i : i + 2] == "--":
                break
            if raw_line[i : i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and raw_line[i : i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(raw_line[i])
            i += 1
        stripped = "".join(buf).strip()
        if stripped:
            out_lines.append(stripped)
    return len(out_lines)


def measure_replay_compression(repo_root: Path) -> dict[str, object]:
    """Compute exact non-comment Lean LOC compression across all 18 ReplayBench tasks."""
    replay_dir = repo_root / "lean" / "ReplayBench"
    tasks: list[dict[str, object]] = []
    total_bench = 0
    total_base = 0
    for task_id, bench_name, base_name in REPLAY_PAIRS:
        bench_path = replay_dir / bench_name
        base_path = replay_dir / base_name
        bench_text = _read_lf(bench_path)
        base_text = _read_lf(base_path)
        bench_loc = count_lean_code_loc(bench_text)
        base_loc = count_lean_code_loc(base_text)
        reduction_pct = round(100.0 * (1.0 - (bench_loc / base_loc)), 2) if base_loc > 0 else 0.0
        total_bench += bench_loc
        total_base += base_loc
        tasks.append(
            {
                "task_id": task_id,
                "consumer_file": f"lean/ReplayBench/{bench_name}",
                "baseline_file": f"lean/ReplayBench/{base_name}",
                "consumer_loc": bench_loc,
                "baseline_loc": base_loc,
                "loc_saved": base_loc - bench_loc,
                "reduction_pct": reduction_pct,
                "meets_60pct_gate": reduction_pct >= 60.0,
            }
        )
    overall_pct = round(100.0 * (1.0 - (total_bench / total_base)), 2) if total_base > 0 else 0.0
    return {
        "schema": "constellation_core.replay_compression_receipt.v1",
        "lean_toolchain": "leanprover/lean4:v4.37.0",
        "task_count": len(tasks),
        "total_consumer_loc": total_bench,
        "total_baseline_loc": total_base,
        "total_loc_saved": total_base - total_bench,
        "overall_reduction_pct": overall_pct,
        "min_task_reduction_pct": min(
            t["reduction_pct"] for t in tasks if isinstance(t["reduction_pct"], float | int)
        ),
        "gate_threshold_pct": 60.0,
        "gate_passed": overall_pct >= 60.0 and all(bool(t["meets_60pct_gate"]) for t in tasks),
        "tasks": tasks,
    }


def verify_standalone_compile(repo_root: Path, single_path: Path) -> None:
    """Compile the single-file amalgamation standalone under Lean 4.37.0."""
    lean_dir = repo_root / "lean"
    env = os.environ.copy()
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    cmd = [
        "lake",
        "env",
        "lean",
        "-D",
        "warningAsError=true",
        "-D",
        "warn.sorry=true",
        str(single_path.resolve()),
    ]
    proc = subprocess.run(cmd, cwd=lean_dir, env=env, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Standalone amalgamation compile failed (rc={proc.returncode}):\n"
            f"{proc.stdout}\n{proc.stderr}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="ConstellationCore repository root.",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output path (default: <root>/dist/ConstellationCoreSingle.lean).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Fail closed if existing amalgamation differs by even 1 byte from sources.",
    )
    parser.add_argument(
        "--verify-compile",
        action="store_true",
        help="Compile dist/ConstellationCoreSingle.lean standalone with Lean 4.37.0.",
    )
    parser.add_argument(
        "--write-replay-receipt",
        action="store_true",
        help="Write deterministic artifacts/replay_compression_receipt.json.",
    )
    args = parser.parse_args(argv)
    repo_root = args.root.resolve()
    out_path = args.out.resolve() if args.out is not None else repo_root / "dist" / "ConstellationCoreSingle.lean"

    rendered, manifest_sha, per_file = render_amalgamation(repo_root)
    rendered_bytes = rendered.encode("utf-8")
    out_sha = hashlib.sha256(rendered_bytes).hexdigest()

    if args.check:
        if not out_path.is_file():
            print(f"DRIFT_ERROR: missing amalgamation file: {out_path}", file=sys.stderr)
            return 1
        actual_bytes = out_path.read_bytes()
        if actual_bytes != rendered_bytes:
            actual_sha = hashlib.sha256(actual_bytes).hexdigest()
            print(
                f"DRIFT_ERROR: amalgamation drift detected! expected_sha256={out_sha} "
                f"actual_sha256={actual_sha}",
                file=sys.stderr,
            )
            return 1
        print(
            f"AMALGAMATION_OK: byte-exact match (modules={len(per_file)}, "
            f"bytes={len(rendered_bytes)}, manifest_sha256={manifest_sha}, sha256={out_sha})"
        )
    else:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(rendered_bytes)
        print(
            f"WROTE_AMALGAMATION: {out_path.name} (modules={len(per_file)}, "
            f"bytes={len(rendered_bytes)}, manifest_sha256={manifest_sha}, sha256={out_sha})"
        )

    if args.write_replay_receipt:
        receipt = measure_replay_compression(repo_root)
        receipt_path = repo_root / "artifacts" / "replay_compression_receipt.json"
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(
            json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        print(
            f"WROTE_REPLAY_RECEIPT: overall_reduction_pct={receipt['overall_reduction_pct']}% "
            f"({receipt['total_consumer_loc']}/{receipt['total_baseline_loc']} LOC)"
        )
        if not receipt["gate_passed"]:
            print("REPLAY_GATE_FAILED: compression < 60%", file=sys.stderr)
            return 1

    if args.verify_compile:
        verify_standalone_compile(repo_root, out_path)
        print("STANDALONE_COMPILE_OK: dist/ConstellationCoreSingle.lean compiled with 0 warnings")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
