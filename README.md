<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v1.0.0: 50-Repo Pure-Init Lean 4.37.0 Shared Proof Canon, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v1.0.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448873.svg)](https://doi.org/10.5281/zenodo.25448873) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**50-Repo Pure-`Init` Lean 4.37.0 Shared Proof Canon, Deterministic Offline Single-File Amalgamation, and Binder-Modulo Proof Hypergraph.**

## Architecture & Trust Boundary

`ConstellationCore` consolidates the recurring Pure-`Init` proof infrastructure distilled across 48 Lean-bearing publicly archived `SHIPPED_ZENODO` repositories (`1,110` clean `.lean` files, `165,360` declarations) into a single zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `ConstellationCore.RatQ` | Division-free `RatQ`, `ofInt`/`add`/`sub`/`mul`/`sq`/`abs`/`divPos`, `int_sq_nonneg`, `le_trans`, `add_le_add`, `mul_le_mul_of_nonneg_{left,right}`, `int_am_gm`, `ratq_am_gm` | `<= {propext}` (`0` choice) |
| **2. Finite Linear Algebra** | `ConstellationCore.LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange double-sum identity, exact integer `cauchy_schwarz_int` | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `ConstellationCore.CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `witnessAllNonzero`, `checkMargin`, `checkAllMargins` + soundness/completeness bridges | `[]` / `[propext]` (`0` choice) |
| **4. Protocol & Finite-Info** | `ConstellationCore.Protocol` | `TransSys`, `Reachable` invariant induction, `EpochMono` anti-rollback, finite pigeonhole `quorum_intersection`, rational Padé log bracket `log_tangent_sandwich`, `chiSqFin_nonneg` | `[]` / `[propext]` (`0` choice) |
| **5. Crypto Primitives** | `ConstellationCore.CryptoPrim` | `addNoOverflowU32`/`addNoOverflowU64`, `limbVal2_add` (`2^32`/`2^64`), executable Pure-`Init` SHA-256 (`sha256K`, `compressBlock`, `sha256Bytes`) verified against NIST FIPS 180-4 (`""`, `"abc"`, 448-bit) | `[]` / `[propext]` (`0` choice) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **83 / 83** public theorems depend strictly on `<= {propext}` (`25` literally zero-axiom, `58` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**).
- **Palomar 5/5 Multi-Kernel Replay (`lean/Challenge.lean` + `dist/ConstellationCoreSingle.lean`):** All 30 curated flagship theorems in `lean/Challenge.lean` (plus all 83 standalone theorems in `dist/ConstellationCoreSingle.lean`) replay cleanly across **`lean-kernel-challenge`**, **`leanchecker-paranoid`**, **`nanoda_bin`**, **`con-leche`**, and **`con-ron`** (`lean4lean` skipped due to upstream `.olean` header mismatch on `v4.37.x`).
- **Offline Single-File Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched, SHA-256-manifested, zero-network single-file Lean 4.37.0 drop-in for air-gapped containers (`network_mode = "no-network"`). Verified standalone with `lean -D warningAsError=true -D warn.sorry=true` and guarded against 1-byte drift via `scripts/build_amalgamation.py --check`.
- **Differential Refinement (`artifacts/golden_vectors.json`):** Emitted live by `lean/EmitGoldenVectors.lean` and verified bit-for-bit by `scripts/verify_golden_vectors.py` against Python `fractions.Fraction` and NIST FIPS 180-4 `hashlib.sha256`.
- **Replay Compression (`lean/ReplayBench/`, `artifacts/replay_compression_receipt.json`):** 5 compiled consumer benchmarks vs. self-contained inline Pure-`Init` baselines achieve **`87.84%`** overall proof-LOC reduction (`54` vs. `444` LOC; per-task range `77.78%–94.85%`, gate `>= 60%`).
- **Negative Controls & Hard Negatives:** `8/8` genuine kernel refutations (`lean/neg/neg_01..08_*.lean`, each exiting `rc = 1` on mathematical/axiom refutation) plus `HN1–HN8` offline `pytest` suite (`tests/test_constellation_core.py`).
- **50-Repo Binder-Modulo Proof Hypergraph (`scripts/mine_constellation_canon.py`):** Admits strictly `SHIPPED_ZENODO` repositories (`48/50` Lean-bearing repos, `1,110` files, `165,360` declarations, `254` cross-repo equivalence classes, `120` taint-free canon mappings, `clean_taint_leaks == 0`, PyArrow == DuckDB round-trip verified across all 4 Parquet splits).

## Quickstart

### 1. Build & Certify Lean 4.37.0 Package

```bash
cd lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
lake env lean -D warningAsError=true -D warn.sorry=true ../dist/ConstellationCoreSingle.lean
```

### 2. Run Differential Verifier, Amalgamation Drift Guard & Hard-Negative Suite

```bash
uv sync --extra dev
uv run python scripts/verify_golden_vectors.py
uv run python scripts/build_amalgamation.py --check
uv run python -m pytest tests/test_constellation_core.py -v
uv run ruff check scripts tests
```

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Research direction, architecture, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all Lean 4.37.0 theorems, negative controls, differential vectors, and independent multi-kernel replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
