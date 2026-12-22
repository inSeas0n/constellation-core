<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v1.2.0: 7-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, ByteSec, AbstractEqSat, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v1.2.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**7-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`ByteSec` + `AbstractEqSat`), Offline Single-File Amalgamation, Out-of-Repo SQLite FTS5 Proof Graph, and Binder-Modulo Proof Hypergraph.**

## Architecture & Trust Boundary

`ConstellationCore` consolidates recurring Pure-`Init` proof infrastructure distilled across 60 Lean-bearing `SHIPPED_ZENODO` repos (`1,272` `.lean` files, `169,796` declarations) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `ConstellationCore.RatQ` | Division-free `RatQ`, `ofInt`/`add`/`sub`/`mul`/`sq`/`abs`/`divPos`, `int_sq_nonneg`, `le_trans`, `add_le_add`, `mul_le_mul_of_nonneg_{left,right}`, `int_am_gm`, `ratq_am_gm` | `<= {propext}` (`0` choice) |
| **2. Finite Linear Algebra** | `ConstellationCore.LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange identity, exact integer `cauchy_schwarz_int` | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `ConstellationCore.CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `witnessAllNonzero`, `checkMargin`, `checkAllMargins` + soundness/completeness bridges | `[]` / `[propext]` (`0` choice) |
| **4. Protocol & Finite-Info** | `ConstellationCore.Protocol` | `TransSys`, `Reachable` induction, `EpochMono` anti-rollback, finite pigeonhole `quorum_intersection`, Padé log bracket `log_tangent_sandwich`, `chiSqFin_nonneg` | `[]` / `[propext]` (`0` choice) |
| **5. Crypto Primitives** | `ConstellationCore.CryptoPrim` | `addNoOverflowU32`/`U64`, `limbVal2_add` (`2^32`/`2^64`), executable Pure-`Init` SHA-256 (`compressBlock`, `sha256Bytes`) verified vs. NIST FIPS 180-4 (`""`, `"abc"`, 448-bit) | `[]` / `[propext]` (`0` choice) |
| **6. Byte-Slice Security** | `ConstellationCore.ByteSec` | Raw `List Nat` ASCII bounds (`subwindow_safe`, `prefix_suffix_partition_safe`), CRLF/control sanitization (`headerSanitized_rejects_smuggling`), 4-state `confinedUnderRoot_sound`, HTTP `clTeExclusive_rejects_dual_framing` | `[]` / `[propext]` (`0` choice, `0` quot) |
| **7. Abstract EqSat (`2612.00698`)** | `ConstellationCore.AbstractEqSat` | Constructive `Sign` lattice (`sign_join_comm`, `evalSign_sound`), `intAbs_triangle`, `weighted_young_cleared`, `schur_2x2_psd_cleared`, preorder `checkLeChain_sound` (`28` thms) | `[]` / `[propext]` (`0` choice, `0` quot) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **130 / 130** public theorems depend strictly on `<= {propext}` (`48` zero-axiom, `82` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `ByteSec`: `18` `[]` + `1` `[propext]`; `AbstractEqSat`: `5` `[]` + `23` `[propext]`).
- **Palomar 5/5 Multi-Kernel Replay (`lean/Challenge.lean` + `dist/ConstellationCoreSingle.lean`):** All **42** curated flagship theorems (`6` per pillar, `19` `[]` + `23` `[propext]`) plus all **130** standalone theorems replay cleanly across **`lean-kernel-challenge`**, **`leanchecker-paranoid`**, **`nanoda_bin`**, **`con-leche`**, and **`con-ron`**.
- **7-Module Single-File Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> LinAlg -> CertComb -> Protocol -> CryptoPrim -> ByteSec -> AbstractEqSat`), SHA-256-manifested (`73ce6f76...`), zero-network drop-in checked via `scripts/build_amalgamation.py --check --verify-compile`.
- **Differential Refinement (`artifacts/golden_vectors.json`):** `33` golden vectors (`6` `AbstractEqSat` + `5` `ByteSec` + `22` core) emitted by `lean/EmitGoldenVectors.lean` and verified bit-for-bit by `scripts/verify_golden_vectors.py`.
- **Replay Compression (`lean/ReplayBench/`):** `7` compiled consumer benchmarks vs. inline Pure-`Init` baselines achieve **`90.32%`** overall proof-LOC reduction (`86` vs. `888` LOC; `Bench07_AbstractEqSat`: `94.16%`, gate `>= 60%`).
- **Negative Controls & Adversarial Suite:** `12/12` kernel refutations (`lean/neg/neg_01..12_*.lean`, incl. `neg_11`/`neg_12` unsound `Sign`/mul lifts, each `rc = 1`) plus `TC1–TC15` offline `pytest` suite.
- **62+ Hypergraph & Out-of-Repo SQLite FTS5 (`scripts/mine_constellation_canon.py`):** Enforces `Law C4` (`SHIPPED_ZENODO >= 62`, `0` taint leaks) and builds out-of-repo `owned_proof_graph.sqlite` (`SQLite == Parquet == DuckDB`, `< 5 ms` FTS5 lookup, `0` SQLite binary in git).

## Quickstart

### 1. Build & Certify Lean 4.37.0 Package

```bash
cd lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
lake env lean -D warningAsError=true -D warn.sorry=true ../dist/ConstellationCoreSingle.lean
```

### 2. Run Differential Verifier, Amalgamation Guard & `TC1–TC15` Suite

```bash
uv sync --extra dev
uv run python scripts/verify_golden_vectors.py
uv run python scripts/build_amalgamation.py --check --verify-compile
uv run python -m pytest tests/test_constellation_core.py -v
uv run ruff check scripts tests
```

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Research direction, architecture, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all Lean 4.37.0 theorems, negative controls, differential vectors, and independent multi-kernel replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
