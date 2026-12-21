<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v1.1.0: 62-Repo 6-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, ByteSec Pillar, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v1.1.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25484247.svg)](https://doi.org/10.5281/zenodo.25484247) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**62-Repo 6-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`ByteSec` included), Offline Single-File Amalgamation, Out-of-Repo SQLite FTS5 Proof Graph, and Binder-Modulo Proof Hypergraph.**

## Architecture & Trust Boundary

`ConstellationCore` consolidates recurring Pure-`Init` proof infrastructure distilled across 60 Lean-bearing `SHIPPED_ZENODO` repos (`1,272` `.lean` files, `169,796` declarations) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `ConstellationCore.RatQ` | Division-free `RatQ`, `ofInt`/`add`/`sub`/`mul`/`sq`/`abs`/`divPos`, `int_sq_nonneg`, `le_trans`, `add_le_add`, `mul_le_mul_of_nonneg_{left,right}`, `int_am_gm`, `ratq_am_gm` | `<= {propext}` (`0` choice) |
| **2. Finite Linear Algebra** | `ConstellationCore.LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange identity, exact integer `cauchy_schwarz_int` | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `ConstellationCore.CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `witnessAllNonzero`, `checkMargin`, `checkAllMargins` + soundness/completeness bridges | `[]` / `[propext]` (`0` choice) |
| **4. Protocol & Finite-Info** | `ConstellationCore.Protocol` | `TransSys`, `Reachable` induction, `EpochMono` anti-rollback, finite pigeonhole `quorum_intersection`, Padé log bracket `log_tangent_sandwich`, `chiSqFin_nonneg` | `[]` / `[propext]` (`0` choice) |
| **5. Crypto Primitives** | `ConstellationCore.CryptoPrim` | `addNoOverflowU32`/`U64`, `limbVal2_add` (`2^32`/`2^64`), executable Pure-`Init` SHA-256 (`compressBlock`, `sha256Bytes`) verified vs. NIST FIPS 180-4 (`""`, `"abc"`, 448-bit) | `[]` / `[propext]` (`0` choice) |
| **6. Byte-Slice Security** | `ConstellationCore.ByteSec` | Raw `List Nat` ASCII bounds (`sliceInBounds`, `subwindow_safe`, `prefix_suffix_partition_safe`), CRLF/control-byte sanitization (`noCrLfInject`, `headerSanitized_rejects_smuggling`), 4-state path confinement (`confinedUnderRoot_sound`), HTTP CL/TE & `frameBoundOk_sound` | `[]` / `[propext]` (`0` choice, `0` quot) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **102 / 102** public theorems depend strictly on `<= {propext}` (`43` zero-axiom, `59` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `ByteSec`: `18` zero-axiom + `1` `[propext]`).
- **Palomar 5/5 Multi-Kernel Replay (`lean/Challenge.lean` + `dist/ConstellationCoreSingle.lean`):** All 36 curated flagship theorems (`6` per pillar) plus all 102 standalone theorems replay cleanly across **`lean-kernel-challenge`**, **`leanchecker-paranoid`**, **`nanoda_bin`**, **`con-leche`**, and **`con-ron`**.
- **6-Module Single-File Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> LinAlg -> CertComb -> Protocol -> CryptoPrim -> ByteSec`), SHA-256-manifested, zero-network drop-in checked standalone and drift-guarded via `scripts/build_amalgamation.py --check --verify-compile`.
- **Differential Refinement (`artifacts/golden_vectors.json`):** `27` golden vectors (`5` `ByteSec` + `22` core) emitted by `lean/EmitGoldenVectors.lean` and verified bit-for-bit by `scripts/verify_golden_vectors.py` against `fractions.Fraction`, NIST `hashlib.sha256`, and Python ASCII/path/framing oracles.
- **Replay Compression (`lean/ReplayBench/`):** `6` compiled consumer benchmarks vs. inline Pure-`Init` baselines achieve **`88.6%`** overall proof-LOC reduction (`70` vs. `614` LOC; per-task `77.78%–94.85%`; `Bench06_ByteSecParser`: `90.59%`, gate `>= 60%`).
- **Negative Controls & Adversarial Suite:** `10/10` kernel refutations (`lean/neg/neg_01..10_*.lean`, incl. `neg_09` CRLF bypass & `neg_10` traversal bypass, each `rc = 1`) plus `TC1–TC12` offline `pytest` suite.
- **62-Repo Hypergraph & Out-of-Repo SQLite FTS5 (`scripts/mine_constellation_canon.py`):** Enforces `Law C4` (`SHIPPED_ZENODO >= 62`; `60/62` Lean repos, `1,272` files, `169,796` decls, `65,797` edges, `420` equivalence classes, `216` taint-free mappings across `6` pillars, `0` taint leaks) and builds out-of-repo `owned_proof_graph.sqlite` (`SQLite == Parquet == DuckDB` bit-exact, `integrity_check == ok`, `< 5 ms` FTS5 lookup, `0` SQLite binary in git).

## Quickstart

### 1. Build & Certify Lean 4.37.0 Package

```bash
cd lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
lake env lean -D warningAsError=true -D warn.sorry=true ../dist/ConstellationCoreSingle.lean
```

### 2. Run Differential Verifier, Amalgamation Guard & `TC1–TC12` Suite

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
