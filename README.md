<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v1.5.0: 11-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, ByteSec, AbstractEqSat, MemLayout, Consensus, WireJson, PairwiseWitness, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v1.5.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**11-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`ByteSec` + `AbstractEqSat` + `MemLayout` + `Consensus` + `WireJson` + `PairwiseWitness`), Offline Single-File Amalgamation, Out-of-Repo SQLite FTS5 Proof Graph, and Binder-Modulo Proof Hypergraph.** Version DOI [`10.5281/zenodo.25631974`](https://doi.org/10.5281/zenodo.25631974) (Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872)).

## Architecture & Trust Boundary

`ConstellationCore` consolidates recurring Pure-`Init` proof infrastructure distilled across 73 `SHIPPED_ZENODO` repos (`71` Lean-bearing, `1,776` `.lean` files, `178,685` declarations) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `ConstellationCore.RatQ` | Division-free `RatQ`, `ofInt`/`add`/`sub`/`mul`/`sq`/`abs`/`divPos`, `int_sq_nonneg`, `le_trans`, `add_le_add`, `mul_le_mul_of_nonneg_{left,right}`, `int_am_gm`, `ratq_am_gm` (`36` thms) | `<= {propext}` (`0` choice) |
| **2. Finite Linear Algebra** | `ConstellationCore.LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange identity, exact integer `cauchy_schwarz_int` (`17` thms) | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `ConstellationCore.CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `checkAllZip` (`sound`/`iff`/`append`), zero-axiom Bool helpers, `witnessAllNonzero`, `checkMargin`, `checkAllMargins` (`18` thms) | `[]` / `[propext]` (`0` quot) |
| **4. Protocol & Finite-Info** | `ConstellationCore.Protocol` | `TransSys`, `Reachable` induction, `EpochMono` anti-rollback, finite pigeonhole `quorum_intersection`, Padé log bracket `log_tangent_sandwich`, `chiSqFin_nonneg` (`10` thms) | `[]` / `[propext]` (`0` choice) |
| **5. Crypto Primitives** | `ConstellationCore.CryptoPrim` | `addNoOverflowU32`/`U64`, `limbVal2_add` (`2^32`/`2^64`), executable Pure-`Init` SHA-256 (`compressBlock`, `sha256Bytes`) verified vs. NIST FIPS 180-4 (`""`, `"abc"`, 448-bit) (`11` thms) | `[]` / `[propext]` (`0` choice) |
| **6. Byte-Slice Security** | `ConstellationCore.ByteSec` | Raw `List Nat` ASCII bounds (`subwindow_safe`, `prefix_suffix_partition_safe`), CRLF sanitization (`headerSanitized_rejects_smuggling`), `confinedUnderRoot_sound`, `clTeExclusive_rejects_dual_framing` (`19` thms) | `[]` / `[propext]` (`0` quot) |
| **7. Abstract EqSat (`2612.00698`)** | `ConstellationCore.AbstractEqSat` | Constructive `Sign` lattice (`sign_join_comm`, `evalSign_sound`), `intAbs_triangle`, `weighted_young_cleared`, `schur_2x2_psd_cleared`, preorder `checkLeChain_sound` (`28` thms) | `[]` / `[propext]` (`0` quot) |
| **8. Systems Memory & Layout** | `ConstellationCore.MemLayout` | `isPow2Nat_sound`, overflow-free `alignPad` (`idempotent`/`mono`), `mulFitsBound` & `shape4dFitsBound_sound`, `blockDivisible_reconstruct`, `adjacent_aligned_spans_disjoint`, `mmapSubrangeSafe_sound` (`24` thms) | `[]` / `[propext]` (`0` quot) |
| **9. Distributed Consensus** | `ConstellationCore.Consensus` | Raft `VoteRecord`/`election_safety`/`quorumCheck_sound` (via `Protocol.quorum_intersection`), `LogValid`/`log_matching_prefix`, `LogPos`/`logUpToDate`, `commit_mono_no_rollback`, MVCC `RevPair`/`compactionAdmit`/`compaction_rejects_stale`, `LeaseState`/`lease_expired_after_ttl`, RBAC `KeyRange`/`rangeSubsumes_sound`/`range_empty_reject` (`30` thms) | `[]` (`30/30` zero-axiom) |
| **10. Wire & JSON Serialization** | `ConstellationCore.WireJson` | Big-endian `writeBE16/32/64` & `readBE16/32/64` round-trips/short-buffer `none`, `wireSliceBE32Valid_sound`, `hexDigit_injective`, `byteToHexChars_length`, `u32ToHexChars_length`, `bytesToHexChars_length/append/allLowerHex`, `jBoolChars_injective`, `escapeJsonChars_noRawCrLf`, `jNatList_nil` (`26` thms) | `<= {propext}` (`19` `[]`, `7` `[propext]`) |
| **11. Pairwise Witness Certs** | `ConstellationCore.PairwiseWitness` | Strict upper-triangular `checkNatPairRow`/`checkAllNatPairs` (`sound`/`complete`/`iff`/`append_cons`/`sublist`/`mono`), paired `checkAllValid` (`length`/`sound`/`iff`/`append`), one-shot `checkWitnessCert`/`witness_valid_and_pairs_sound`/`witness_pairwise_lift`, shifted-Nat `dotShiftedInt_shift_identity`/`natPairBound_of_shifted_check`/`shiftedDot_bound_sound`/`shiftedDot_linear_lt_sound` (`35` thms) | `<= {propext}` (`27` `[]`, `8` `[propext]`) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **254 / 254** public theorems depend strictly on `<= {propext}` (`139` zero-axiom, `115` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `Consensus`: `30/30` `[]`; `WireJson`: `19` `[]` + `7` `[propext]`; `PairwiseWitness`: `27` `[]` + `8` `[propext]`).
- **Palomar 5/5 Multi-Kernel Replay (`lean/Challenge.lean` + `dist/ConstellationCoreSingle.lean`):** All **66** curated flagship theorems (`6`/pillar) plus **254** standalone theorems (`320` total) replay across **`lean-kernel-challenge`**, **`leanchecker-paranoid`**, **`nanoda_bin`**, **`con-leche`**, and **`con-ron`**.
- **11-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> ... -> WireJson -> PairwiseWitness`), SHA-256 `81612c0a...`, verified via `scripts/build_amalgamation.py --check --verify-compile`.
- **Differential Refinement (`artifacts/golden_vectors.json`):** `59` golden vectors (`6` `PairwiseWitness` + `6` `WireJson` + `6` `Consensus` + `6` `MemLayout` + `6` `AbstractEqSat` + `5` `ByteSec` + `24` core) verified bit-for-bit by `scripts/verify_golden_vectors.py`.
- **Replay Compression (`lean/ReplayBench/`):** `11` consumer proofs achieve **`88.90%`** LOC cut (`201` vs. `1,810` LOC, gate `>= 60%`).
- **Negative Controls & Suite:** `20/20` kernel refutations (`lean/neg/neg_01..20_*.lean`, incl. `neg_19`/`neg_20` pairwise violation & witness length mismatch, `rc = 1`) + `TC1–TC18` offline `pytest`.
- **73-Repo Hypergraph (`scripts/mine_constellation_canon.py`):** Enforces `Law C4` (`>= 62` `SHIPPED_ZENODO`; live `73` admitted / `71` Lean-bearing, `178,685` decls, `590` eq classes, `334` canon maps, `0` taint leaks) with out-of-repo SQLite FTS5 (`0` SQLite in git).

## Quickstart

```bash
cd lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
lake env lean -D warningAsError=true -D warn.sorry=true ../dist/ConstellationCoreSingle.lean
cd ..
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
