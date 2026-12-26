<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v2.0.0: 14-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, FinSum, ByteSec, AbstractEqSat, MemLayout, Consensus, WireJson, PairwiseWitness, BugCert, RatInterval, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v2.0.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**14-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`RatQ`, `FinSum`, `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`, `WireJson`, `PairwiseWitness`, `BugCert`, `RatInterval`), Offline Amalgamation, SQLite FTS5 Graph & Proof Hypergraph.** Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872) (`v2.0.0` pre-mint; prior `v1.8.0`: [`25642332`](https://doi.org/10.5281/zenodo.25642332)).

## Architecture & Trust Boundary

`ConstellationCore` consolidates Pure-`Init` proof infrastructure mined across 96 `SHIPPED_ZENODO` repos (`94` Lean-bearing, `2,104` `.lean` files, `197,225` decls) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `RatQ` | `RatQ`, `mkNorm`/`reduce`/`half`/`clip`/`divPos`, `[]` `isqrtNat`, `SublinearGrowth`, `equiv` ring-hom (`add_assoc_eqv`/`mul_add_eqv`/`mul_eqv_mul`/`le_of_eqv_left`/`mul_pos`/`sq_nonneg`), `eValue_convex_avg_le`, `cbf_discrete_margin_preserve` (`91` thms) | `<= {propext}` (`13` `[]`) |
| **2. Finite Linear Algebra** | `LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange identity, exact `cauchy_schwarz_int` (`17` thms) | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `checkAllZip`, zero-axiom Bool helpers, `witnessAllNonzero`, `checkMargin` (`18` thms) | `[]` / `[propext]` (`17` `[]`) |
| **4. Protocol & Finite-Info** | `Protocol` | `TransSys`, `Reachable` induction, `EpochMono`, finite pigeonhole `quorum_intersection`, Padé `log_tangent_sandwich`, `chiSqFin_nonneg` (`10` thms) | `[]` / `[propext]` (`7` `[]`) |
| **5. Crypto Primitives** | `CryptoPrim` | `addNoOverflowU32`/`U64`, `limbVal2_add`, Pure-`Init` SHA-256 (`padSha256`/`padSha256_len_mod_64`, `compressBlock`, `sha256Bytes`) vs. NIST FIPS 180-4 (`14` thms) | `[]` / `[propext]` (`6` `[]`) |
| **6. Byte-Slice Security** | `ByteSec` | ASCII bounds (`subwindow_safe`, `prefix_suffix_partition_safe`), CRLF `headerSanitized_rejects_smuggling`, `confinedUnderRoot_sound`, `clTeExclusive` (`19` thms) | `[]` / `[propext]` (`18` `[]`) |
| **7. Abstract EqSat (`2612.00698`)** | `AbstractEqSat` | Constructive `Sign` lattice (`sign_join_comm`, `evalSign_sound`), `intAbs_triangle`, `weighted_young_cleared`, `schur_2x2_psd_cleared`, `checkLeChain_sound` (`28` thms) | `[]` / `[propext]` (`5` `[]`) |
| **8. Systems Memory & Layout** | `MemLayout` | `isPow2Nat_sound`, `alignPad` (`idempotent`/`mono`), `shape4dFitsBound_sound`, `blockDivisible_reconstruct`, `adjacent_aligned_spans_disjoint`, `mmapSubrangeSafe_sound` (`24` thms) | `[]` / `[propext]` (`6` `[]`) |
| **9. Distributed Consensus** | `Consensus` | Raft `election_safety`/`quorumCheck_sound`, `log_matching_prefix`, `logUpToDate`, `commit_mono_no_rollback`, MVCC `compaction_rejects_stale`, `LeaseState`, RBAC `rangeSubsumes_sound` (`30` thms) | `[]` (`30/30` zero-axiom) |
| **10. Wire & JSON Serialization** | `WireJson` | `writeBE16/32/64` & `readBE16/32/64`, `hexDigit_injective`, `sha256Hex` NIST bridge, `escapeJsonChars_noRawCrLf`, `jRow`, plus scoped `WireJson.Golden` (`GoldenVector`, `mkRow`, `jsonIntList`, `jsonEscape`, `buildGoldenJson`, `buildGoldenRowsChars_noRawCrLf`, `checkJsonSafeBytes_sound`) (`51` thms) | `<= {propext}` (`39` `[]`) |
| **11. Pairwise Witness Certs** | `PairwiseWitness` | `checkAllNatPairs` (`sound`/`complete`/`iff`/`mono`), `checkOneNatPair_sound`, `witness_count_of_check`, `witness_cert_valid_and_pairs_lift`, `ShiftedProj`/`mkVec`/`shiftedProjDot`/`checkAllShiftedProjPairs_sound` (`51` thms) | `<= {propext}` (`39` `[]`) |
| **12. Bug-Injection & Parity Certs** | `BugCert` | `disproof`/`buggy_not_safe`/`nonvacuous`, `ClauseResult`/`SlotSummary`, symmetric `TransSys` `ObsState` latches, `ParityRow`/`allParityMatch_iff` (`38` thms) | `[]` (`38/38` zero-axiom) |
| **13. Outward Rational Intervals** | `RatInterval` | Exact closed `QInterval`, `singleton`, `width`, `checkContains`/`checkSubset` (`iff`), sound outward `neg`/`add`/`sub`/`widenPad`/`hull` enclosures (`24` thms) | `<= {propext}` (`0` choice) |
| **14. Finite, Range & List Sums** | `FinSum` | `finSum`, `sumRange`, `listSum`, exhaustive 4-case `listLe`, congruence/additivity/scaling & pointwise/cardinality upper bounds (`finSum_le_mul_card`, `listSum_le_of_listLe`, `listSum_le_mul_len`) (`23` thms) | `<= {propext}` (`8` `[]`) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **438 / 438** public theorems depend strictly on `<= {propext}` (`227` zero-axiom, `211` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `Consensus` `30/30 []`, `WireJson` `39/51 []`, `PairwiseWitness` `39/51 []`, `BugCert` `38/38 []`, `FinSum` `8/23 []`).
- **Palomar 5/5 Replay (`lean/Challenge.lean` + `Single`):** **546** kernel checks (**438** public + **108** flagship restatements, `49 []` + `59 [propext]`) pass `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`.
- **14-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> LinAlg -> FinSum -> ... -> RatInterval`), `318,445 B`, SHA-256 `70b26e3c...`, verified via `build_amalgamation.py --check --verify-compile` and 3-repo `TemporaryDirectory()` `lake build` (`artifacts/downstream_compat_receipt.json`; older `v1.5.0` frontier repos defining local `add_*_eqv`/`mul_*_eqv`/`le_of_eqv_*`/`mul_pos`/`sq_nonneg` duplicates should drop local copies when migrating to `v2.0.0`).
- **Differential Vectors & ReplayBench:** `87` golden vectors (`+6` `v2.0.0` `ShiftedProj`/`RatQ`/`WireJson.Golden`, bit-exact via `scripts/verify_golden_vectors.py`); `15` ReplayBench tasks achieve **`88.16%`** LOC cut (`309` vs. `2,609` LOC; `Bench15`: `85.96%`).
- **Negative Controls & Suite:** `33/33` kernel refutations (`lean/neg/neg_01..33_*.lean`, `rc = 1`), `beta_audit = 0.0000%`, `PASS_PREPUBLISH_READY`, and `TC1–TC23` offline `pytest`.
- **96-Repo Hypergraph (`scripts/mine_constellation_canon.py`):** Law C4 (`>= 62` `SHIPPED_ZENODO`; live `96` admitted / `94` Lean-bearing, `2,104` files, `197,225` decls, `116,206` edges, `1,081` eq classes, `763` canon maps across all 14 pillars, `0` taint leaks) with out-of-repo SQLite FTS5.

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

## References

1. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, Lecture Notes in Computer Science, vol. 12699, pp. 625–635, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
2. National Institute of Standards and Technology (NIST). *Secure Hash Standard (SHS)*. Federal Information Processing Standards Publication FIPS 180-4, August 2015. DOI: `10.6028/NIST.FIPS.180-4`.
3. Samuel Leßmann, Simon Henniger, Gabriel Poesia, and Nada Amin. *Hashing Theorems Modulo Rewrites and Binder Permutation Enables Equivalence Search over 200k Mathlib Theorems*. arXiv preprint arXiv:2611.29603, 2026. https://arxiv.org/abs/2611.29603.
4. Russel Arbore, Alvin Cheung, and Max Willsey. *Equality Saturation as an Abstract Interpretation*. arXiv preprint arXiv:2612.00698, 2026. https://arxiv.org/abs/2612.00698.

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Research direction, architecture, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all Lean 4.37.0 theorems, negative controls, differential vectors, and independent multi-kernel replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
