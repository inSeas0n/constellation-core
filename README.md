<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v2.2.0: 17-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, CapFlow, PinnedRegistry, GaloisControl, FinSum, ByteSec, AbstractEqSat, MemLayout, Consensus, WireJson, PairwiseWitness, BugCert, RatInterval, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`camelcert-frontier`](https://doi.org/10.5281/zenodo.25647833) · [`purplecontrolcert-frontier`](https://doi.org/10.5281/zenodo.25647839) · [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v2.2.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**17-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`RatQ`, `LinAlg`, `FinSum`, `CertComb`, `Protocol`, `CryptoPrim`, `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`, `WireJson`, `PairwiseWitness`, `BugCert`, `RatInterval`, `CapFlow`, `PinnedRegistry`, `GaloisControl`), Offline Amalgamation, SQLite FTS5 Graph & Proof Hypergraph.** Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872) (`v2.2.0` pre-mint branch; prior `v2.1.0` tag `30e1240`; minted `v2.0.0`: [`25647524`](https://doi.org/10.5281/zenodo.25647524)).

## Architecture & Trust Boundary

`ConstellationCore` consolidates Pure-`Init` proof infrastructure mined across 111 `SHIPPED_ZENODO` repos (`109` Lean-bearing, `2,328` `.lean` files, `211,511` decls) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `RatQ` | `RatQ`, `mkNorm`/`reduce`/`half`/`clip`/`divPos`, `[]` `isqrtNat`, `SublinearGrowth`, `equiv` ring-hom (`add_assoc_eqv`/`mul_add_eqv`/`mul_zero_eqv`/`zero_mul_eqv`/`mul_eqv_mul`/`le_of_eqv_left`/`mul_pos`/`mul_lt_mul_of_pos_{right,left}` + monotonicity & cancellation), `eValue_convex_avg_le`, `cbf_discrete_margin_preserve` (`104` thms) | `<= {propext}` (`13` `[]`) |
| **2. Finite Linear Algebra** | `LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange identity, exact `cauchy_schwarz_int` (`17` thms) | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `checkAllZip`, zero-axiom Bool helpers, `witnessAllNonzero`, `checkMargin` (`18` thms) | `[]` / `[propext]` (`17` `[]`) |
| **4. Protocol & Finite-Info** | `Protocol` | `TransSys`, `Reachable` induction, `EpochMono`, finite pigeonhole `quorum_intersection`, Padé `log_tangent_sandwich`, `chiSqFin_nonneg` (`10` thms) | `[]` / `[propext]` (`7` `[]`) |
| **5. Crypto Primitives** | `CryptoPrim` | `addNoOverflowU32`/`U64`, `limbVal2_add`, Pure-`Init` SHA-256 (`padSha256`/`padSha256_len_mod_64`, `compressBlock`, `sha256Bytes`) vs. NIST FIPS 180-4 (`14` thms) | `[]` / `[propext]` (`6` `[]`) |
| **6. Byte-Slice Security** | `ByteSec` | ASCII bounds (`subwindow_safe`, `prefix_suffix_partition_safe`), CRLF `headerSanitized_rejects_smuggling`, `confinedUnderRoot_sound`, `clTeExclusive`, plus 36-repo `asciiLowerByte`/`asciiBytesEqIgnoreCase` (`29` thms) | `[]` / `[propext]` (`25` `[]`) |
| **7. Abstract EqSat (`2612.00698`)** | `AbstractEqSat` | Constructive `Sign` lattice (`sign_join_comm`, `evalSign_sound`), `intAbs_triangle`, `weighted_young_cleared`, `schur_2x2_psd_cleared`, `checkLeChain_sound` (`28` thms) | `[]` / `[propext]` (`5` `[]`) |
| **8. Systems Memory & Layout** | `MemLayout` | `isPow2Nat_sound`, `alignPad` (`idempotent`/`mono`), `shape4dFitsBound_sound`, `blockDivisible_reconstruct`, `adjacent_aligned_spans_disjoint`, `mmapSubrangeSafe_sound` (`24` thms) | `[]` / `[propext]` (`6` `[]`) |
| **9. Distributed Consensus** | `Consensus` | Raft `election_safety`/`quorumCheck_sound`, `log_matching_prefix`, `logUpToDate`, `commit_mono_no_rollback`, MVCC `compaction_rejects_stale`, `LeaseState`, RBAC `rangeSubsumes_sound` (`30` thms) | `[]` (`30/30` zero-axiom) |
| **10. Wire & JSON Serialization** | `WireJson` | `writeBE16/32/64` & `readBE16/32/64`, `hexDigit_injective`, `sha256Hex`, `escapeJsonChars_noRawCrLf`, `jRow`, scoped `WireJson.Golden` (`GoldenVector`, `mkRow`, `jsonIntList`, `jsonEscape`, `buildGoldenJson`, `buildGoldenRowsChars_noRawCrLf`, `checkJsonSafeBytes_sound`, `jRat`/`jRatChars`/`jRatPair` exact base-10 roundtrip & injectivity) (`65` thms) | `<= {propext}` (`43` `[]`) |
| **11. Pairwise Witness Certs** | `PairwiseWitness` | `checkAllNatPairs`, `checkOneNatPair_sound`, `witness_count_of_check`, `witness_cert_valid_and_pairs_lift`, `ShiftedProj`/`mkVec`/`shiftedProjDot`/`checkAllShiftedProjPairs_sound`, `normSq` (`normSq_nonneg`, `normSq_eq_zero_iff`, `shiftedProjNormSq_eq_normSq`) (`59` thms) | `<= {propext}` (`42` `[]`) |
| **12. Bug-Injection & Parity Certs** | `BugCert` | `disproof`/`buggy_not_safe`/`nonvacuous`, `ClauseResult`/`SlotSummary`, symmetric `TransSys` `ObsState` latches, `ParityRow`/`allParityMatch_iff` (`38` thms) | `[]` (`38/38` zero-axiom) |
| **13. Outward Rational Intervals** | `RatInterval` | Exact closed `QInterval`, `singleton`, `width`, `checkContains`/`checkSubset` (`iff`), sound outward `neg`/`add`/`sub`/`widenPad`/`hull` enclosures (`24` thms) | `<= {propext}` (`0` choice) |
| **14. Finite, Range & List Sums** | `FinSum` | `finSum`, `sumRange`, `listSum`, exhaustive 4-case `listLe`, congruence/additivity/scaling & pointwise/cardinality upper bounds (`finSum_le_mul_card`, `listSum_le_of_listLe`, `listSum_le_mul_len`) (`23` thms) | `<= {propext}` (`8` `[]`) |
| **15. Capability Flow (`2503.18813`)** | `CapFlow` | `Taint` × arbitrary-width `ReaderMask` join-semilattice (`capJoin`, semantic `readerSubset`), match-only `PcMode` (`modeCap`/`branchPc`/`catchPc`), `policyAllows_monotone_join`, and two-phase `StrictPcTraceInv` noninterference (`30` thms) | `[]` (`30/30` zero-axiom) |
| **16. Pinned Registry (`2503.23278`)** | `PinnedRegistry` | Domain-general `PinnedEntry` (`scopeId`, `entryId`, NIST SHA-256 pin + `ByteSec` hygiene), `checkEntryPin_certifies_hex`, `registryNoShadowing`, and `dispatchPinned_immune_to_other_scope_shadowing` (`17` thms) | `<= {propext}` (`8` `[]`) |
| **17. Galois & E-Process Control** | `GaloisControl` | Arbitrary `Fin n` Galois adjunction (`galois_adjunction`, closure `γ ∘ α`), `FinSum` `surface_partition_eq`, `List RatQ` e-process supermartingale & `ville_threshold_sound`, and `ppvDen_strict_decrease_of_tnr_lift` (`24` thms) | `<= {propext}` (`7` `[]`) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **554 / 554** public theorems depend strictly on `<= {propext}` (`286` zero-axiom `[]`, `268` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `Consensus` `30/30 []`, `BugCert` `38/38 []`, `CapFlow` `30/30 []`, `WireJson` `43/65 []`, `PairwiseWitness` `42/59 []`, `ByteSec` `25/29 []`).
- **Palomar 5/5 Replay (`lean/Challenge.lean` + `Single`):** **717** kernel checks (**554** public + **163** flagship restatements, `66 []` + `97 [propext]`) pass `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`.
- **17-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> ... -> RatInterval -> CapFlow -> PinnedRegistry -> GaloisControl`), `397,824 B`, SHA-256 `16443bff...`, verified via `build_amalgamation.py --check --verify-compile` and **5-repo** `TemporaryDirectory()` `lake build` (`artifacts/downstream_compat_receipt.json`, incl. `camelcert-frontier` & `purplecontrolcert-frontier`).
- **Differential Vectors & ReplayBench:** `109` golden vectors (`+6` `v2.2.0` `jRat`/`normSq`/`RatQ` monotonicity, bit-exact via `scripts/verify_golden_vectors.py`); `18` ReplayBench tasks achieve **`87.99%`** LOC cut (`359` vs. `2,988` LOC).
- **Negative Controls & Suite:** `47/47` kernel refutations (`lean/neg/neg_01..47_*.lean`, `rc = 1`), `beta_audit = 0.0000%`, `PASS_PREPUBLISH_READY`, and `TC1–TC25` offline `pytest`.
- **111-Repo Hypergraph (`scripts/mine_constellation_canon.py`):** Law C4 (`>= 62` `SHIPPED_ZENODO`; live `111` admitted / `109` Lean-bearing, `2,328` files, `211,511` decls, `144,821` edges, `1,325` eq classes, `938` canon maps across `17` pillars, `0` taint leaks) with out-of-repo SQLite FTS5.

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
5. Edoardo Debenedetti, Ilia Shumailov, Tianqi Fan, Jamie Hayes, Nicholas Carlini, Daniel Fabian, Christoph Kern, Chongyang Shi, Andreas Terzis, and Florian Tramèr. *Defeating Prompt Injections by Design*. 2026 IEEE Conference on Secure and Trustworthy Machine Learning (SaTML), pp. 587–618, 2026. DOI: `10.1109/satml68715.2026.00040` (preprint `arXiv:2503.18813`).
6. Xinyi Hou, Yanjie Zhao, Shenao Wang, and Haoyu Wang. *Model Context Protocol (MCP): Landscape, Security Threats, and Future Research Directions*. ACM Transactions on Software Engineering and Methodology (TOSEM), pp. 1–37, 2026. DOI: `10.1145/3796519` (preprint `arXiv:2503.23278`).

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Research direction, architecture, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all Lean 4.37.0 theorems, negative controls, differential vectors, and independent multi-kernel replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
