<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v1.8.0: 13-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, ByteSec, AbstractEqSat, MemLayout, Consensus, WireJson, PairwiseWitness, BugCert, RatInterval, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v1.8.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**13-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`RatQ` `reduce`/`clip`/`isqrtNat`/`SublinearGrowth` + `ByteSec` + `AbstractEqSat` + `MemLayout` + `Consensus` + `WireJson` + `PairwiseWitness` + `BugCert` + `RatInterval`), Offline Amalgamation, SQLite FTS5 Graph, and Proof Hypergraph.** Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872) (`v1.8.0`: [`25642332`](https://doi.org/10.5281/zenodo.25642332); prior `v1.7.0`: [`25640207`](https://doi.org/10.5281/zenodo.25640207)).

## Architecture & Trust Boundary

`ConstellationCore` consolidates recurring Pure-`Init` proof infrastructure distilled across 91 `SHIPPED_ZENODO` repos (`89` Lean-bearing, `2,024` `.lean` files, `192,430` declarations) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Core Definitions & Certified Results | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `ConstellationCore.RatQ` | Division-free `RatQ`, `ofInt`/`ofNat`/`ofIntDen`/`mkQ`/`mkNorm`/`reduce` (`reduce_eqv`)/`half`/`clip` (`clip_eqv_self`)/`divPos` (`divPos_le_iff`)/`minQ`/`maxQ`, tail-recursive `[]` `isqrtNat` (`mono`/`sq_le`/`lt_succ_sq`), `SublinearGrowth` (`hConst`/`hSqrtInt`/`hLog2Int`), `le_trans`, `add_le_add`, `mul_le_mul`, `int_am_gm`, `ratq_am_gm` (`69` thms) | `<= {propext}` (`0` choice) |
| **2. Finite Linear Algebra** | `ConstellationCore.LinAlg` | `sumFin`, `sumFinRatQ`, `sumInt`, `vecAdd`, `vecScale`, `dotInt`, `normSqInt`, `matMul`, Lagrange identity, exact integer `cauchy_schwarz_int` (`17` thms) | `<= {propext}` (`0` choice) |
| **3. Certificate Combinators** | `ConstellationCore.CertComb` | `checkAll`, `checkAllPairs`, `checkAllDistinctPairs`, `checkAllZip` (`sound`/`iff`/`append`), zero-axiom Bool helpers, `witnessAllNonzero`, `checkMargin`, `checkAllMargins` (`18` thms) | `[]` / `[propext]` (`0` quot) |
| **4. Protocol & Finite-Info** | `ConstellationCore.Protocol` | `TransSys`, `Reachable` induction, `EpochMono` anti-rollback, finite pigeonhole `quorum_intersection`, Padé log bracket `log_tangent_sandwich`, `chiSqFin_nonneg` (`10` thms) | `[]` / `[propext]` (`0` choice) |
| **5. Crypto Primitives** | `ConstellationCore.CryptoPrim` | `addNoOverflowU32`/`U64`, `limbVal2_add` (`2^32`/`2^64`), executable Pure-`Init` SHA-256 (`compressBlock`, `sha256Bytes`) verified vs. NIST FIPS 180-4 (`""`, `"abc"`, 448-bit) (`11` thms) | `[]` / `[propext]` (`0` choice) |
| **6. Byte-Slice Security** | `ConstellationCore.ByteSec` | Raw `List Nat` ASCII bounds (`subwindow_safe`, `prefix_suffix_partition_safe`), CRLF sanitization (`headerSanitized_rejects_smuggling`), `confinedUnderRoot_sound`, `clTeExclusive_rejects_dual_framing` (`19` thms) | `[]` / `[propext]` (`0` quot) |
| **7. Abstract EqSat (`2612.00698`)** | `ConstellationCore.AbstractEqSat` | Constructive `Sign` lattice (`sign_join_comm`, `evalSign_sound`), `intAbs_triangle`, `weighted_young_cleared`, `schur_2x2_psd_cleared`, preorder `checkLeChain_sound` (`28` thms) | `[]` / `[propext]` (`0` quot) |
| **8. Systems Memory & Layout** | `ConstellationCore.MemLayout` | `isPow2Nat_sound`, overflow-free `alignPad` (`idempotent`/`mono`), `mulFitsBound` & `shape4dFitsBound_sound`, `blockDivisible_reconstruct`, `adjacent_aligned_spans_disjoint`, `mmapSubrangeSafe_sound` (`24` thms) | `[]` / `[propext]` (`0` quot) |
| **9. Distributed Consensus** | `ConstellationCore.Consensus` | Raft `VoteRecord`/`election_safety`/`quorumCheck_sound` (via `Protocol.quorum_intersection`), `LogValid`/`log_matching_prefix`, `LogPos`/`logUpToDate`, `commit_mono_no_rollback`, MVCC `RevPair`/`compactionAdmit`/`compaction_rejects_stale`, `LeaseState`/`lease_expired_after_ttl`, RBAC `KeyRange`/`rangeSubsumes_sound`/`range_empty_reject` (`30` thms) | `[]` (`30/30` zero-axiom) |
| **10. Wire & JSON Serialization** | `ConstellationCore.WireJson` | Big-endian `writeBE16/32/64` & `readBE16/32/64` round-trips/short-buffer `none`, `wireSliceBE32Valid_sound`, `hexDigit_injective`, `byteToHexChars_length`, `u32ToHexChars_length/allLowerHex`, `bytesToHexChars_length/append/allLowerHex`, `digest256ToHex`/`sha256Hex` (64-char lowercase + NIST `""`/`"abc"` proofs), `jBoolChars_injective`, `escapeJsonChars_noRawCrLf`, `boolJson`/`natListJson`/`jRow`/`renderJsonArray` (`37` thms) | `<= {propext}` (`26` `[]`, `11` `[propext]`) |
| **11. Pairwise Witness Certs** | `ConstellationCore.PairwiseWitness` | Strict upper-triangular `checkNatPairRow`/`checkAllNatPairs` (`sound`/`complete`/`iff`/`append_cons`/`sublist`/`mono`), `checkOneNatPair_sound`, `witnessCountOk`/`witness_count_of_check`, `checkAllPositiveNorm`/`witness_all_nonzero_of_check`, paired `checkAllValid` (`checkAllValid_mono`), one-shot `checkWitnessCert`/`witness_valid_all`/`witness_pairs_nat_ok`/`witness_cert_valid_and_pairs_lift`/`witness_pairwise_lift`, shifted-Nat `dotShiftedInt_shift_identity`/`shiftedDot_bound_sound`/`shiftedDot_linear_lt_sound` (`43` thms) | `<= {propext}` (`35` `[]`, `8` `[propext]`) |
| **12. Bug-Injection & Parity Certs** | `ConstellationCore.BugCert` | Constructive `disproof`/`buggy_not_safe`/`nonvacuous`/`not_forall_of_counterexample`/`nonvacuous_separates`, multi-clause `ClauseResult`/`allClausesPass_iff`/`firstFailCode_none_iff`/`SlotSummary`/`allSlotsPass_iff`, symmetric `Protocol.TransSys` `ObsState`/`obsSys_clean_and_buggy_separate`, differential `ParityRow`/`allParityMatch_iff`/`countParityMatches` (`38` thms) | `[]` (`38/38` zero-axiom) |
| **13. Outward Rational Intervals** | `ConstellationCore.RatInterval` | Exact closed `QInterval` (`lo ≤ hi`), `singleton`, `width`, `contains`/`subset`, decidable `checkContains`/`checkSubset` (`iff`), sound outward `neg`/`add`/`sub`/`widenPad`/`hull` enclosures, `subset_trans`, `contains_of_subset`, `width_nonneg` (`24` thms) | `<= {propext}` (`0` choice, `0` quot) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **368 / 368** public theorems depend strictly on `<= {propext}` (`200` zero-axiom, `168` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `RatQ.mkNorm`/`reduce`/`isqrtNat` defs & `8/8` `isqrt*` thms `[]`; `Consensus`: `30/30` `[]`; `WireJson`: `26` `[]` + `11` `[propext]`; `PairwiseWitness`: `35` `[]` + `8` `[propext]`; `BugCert`: `38/38` `[]`; `RatInterval`: `24/24` `[propext]`).
- **Palomar 5/5 Multi-Kernel Replay (`lean/Challenge.lean` + `dist/ConstellationCoreSingle.lean`):** **457** kernel replay checks (**368** unique public theorems + **89** `Challenge.lean` flagship restatements, `45` `[]` + `44` `[propext]`) replay across **`lean-kernel-challenge`**, **`leanchecker-paranoid`**, **`nanoda_bin`**, **`con-leche`**, and **`con-ron`**.
- **13-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> ... -> BugCert -> RatInterval`), `5,169` code LOC, SHA-256 `6c03d106...`, verified via `scripts/build_amalgamation.py --check --verify-compile` and drop-in `TemporaryDirectory()` `lake build` across 3 downstream repos (`artifacts/downstream_compat_receipt.json`).
- **Differential Refinement (`artifacts/golden_vectors.json`):** `75` golden vectors (`4` `v1.8.0` `RatQ` `reduce`/`half`/`clip`/`isqrtNat` + `6` `RatInterval` + `6` `BugCert` + `6` `PairwiseWitness` + `6` `WireJson` incl. `sha256Hex` + `6` `Consensus` + `6` `MemLayout` + `6` `AbstractEqSat` + `5` `ByteSec` + `24` core) verified bit-for-bit by `scripts/verify_golden_vectors.py`.
- **Replay Compression (`lean/ReplayBench/`):** `13` consumer proofs achieve **`88.45%`** LOC cut (`247` vs. `2,139` LOC, gate `>= 60%`; `Bench13_RatInterval`: `87.22%`).
- **Negative Controls, Trust Boundary & Suite:** `27/27` kernel refutations (`lean/neg/neg_01..27_*.lean`, incl. `neg_26`–`neg_27` `isqrtNat` overestimate & `RatQ.clip` out-of-bounds refutations, `rc = 1`), `beta_audit = 0.0000%` (`PASS_BOUNDARY_WITHIN_BUDGET`), `PASS_PREPUBLISH_READY`, and `TC1–TC21` offline `pytest`.
- **91-Repo Hypergraph (`scripts/mine_constellation_canon.py`):** Enforces `Law C4` (`>= 62` `SHIPPED_ZENODO`; live `91` admitted / `89` Lean-bearing, `2,024` files, `192,430` decls, `106,436` edges, `965` eq classes, `658` canon maps across all 13 pillars incl. `RatQ: 208`, `PairwiseWitness: 47`, `BugCert: 51`, `RatInterval: 9`, `0` taint leaks) with out-of-repo SQLite FTS5 (`0` SQLite in git).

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
