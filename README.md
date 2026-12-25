<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v1.6.0: 12-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, ByteSec, AbstractEqSat, MemLayout, Consensus, WireJson, PairwiseWitness, BugCert, Offline Amalgamation, and Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v1.6.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25638756.svg)](https://doi.org/10.5281/zenodo.25638756) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**12-Pillar Pure-`Init` Lean 4.37.0 Shared Proof Canon (`ByteSec` + `AbstractEqSat` + `MemLayout` + `Consensus` + `WireJson [sha256Hex]` + `PairwiseWitness` + `BugCert`), Offline Single-File Amalgamation, Out-of-Repo SQLite FTS5 Proof Graph, and Binder-Modulo Proof Hypergraph.** Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872) (`v1.6.0` DOI [`10.5281/zenodo.25638756`](https://doi.org/10.5281/zenodo.25638756); prior `v1.5.0`: `25631974`).

## Architecture & Trust Boundary

`ConstellationCore` consolidates recurring Pure-`Init` proof infrastructure distilled across 83 `SHIPPED_ZENODO` repos (`81` Lean-bearing, `1,904` `.lean` files, `185,899` declarations) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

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
| **10. Wire & JSON Serialization** | `ConstellationCore.WireJson` | Big-endian `writeBE16/32/64` & `readBE16/32/64` round-trips/short-buffer `none`, `wireSliceBE32Valid_sound`, `hexDigit_injective`, `byteToHexChars_length`, `u32ToHexChars_length/allLowerHex`, `bytesToHexChars_length/append/allLowerHex`, `digest256ToHex`/`sha256Hex` (64-char lowercase + NIST `""`/`"abc"` proofs), `jBoolChars_injective`, `escapeJsonChars_noRawCrLf`, `jNatList_nil` (`33` thms) | `<= {propext}` (`23` `[]`, `10` `[propext]`) |
| **11. Pairwise Witness Certs** | `ConstellationCore.PairwiseWitness` | Strict upper-triangular `checkNatPairRow`/`checkAllNatPairs` (`sound`/`complete`/`iff`/`append_cons`/`sublist`/`mono`), paired `checkAllValid` (`length`/`sound`/`iff`/`append`), one-shot `checkWitnessCert`/`witness_valid_and_pairs_sound`/`witness_pairwise_lift`, shifted-Nat `dotShiftedInt_shift_identity`/`natPairBound_of_shifted_check`/`shiftedDot_bound_sound`/`shiftedDot_linear_lt_sound` (`35` thms) | `<= {propext}` (`27` `[]`, `8` `[propext]`) |
| **12. Bug-Injection & Parity Certs** | `ConstellationCore.BugCert` | Constructive `not_forall_of_counterexample`/`buggy_not_safe_of_bool`/`disproof_forall_bool`/`nonvacuous_separates`/`nonvacuous_of_witness_pair`, multi-clause `ClauseResult`/`clausePassed_eq_true_iff`/`allClausesPass_iff`/`firstFailCode_some_mem`/`firstFailCode_none_iff`/`SlotSummary`/`allSlotsPass_iff`, symmetric `Protocol.TransSys` `ObsState`/`obsInit`/`obsSys_buggy_refutes_safe_of_reach`/`obsSys_clean_and_buggy_separate`, differential `ParityRow`/`allParityMatch_iff`/`countParityMatches` (`35` thms) | `[]` (`35/35` zero-axiom) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **296 / 296** public theorems depend strictly on `<= {propext}` (`178` zero-axiom, `118` `[propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `Lean.ofReduceBool`**, **0 `grind`**; `Consensus`: `30/30` `[]`; `WireJson`: `23` `[]` + `10` `[propext]`; `PairwiseWitness`: `27` `[]` + `8` `[propext]`; `BugCert`: `35/35` `[]`).
- **Palomar 5/5 Multi-Kernel Replay (`lean/Challenge.lean` + `dist/ConstellationCoreSingle.lean`):** **368** kernel replay checks (**296** unique public theorems + **72** `Challenge.lean` flagship restatements, `6`/pillar) replay across **`lean-kernel-challenge`**, **`leanchecker-paranoid`**, **`nanoda_bin`**, **`con-leche`**, and **`con-ron`**.
- **12-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** Topologically stitched (`RatQ -> ... -> PairwiseWitness -> BugCert`), SHA-256 `aa3d18ed...`, verified via `scripts/build_amalgamation.py --check --verify-compile` and drop-in `TemporaryDirectory()` `lake build` across `undici-codecert`, `hazardcert-frontier`, and `openssh-codecert` (`artifacts/downstream_compat_receipt.json`).
- **Differential Refinement (`artifacts/golden_vectors.json`):** `65` golden vectors (`6` `BugCert` + `6` `PairwiseWitness` + `6` `WireJson` incl. `sha256Hex` + `6` `Consensus` + `6` `MemLayout` + `6` `AbstractEqSat` + `5` `ByteSec` + `24` core) verified bit-for-bit by `scripts/verify_golden_vectors.py`.
- **Replay Compression (`lean/ReplayBench/`):** `12` consumer proofs achieve **`88.57%`** LOC cut (`224` vs. `1,959` LOC, gate `>= 60%`; `Bench12_BugCert`: `84.56%`).
- **Negative Controls, Trust Boundary & Suite:** `23/23` kernel refutations (`lean/neg/neg_01..23_*.lean`, incl. `neg_21`–`neg_23` `BugCert` clause/parity/vacuous-separation refutations, `rc = 1`), `beta_audit = 0.0000%` (`PASS_BOUNDARY_WITHIN_BUDGET`), `PASS_PREPUBLISH_READY`, and `TC1–TC19` offline `pytest`.
- **83-Repo Hypergraph (`scripts/mine_constellation_canon.py`):** Enforces `Law C4` (`>= 62` `SHIPPED_ZENODO`; live `83` admitted / `81` Lean-bearing, `185,899` decls, `90,997` edges, `812` eq classes, `520` canon maps across all 12 pillars, `0` taint leaks) with out-of-repo SQLite FTS5 (`0` SQLite in git).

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
