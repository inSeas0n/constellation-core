<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v2.9.0: 27-Pillar Pure-Init Lean 4.37.0 Six-Mission Shared Proof Canon, Offline Amalgamation & Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`camelcert-frontier`](https://doi.org/10.5281/zenodo.25647833) · [`purplecontrolcert-frontier`](https://doi.org/10.5281/zenodo.25647839) · [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v2.9.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**27-Pillar Pure-`Init` Lean 4.37.0 Six-Mission Shared Proof Canon (`RatQ`..`VeriTapFabric`, `VeriStepFabric`), Offline Amalgamation, C3/A Diffo Parity, SQLite FTS5 Graph & Proof Hypergraph.** Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872) (`v2.9.0` VeriStepFabric branch; `v2.8.0` `dadb4f7`; `v2.7.0` `045d251`; `v2.6.0` `04d6733`; `v2.5.0` `245db0d`; `main@d5a0b71`; minted `v2.0.0`: [`25647524`](https://doi.org/10.5281/zenodo.25647524)).

## Architecture & Trust Boundary

`ConstellationCore` consolidates Pure-`Init` proof infrastructure mined across 111 `SHIPPED_ZENODO` repos (`109` Lean-bearing, `2,328` `.lean` files, `211,511` decls) into one zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` package (`"lake_dir": "lean"`):

| Pillar | Module | Certified Results (Pure-`Init` Lean 4.37.0) | Axioms |
| :--- | :--- | :--- | :--- |
| **1. Ordered Rationals** | `RatQ` | `RatQ` ring-hom, `mkNorm`/`reduce`/`half`/`clip`/`divPos`, `[]` `isqrtNat`, `eValue_convex_avg_le`, `cbf_discrete_margin_preserve` (`110` thms) | `<= {propext}` (`13` `[]`) |
| **2. Finite Linear Algebra** | `LinAlg` | `sumFin`, `sumFinRatQ`, `vecAdd`/`vecScale`/`dotInt`/`normSqInt`/`matMul`, Lagrange identity, `cauchy_schwarz_int` (`20` thms) | `<= {propext}` (`1` `[]`) |
| **3. Cert Combinators** | `CertComb` | `checkAll`/`Pairs`/`DistinctPairs`/`Zip`, `containsNat`, `witnessAllNonzero`, `checkMargin` (`22` thms) | `<= {propext}` (`21` `[]`) |
| **4. Protocol & Info** | `Protocol` | `TransSys`, `Reachable`, `EpochMono`, `quorum_intersection`, `log_tangent_sandwich`, `chiSqFin_nonneg` (`10` thms) | `<= {propext}` (`7` `[]`) |
| **5. Crypto Primitives** | `CryptoPrim` | `addNoOverflowU32/64`, `limbVal2_add`, NIST FIPS 180-4 SHA-256 & `nist448States0/1` 58-repo debt cure (`21` thms) | `<= {propext}` (`13` `[]`) |
| **6. Byte-Slice Security** | `ByteSec` | `subwindow_safe`, CRLF `headerSanitized_rejects_smuggling`, `confinedUnderRoot_sound`, `clTeExclusive`, `asciiLowerByte` (`29` thms) | `<= {propext}` (`25` `[]`) |
| **7. Abstract EqSat** | `AbstractEqSat` | `Sign` lattice (`2612.00698`), `intAbs_triangle`, `weighted_young_cleared`, `schur_2x2_psd_cleared`, `checkLeChain_sound` (`28` thms) | `<= {propext}` (`5` `[]`) |
| **8. Memory & Layout** | `MemLayout` | `isPow2Nat_sound`, `alignPad`, `shape4dFitsBound_sound`, `blockDivisible_reconstruct`, `mmapSubrangeSafe_sound` (`24` thms) | `<= {propext}` (`6` `[]`) |
| **9. Consensus** | `Consensus` | Raft `election_safety`/`log_matching_prefix`/`commit_mono_no_rollback`, MVCC `compaction_rejects_stale`, `LeaseState`, RBAC (`30` thms) | `[]` (`30/30`) |
| **10. Wire & JSON** | `WireJson` | `write/readBE16/32/64`, `sha256Hex`, `escapeJsonChars_noRawCrLf`, `WireJson.Golden` (`jRat`/`renderGoldenJson`/`buildJson`) (`107` thms) | `<= {propext}` (`72` `[]`) |
| **11. Pairwise Witness** | `PairwiseWitness` | `checkAllNatPairs`, `witness_cert_valid_and_pairs_lift`, `ShiftedProj`, `normSq` nonneg & zero iff (`59` thms) | `<= {propext}` (`42` `[]`) |
| **12. BugCert & Parity** | `BugCert` | `disproof`/`buggy_not_safe`/`nonvacuous`, `ObsState` latches, `ParityRow`, `AntiGoodhartDualTcbSpec` (`43` thms) | `[]` (`43/43`) |
| **13. Rational Intervals** | `RatInterval` | Exact `QInterval`, `width`, `checkContains`/`checkSubset`, sound outward `neg`/`add`/`sub`/`widenPad`/`hull` (`24` thms) | `<= {propext}` (`0` choice) |
| **14. Finite & List Sums** | `FinSum` | `finSum`, `sumRange`, `listSum`, 4-case `listLe`, `finSum_le_mul_card`, `listSum_le_mul_len` (`23` thms) | `<= {propext}` (`8` `[]`) |
| **15. Capability Flow** | `CapFlow` | `Taint` × `ReaderMask` join-semilattice (`2503.18813`), `PcMode`, `policyAllows_monotone_join`, `StrictPcTraceInv` (`30` thms) | `[]` (`30/30`) |
| **16. Pinned Registry** | `PinnedRegistry` | Domain-general `PinnedEntry` (`2503.23278`), `checkEntryPin_certifies_hex`, `dispatchPinned` anti-shadowing (`17` thms) | `<= {propext}` (`8` `[]`) |
| **17. Galois & E-Process** | `GaloisControl` | `Fin n` `galois_adjunction`, `surface_partition_eq`, `ville_threshold_sound`, `ppvDen_strict_decrease_of_tnr_lift` (`24` thms) | `<= {propext}` (`7` `[]`) |
| **18. Fenchel Dual** | `FenchelDual` | Integer `fenchel_sq_ineq`, `fenchel_dual_list_cert_sound`, `cauchy_schwarz_sq`, `UInt16` XOR/bitplane, `step8_improvement_of_mod8_eq` (`33` thms) | `<= {propext}` (`8` `[]`) |
| **19. Biome Calculus** | `BiomeCalculus` | Decision Spine v12 `BM-1..10`: Janzen–Connell contraction, elite clamp, detritivore quarantine, canopy cascade, `4E(1-E) <= 1`, Panarchy, Ecotone (`19` thms) | `<= {propext}` (`2` `[]`) |
| **20. Pedagogy DSR** | `PedagogyDSR` | Exact FSRS-5/6/7 retrievability decay, recall spacing bonus, post-lapse clamp `min(S, S_raw) <= S`, BKT strict lift, prerequisite unlock & CLT (`18` thms) | `<= {propext}` (`1` `[]`) |
| **21. OS Kernel** | `OSKernel` | Linux EEVDF exact weighted-lag conservation `sum w_i(M - W v_i) = 0`, constructive starvation-freedom, deadline optimality & Landlock LSM monotonicity (`20` thms) | `<= {propext}` (`4` `[]`) |
| **22. Decentralized CRDT** | `DecentralizedCRDT` | `GCounter`/`LWWReg` SEC convergence, Fugue concurrent-block non-interleaving (`arXiv:1608.03960`), Bullshark `3f+1` honest quorum commit (`arXiv:2201.05677`) (`20` thms) | `<= {propext}` (`8` `[]`) |
| **23. PQ Threshold** | `PQThreshold` | Integer `vecInfNorm`, `T`-of-`N` lattice linearity, active-adversary commit/abort gate (`arXiv:2608.26792`), FSwA `2B` rewinding extraction (`arXiv:2607.05831`) (`15` thms) | `<= {propext}` (`3` `[]`) |
| **24. Trusted Closure** | `TrustedClosure` | Palomar Kernel #6: `stmtClosure_ignores_proof_body`, `countSmuggled_zero_iff_all_trusted`, `hoistDeclToTier1_le_countSmuggled`, dual `betaKernel`/`betaLoc`, `evalQedLeafGate_sound` (`22` thms) | `<= {propext}` (`12` `[]`) |
| **25. ProofMesh** | `ProofMesh` | Six-pillar synthesis: `sandboxAdmit_sound`, `verifyPqCredential_sound`, `mergeIds_comm_mem`, `admitCrdtBlock_sound`, `proofMesh_end_to_end_verified_learning_sound` (`23` thms) | `<= {propext}` (`16` `[]`) |
| **26. VeriTapFabric** | `VeriTapFabric` | Six-Pillar Synthesis: seL4 caps (`2611.38113`), TAP/KiroLean SOP (`2612.19882`), RFC 10024/10042 Hybrid KEM, Mysticeti-C (`2310.14821`), Repro Builds, SocraticRepair (`30` thms) | `<= {propext}` (`25` `[]`) |
| **27. VeriStepFabric** | `VeriStepFabric` | Six-Pillar Synthesis: eBPF `tnum_step` & 5-domain (`2611.23584`), LaTSEC (`2611.30063`), FROST (`RFC 9591`), TreeKEM (`RFC 9420`), RFC 6962 Merkle, MerLean (`2602.16554`), Socratic (`36` thms) | `<= {propext}` (`26` `[]`) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **857/857** public theorems <= `{propext}` (`436 []`, `421 [propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `grind`**; `Consensus` `30/30`, `BugCert` `43/43`, `CapFlow` `30/30` `[]`).
- **Palomar 5/5 + Kernel #6 (`lean/Challenge.lean`):** **246** flagship pins (`102 []`, `144 [propext]`) pass `5/5` Palomar kernels + `#trusted_closure` (`0` smuggled).
- **27-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** Standalone verified via `build_amalgamation.py --check --verify-compile`.
- **Diffo C3/A Parity & ReplayBench:** `171` golden vectors (`r = 1.0`, `0` mismatches, `27` pillars); `18` ReplayBench tasks achieve **`87.99%`** LOC cut (`359` vs. `2,989` LOC).
- **Negative Controls & Suite:** `77/77` kernel refutations (`lean/neg/neg_01..77_*.lean`, `rc = 1`), `C3/A` (`0/0` `ESC-01..13`), `beta_audit = 0.0000%`, offline `pytest`.
- **111-Repo Hypergraph (`scripts/mine_constellation_canon.py`):** Law C4 (`>= 62` `SHIPPED_ZENODO`; `111` admitted / `109` Lean, `2,328` files, `211,511` decls, `144,821` edges, `1,325` eq classes, `938` canon maps, `0` taint), out-of-repo SQLite FTS5.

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
