<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v3.2.0: 48-Pillar Pure-Init Lean 4.37.0 Total Super-Unification Shared Proof Canon, Offline Amalgamation & Proof Hypergraph" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`camelcert-frontier`](https://doi.org/10.5281/zenodo.25647833) · [`purplecontrolcert-frontier`](https://doi.org/10.5281/zenodo.25647839) · [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v3.2.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448872.svg)](https://doi.org/10.5281/zenodo.25448872) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**48-Pillar Pure-`Init` Lean 4.37.0 Total Super-Unification Shared Proof Canon (`RatQ`..`ProofChainRSI`, `Wave87Canon`..`GrandSynthesis`, `ByteProofVM`, `CertKernelMPC`), Offline Amalgamation, C3/A Diffo Parity, SQLite FTS5 Graph & Proof Hypergraph.** Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872) (`v3.2.0` Total Super-Unification branch from `main@22b9658`; minted `v2.0.0`: [`25647524`](https://doi.org/10.5281/zenodo.25647524)).

## Architecture & Trust Boundary

`ConstellationCore v3.2.0` unifies Pure-`Init` proof infrastructure across **48** zero-Mathlib, zero-`Classical.choice` Lean `4.37.0` pillars (`"lake_dir": "lean"`), converging all 28 `main` pillars, all 18 Wave 87–91 stranded branch pillars, `ByteProofVM`, and Pillar 48 `CertKernelMPC`:

| Pillars | Modules | Certified Scope (Pure-`Init` Lean 4.37.0) | Theorems (`[]` / `[propext]`) |
| :--- | :--- | :--- | :--- |
| **1–6** | `RatQ`, `LinAlg`, `FinSum`, `CertComb`, `Protocol`, `CryptoPrim` | Ordered rationals (`isqrtNat`, e-values, CBF), finite linear algebra (Lagrange/Cauchy-Schwarz), sums, cert combinators, quorum/Padé log, FIPS 180-4 SHA-256 + NIST-448 debt cure | `206` (`63` / `143`) |
| **7–12** | `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`, `WireJson`, `PairwiseWitness` | CRLF/path confinement, `Sign` eqsat (`2612.00698`), power-of-2/mmap layout, Raft/MVCC/Lease, BE16/32/64 & `WireJson.Golden`, `ShiftedProj` & pairwise witness lifting | `277` (`180` / `97`) |
| **13–18** | `BugCert`, `RatInterval`, `CapFlow`, `PinnedRegistry`, `GaloisControl`, `FenchelDual` | Non-vacuous bug disproofs & `AntiGoodhartDualTcbSpec`, exact `QInterval`, CaMeL `Taint`×`ReaderMask` (`2503.18813`), SHA-256 pinned dispatch (`2503.23278`), Galois/Ville, integer Fenchel dual & `UInt16` XOR | `171` (`96` / `75`) |
| **19–24** | `BiomeCalculus`, `PedagogyDSR`, `OSKernel`, `DecentralizedCRDT`, `PQThreshold`, `TrustedClosure` | Decision Spine v12 `BM-1..10`, FSRS/BKT/CLT, Linux EEVDF & Landlock LSM, Fugue/Bullshark CRDT/BFT, PQ threshold & FSwA rewinding, Palomar Kernel #6 `#trusted_closure` | `114` (`30` / `84`) |
| **25–28** | `ProofMesh`, `VeriTapFabric`, `VeriStepFabric`, `ProofChainRSI` | Sandbox/PQ/CRDT mesh, seL4/TAP/RFC 10024/Mysticeti-C, eBPF `tnum_step`/LaTSEC/FROST/TreeKEM/MerLean, TideSand/KoalaBear GKR/Signal PCS/Rekor/PESCO-RSI | `127` (`103` / `24`) |
| **29–36** | `Wave87Canon`, `VeriEpoch`, `VeriStack`, `ProofLedger`, `CertiTreeOS`, `CoopProof`, `KeyTileFabric`, `FoldWasmProof` | Wave 87–90 Grand Canon: VeriFence STL, LaTSEC, C2SP/RLVR epochs, SPQR proof ledger, `tnum` tree OS, Sybil-resistant coop proof market, KeyHive/Rekor tiles, Wasm/Nova folding & Simplex BFT | `322` (`189` / `133`) |
| **37–42** | `PeerLeadV2`, `PeerLeadFabric`, `GrandUnification`, `WasmQuorumCert`, `DecompVault`, `ResiliCompress` | Liquid/i-confluent PeerLead & CA3 echo gates, Grand Unification 6-pillar bundle, WASI/SLH-DSA Wasm quorum, TUF DecompVault, ABFT NTT ResiliCompress | `201` (`155` / `46`) |
| **43–47** | `VeriRefine`, `VeriContinuum`, `CrossPillarFibration`, `GrandSynthesis`, `ByteProofVM` | Alive2/ML-DSA VeriRefine, GRS/MCTS VeriContinuum, CrossPillarFibration fiber soundness, GrandSynthesis 6-mission gate, ByteProofVM Wasm/FO-AEAD/bisect/Farkas | `180` (`106` / `74`) |
| **48** | `CertKernelMPC` | seL4 CDT + Linux `memfd` `F_ADD_SEALS`, constructive $M_{61}$ Lucas primality, SPDZ $(n-1)$-privacy/Beaver/MAC, FormalEcon VCG + Bond-Slashing Escrow, Lean World Models + Ville E-value, TheoremGraph CEX mastery, QED_LEAF Advisor Non-Interference & M01–M10 disproofs | `66` (`38` / `28`) |

## Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **1,664/1,664** public theorems strictly <= `{propext}` (`960 []`, `704 [propext]`, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `partial`/`unsafe`/`@[extern]`**, **0 `grind`**).
- **Palomar 7/7 Seal (`lean/Challenge.lean`):** **399** flagship pins (`179 []`, `220 [propext]`) pass all **7/7** independent checks: `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, Kernel #6 `#trusted_closure` (`smuggled == 0`), and `qed-leaf-exec-boundary` (`PASS_QED_LEAF`).
- **48-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** `1,672,600 B` (SHA-256 `40c5ae8f423f4d69c9f0326df29f7afb86d3381c1f4c6f8d89889d58e1bb8007`), drift-guarded and standalone compiled with `0` warnings via `build_amalgamation.py --check --verify-compile`.
- **Diffo C3/A Parity & ReplayBench:** **411** bit-exact golden vectors across 55 families (`r = 1.0`, `0` mismatches); `18` ReplayBench tasks achieve **`87.99%`** LOC cut (`359` vs. `2,989` LOC).
- **Negative Controls & Compression Debt:** **124/124** genuine Lean kernel refutations (`lean/neg/neg_01..124_*.lean`, `rc = 1`), `arXiv:2612.04372` compression debt strictly reduced (`-38.05%` unfactored MDL, $\delta < 0$), `100%` LF (`0` CR bytes), offline `pytest` & `ruff`.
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
uv run python -m pytest tests/ -v -p no:cacheprovider
uv run ruff check --no-cache scripts tests
```

## References

1. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, LNCS 12699, pp. 625–635, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
2. NIST. *Secure Hash Standard (SHS)*. FIPS 180-4, August 2015. DOI: `10.6028/NIST.FIPS.180-4`.
3. Samuel Leßmann, Simon Henniger, Gabriel Poesia, and Nada Amin. *Hashing Theorems Modulo Rewrites and Binder Permutation Enables Equivalence Search over 200k Mathlib Theorems*. arXiv:2611.29603, 2026.
4. Russel Arbore, Alvin Cheung, and Max Willsey. *Equality Saturation as an Abstract Interpretation*. arXiv:2612.00698, 2026.
5. Edoardo Debenedetti et al. *Defeating Prompt Injections by Design*. 2026 IEEE SaTML, pp. 587–618, 2026. DOI: `10.1109/satml68715.2026.00040` (`arXiv:2503.18813`).
6. Xinyi Hou, Yanjie Zhao, Shenao Wang, and Haoyu Wang. *Model Context Protocol (MCP): Landscape, Security Threats, and Future Research Directions*. ACM TOSEM, 2026. DOI: `10.1145/3796519` (`arXiv:2503.23278`).

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Research direction, architecture, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all Lean 4.37.0 theorems, negative controls, differential vectors, and independent multi-kernel replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
