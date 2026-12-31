<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="ConstellationCore v4.3.0: 55-Pillar Single-Canon Pure-Init Lean 4.37.0 Shared Proof Canon" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`camelcert-frontier`](https://doi.org/10.5281/zenodo.25647833) · [`purplecontrolcert-frontier`](https://doi.org/10.5281/zenodo.25647839) · [`libcrux-codecert`](https://github.com/inSeas0n/libcrux-codecert) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# ConstellationCore (`v4.3.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25817801.svg)](https://doi.org/10.5281/zenodo.25817801) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**55-Pillar Pure-`Init` Lean 4.37.0 Single-Canon `main` Shared Proof Canon (`RatQ`..`CertifiedSparseKvSkip`), Offline Amalgamation, C3/A Diffo Parity (469 Vectors), SQLite FTS5 Graph & Palomar 7/7+8/8 Seal.** Version `v4.3.0` DOI [`10.5281/zenodo.25817801`](https://doi.org/10.5281/zenodo.25817801) (Concept: [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872); prior `v2.0.0`: [`25647524`](https://doi.org/10.5281/zenodo.25647524)).

## Architecture & 55-Pillar Canon (`0` Mathlib, `0` `Classical.choice`, `0` `Quot.sound`)

`ConstellationCore v4.3.0` converges all **55** Pure-`Init` Lean `4.37.0` proof pillars into one zero-Mathlib, zero-`Classical.choice` library (`"lake_dir": "lean"`):

| # | Pillar Module | Scope & Highlight Certified Results (Pure-`Init` Lean 4.37.0) | Thms (`[]`) |
| :--- | :--- | :--- | :--- |
| 1–6 | `RatQ`, `LinAlg`, `FinSum`, `CertComb`, `Protocol`, `CryptoPrim` | Ordered rationals (`isqrtNat`, `eValue`, CBF), Lagrange/Cauchy-Schwarz, `finSum`/`listSum`, cert combinators, `TransSys`/quorum/Padé log, FIPS 180-4 SHA-256 & NIST-448 debt cure | `206` (`63`) |
| 7–14 | `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`, `WireJson`, `PairwiseWitness`, `BugCert`, `RatInterval` | CRLF/path confinement, `Sign` EqSat (`2612.00698`), `alignPad`/mmap, Raft/MVCC (`30/30 []`), BE/hex/`WireJson.Golden`, `ShiftedProj`, `BugCert` (`43/43 []`), `QInterval` | `344` (`223`) |
| 15–18 | `CapFlow`, `PinnedRegistry`, `GaloisControl`, `FenchelDual` | CaMeL capability lattice (`30/30 []`, `2503.18813`), SHA-256 scoped MCP pinning (`2503.23278`), `Fin n` Galois/e-process, integer Fenchel dual & `UInt16` bitplanes | `104` (`53`) |
| 19–24 | `BiomeCalculus`, `PedagogyDSR`, `OSKernel`, `DecentralizedCRDT`, `PQThreshold`, `TrustedClosure` | Decision Spine `BM-1..10`, FSRS/BKT/CLT, Linux EEVDF & Landlock, CRDT/Fugue/Bullshark (`1608.03960`, `2201.05677`), PQ threshold/FSwA, Palomar Kernel `#6` (`#trusted_closure`) | `114` (`30`) |
| 25–28 | `ProofMesh`, `VeriTapFabric`, `VeriStepFabric`, `ProofChainRSI` | Six-pillar meshes: seL4 caps, TAP/KiroLean, RFC 10024/10042 KEM, Mysticeti-C, eBPF `tnum_step`, LaTSEC, FROST, TreeKEM, TideSand, KoalaBear GKR, Signal PCS, Rekor, PESCO-RSI | `127` (`103`) |
| 29–35 | `Wave87Canon`, `VeriStack`, `VeriEpoch`, `ProofLedger`, `CertiTreeOS`, `CoopProof`, `KeyTileFabric` | VeriFence, ARM CCA/TDX realms, WASI caps, `QED_LEAF` Eq. (1) (`2612.17783`), SPQR PQ-KEM, eBPF `tnum`+MLS TreeKEM, cooperative VRF audit market, Keyhive/Rekor v2 tiles | `282` (`171`) |
| 36–42 | `PeerLeadFabric`, `PeerLeadV2`, `WasmQuorumCert`, `VeriContinuum`, `VeriRefine`, `FoldWasmProof`, `ResiliCompress` | Dynamic peer leadership & CA-3 surplus, Wasm 2.0 bounds & SLH-DSA quorum, Continual-MCTS & GRS codes, Alive2/CHERI/ML-DSA refinement, Nova Relaxed-R1CS & Simplex, NTT/ABFT | `262` (`193`) |
| 43–47 | `DecompVault`, `CrossPillarFibration`, `GrandSynthesis`, `GrandUnification`, `VeriWorldControl` | ABI/Path-ORAM/TUF/KST outer fringe, fibration transport, 36-pillar grand synthesis (`21/21 []`), six-mission unification, PQ-PCS chunked healing & CLS-RSI world-model tutor | `161` (`108`) |
| **48–49** | **`ByteProofVM`, `CertKernelMPC`** | **Validated bytecode VM + FO-AEAD + Farkas certificates; seL4 CDT + Linux `memfd_seal` + SPDZ `M_61` Beaver/MAC + VCG Clarke-Pivot + `QED_LEAF` advisor non-interference** | **`113` (`47`)** |
| 50–52 | `CoopPoolReciprocity`, `UniversalSixPillarBridge`, `RealCodeCvePedagogy` | Sybil-proof proof-pool reciprocity & Eq. (1) release gate; CometBFT `3f<n` quorum + RFC 6962 `0x00`/`0x01` Merkle + anti-peek pedagogy; promoted real-code CVE outer-fringe & split-conformal curriculum | `99` (`66`) |
| 53 | `ProofCarryingExecKernel` | Coupled 6-pillar Proof-Carrying Execution Kernel: `memfd` `0xF` + Landlock Triple-Jail, executable `F_{2^255-19}` RFC 8032 Ed25519 base point `B`, real `CryptoPrim.sha256` RFC 6962 Merkle proofs, 8-opcode fuel-bounded bytecode VM, C2SP TLog, integer FSRS, ZPD teaching, Palomar `8/8` (`k8=0`) & 6/6 ablation disproofs | `67` (`53`) |
| 54 | `ProofCarryingPqcAttest` | NIST FIPS 203 (`ML-KEM`, `q=3329`) constant-time Barrett compression exactness (`d in {1,4,5,10,11}`), sharp decryption noise margin (`-832..831`), §7.2 canonical `ByteDecode_12`, §7.3 FO implicit rejection, DSSE PAE + RFC 6962 `0x00`/`0x01` + `n>=3f+1` BFT witness admission, anti-peek Socratic mastery & 4/4 ablations | `24` (`20`) |
| **55** | **`CertifiedSparseKvSkip`** | **Split-K Sink+Recency seed monotonicity, exact omitted-mass attention output perturbation with `N_skip` cardinality scaling, GQA-union & 32-lane CUDA `__ballot_sync` three-way partition (`0` skip / `0xFFFFFFFF` dense 4x-ILP / sparse `__ffs`), Lagrange Cauchy-Schwarz page envelope, executable admission gate & 6/6 ablations** | **`21` (`10`)** |

> *(Exact verified total across all 55 modules = **1,924** public theorems: **1,140** `[]` zero-axiom + **784** `[propext]`.)*

## Palomar 7/7 + 8/8 Seal & Verification Receipts

- **Axiom Ceiling (`lean/VerifyAxioms.lean`):** All **1,924/1,924** public theorems `<= {propext}` (**1,140 `[]`**, **784 `[propext]`**, **0 `Classical.choice`**, **0 `Quot.sound`**, **0 `sorryAx`**, **0 `native_decide`**, **0 `grind`**).
- **Palomar 5/5 External Kernels (`lean/Challenge.lean`):** **489** curated flagship pins (**233 `[]`**, **256 `[propext]`**) pass all 5 independent kernels (`lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`).
- **Palomar Kernel `#6` (`#trusted_closure`):** `PASS_TRUSTED_CLOSURE` across all 489 target theorems (`0` smuggled constants outside Tier-1 `Spec`).
- **Palomar Kernel `#7` (`QED_LEAF`, `arXiv:2612.17783`):** `PASS_KERNEL7_QED_LEAF` (`0` pre-import initializers, `0` `@[implemented_by]`/`@[extern]`/`unsafe`/`partial` trust-critical boundaries).
- **55-Module Amalgamation (`dist/ConstellationCoreSingle.lean`):** `2,010,438` B (SHA-256 `f2bce6bdd1f01efb10ee2c08a92b444f7141b4f833da98420da5d5c67960a81f`), standalone-compiled with `-DwarningAsError=true -Dwarn.sorry=true`.
- **Diffo C3/A Parity & ReplayBench:** **469** live Lean-emitted golden vectors verified bit-for-bit against independent Python oracles (`r = 1.0`, `0` mismatches, all 55 pillars covered); `18` ReplayBench tasks achieve **`87.99%`** LOC cut (`359` vs. `2,989` LOC).
- **Negative Controls & Suite:** **158/158** failing kernel refutations (`lean/neg/neg_01..158_*.lean`, `rc = 1`, including 6 controls for Pillar 55), offline `pytest` & `ruff` clean, `0 B` GPU VRAM.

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
uv run python -m pytest -v
uv run ruff check scripts tests
```

## References

1. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, LNCS vol. 12699, pp. 625–635, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
2. NIST. *Secure Hash Standard (SHS)*. FIPS PUB 180-4, 2015. DOI: `10.6028/NIST.FIPS.180-4`.
3. Samuel Leßmann et al. *Hashing Theorems Modulo Rewrites and Binder Permutation Enables Equivalence Search over 200k Mathlib Theorems*. arXiv:2611.29603, 2026.
4. Russel Arbore, Alvin Cheung, and Max Willsey. *Equality Saturation as an Abstract Interpretation*. arXiv:2612.00698, 2026.
5. Edoardo Debenedetti et al. *Defeating Prompt Injections by Design*. IEEE SaTML 2026, pp. 587–618. DOI: `10.1109/satml68715.2026.00040` (arXiv:2503.18813).
6. Xinyi Hou et al. *Model Context Protocol (MCP): Landscape, Security Threats, and Future Research Directions*. ACM TOSEM 2026. DOI: `10.1145/3796519` (arXiv:2503.23278).

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Research direction, architecture, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all Lean 4.37.0 theorems, negative controls, differential vectors, and 7-kernel Palomar replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
