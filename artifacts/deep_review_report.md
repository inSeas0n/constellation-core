# Independent Deep Review Report: ConstellationCore `v1.8.0`

**Review Methodology:** Independent blind read-only adversarial Deep Review executed by a fresh-context `research` subagent (`Model="inherit"`, zero edits by reviewer), paired with isolated `TemporaryDirectory()` downstream compatibility builds (`undici-codecert`, `hazardcert-frontier`, `openssh-codecert`), `rc trust-audit boundary` (`beta_audit = 0.0000%`), `citation-checker` (`4/4` verified), `TC1–TC21` offline `pytest`, and 5-kernel Palomar replay (`agy-verify`).

**Final Verdict:** **`PASS`** (all High, Medium, and Low findings resolved and independently verified before sealing).

---

## Findings & Verified Resolutions (`v1.8.0`)

| ID | Sev | Finding | Verified Resolution |
| :---: | :---: | :--- | :--- |
| **H1** | High | `SHA256SUMS.txt` held `v1.7.0` checksums and omitted `neg_26`–`neg_27` | Regenerated via `agy-verify --write-sha256sums` after staging `lean/neg/neg_26..27` and finalizing all receipts. |
| **H2** | High | `lean/lakefile.toml:2` still pinned to `version = "1.7.0"` | Bumped `lean/lakefile.toml:2` to `version = "1.8.0"`, re-sealed `comparator.json` `file_sha256` + `comparator_hash`, and rebuilt cleanly (`95/95` Lake jobs). |
| **M1** | Med | `lean/ConstellationCore/RatQ.lean:4` header listed legacy `<= {propext, Quot.sound}` ceiling | Updated header to `strictly <= {propext}` (`0 Classical.choice`, `0 Quot.sound`; live `VerifyAxioms.lean` confirms `69/69` `RatQ` theorems `<= {propext}`, `12 [] + 57 [propext]`). |
| **M2** | Med | `mine_constellation_canon.py` routed `checkAllValid*` and `witness_valid_all` to `CertComb` instead of `PairwiseWitness` | Moved `"checkallvalid"` and `"witness_valid_all"` to `ConstellationCore.PairwiseWitness`, updated `test_tc15`/`test_tc18`, and re-mined 91-repo hypergraph (`PairwiseWitness` mapped classes `38 -> 47`, `CertComb` `37 -> 28`, `192,430` decls, `106,436` edges, `965` eq classes, `658` canon maps, `0` taint leaks). |
| **M3** | Med | `artifacts/deep_review_report.md` (`v1.6.0`) and `artifacts/prepublish_gate_receipt.json` were stale | Refreshed this report for `v1.8.0` and re-ran `rc conference prepublish-gate` (`PASS_PREPUBLISH_READY`). |
| **L1** | Low | `RatQ.isqrtAux` non-tail-recursive `let` hit default kernel `maxRecDepth` under `by decide` at `n >= 49` and lacked maximality theorem `n < (isqrtNat n + 1)^2` | Replaced with tail-recursive `O(sqrt(n))` `isqrtLoop`, proved zero-axiom upper bound `isqrtNat_lt_succ_sq` (`[]`), pinned in `Challenge.lean` (`89` flagship: `45 [] + 44 [propext]`, `368` public: `200 [] + 168 [propext]`), and locked `by decide` checks for `isqrtNat 255 = 15` and `isqrtNat 10000 = 100` in `test_tc21`. |
| **L2** | Low | `RatQ.reduce` docstring wrote `O(1)` wrapper and summary shorthand could be clearer on `[]` defs vs `[propext]` eqv theorems | Corrected `RatQ.lean` docstring and clarified `RatQ.mkNorm/reduce/isqrtNat defs & 8/8 isqrt* thms []` across `README.md`, `llms.txt`, and `comparator.json`. |

---

## Independent Verification Summary (`v1.8.0`)

- **Lean 4.37.0 Axiom Ceiling (`lean/VerifyAxioms.lean`):** **368 / 368** public theorems strictly `<= {propext}` (`200` `[]`, `168` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `grind`).
- **Palomar 5/5 Multi-Kernel Replay:** **457** checks (`368` public + `89` `Challenge.lean` flagship restatements, `45 []` + `44 [propext]`) across `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`.
- **Single-File Amalgamation & Downstream Compatibility (`artifacts/downstream_compat_receipt.json`):** `dist/ConstellationCoreSingle.lean` (`5,169` code LOC, `285,720 B`, SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`) compiles standalone with `0` warnings and passes isolated `TemporaryDirectory()` `lake build` across `undici-codecert`, `hazardcert-frontier`, and `openssh-codecert` (`3/3`).
- **Golden Vectors, Negative Controls & Trust Boundary:** `75/75` bit-exact differential golden vectors, `27/27` genuine kernel refutations (`lean/neg/neg_01..27_*.lean`, `rc = 1`), `beta_audit = 0.0000%` (`PASS_BOUNDARY_WITHIN_BUDGET`), `25/25` `pytest` (`TC1–TC21`), `0` ruff diagnostics, `0` fabricated `v1.8.0` DOIs, `0` local paths or non-shipped repo leaks.
