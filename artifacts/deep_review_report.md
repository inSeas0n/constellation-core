# Independent Deep Review Report: ConstellationCore `v1.9.0`

**Review Methodology:** Independent blind read-only adversarial Deep Review executed by a fresh-context `research` subagent (`Model="inherit"`, zero edits by reviewer), paired with isolated `TemporaryDirectory()` downstream compatibility builds (`undici-codecert`, `hazardcert-frontier`, `openssh-codecert`), `rc trust-audit boundary` (`beta_audit = 0.0000%`), `citation-checker` (`4/4` verified), `TC1–TC22` offline `pytest`, and 5-kernel Palomar replay (`agy-verify`).

**Final Verdict:** **`PASS`** (all High, Medium, Low, and Recommendation findings resolved and independently verified before sealing).

---

## Findings & Verified Resolutions (`v1.9.0`)

| ID | Sev | Finding | Verified Resolution |
| :---: | :---: | :--- | :--- |
| **H1** | High | `SHA256SUMS.txt` and governance receipts (`rc_trust_boundary_receipt.json`, `deep_review_report.md`, `prepublish_gate_receipt.json`) still held `v1.8.0` digests and omitted the `6` new `v1.9.0` Lean files | Refreshed `rc trust-audit boundary` (`beta_audit = 0.0000%`), updated this `v1.9.0` Deep Review report, re-ran `rc conference prepublish-gate` (`PASS_PREPUBLISH_READY`, relative `repo_root`), and regenerated `SHA256SUMS.txt` over all tracked files (`0` mismatches). |
| **H2** | High | `lean/Challenge.lean` had `101` theorem `example`s vs. `99` `#guard_msgs` / `comparator.json` / `formalization.yaml` entries, stale `"88 curated"` header, and missing `rfl` unfolding checks for `v1.9.0` defs | Reconciled all four surfaces to an exact 1-to-1 bijection of **`102` flagship theorems** (`47 [] + 55 [propext]`, adding `renderRowChars_noRawCrLf` `example` plus `#guard_msgs`/`comparator.json`/`formalization.yaml` pins for `RatQ.mul_assoc_eqv`, `RatQ.le_congr`, and `FinSum.sumRange_le_of_pointwise`), updated docstring, added `v1.9.0` `rfl` unfolding checks, and re-sealed `comparator.json`. |
| **H3** | High | `WireJson.Golden.renderRowChars` emitted colon-delimited framing rather than JSON object framing matching `jRow`/`renderJson`, and `renderJson`/`renderGoldenVectorsJson` docstrings did not flag `String.toList` `IO`-only status | Upgraded `renderRowChars` to emit exact `jRow` JSON object framing (`{"id": "...", "label": "...", "expected": true/false, "params": ...}`) in `List Char` while remaining `[]` zero-axiom, and explicitly documented `renderJson`/`renderGoldenVectorsJson` as `IO`/emitter-only `String` wrappers. |
| **M1** | Med | Adding `RatQ` ring-hom lemmas directly in `ConstellationCore.RatQ` creates identifier ambiguity on older `v1.5.0` frontier repos (`cbffiltercert-frontier`, `eclosurecert-frontier`) that locally duplicated `add_*_eqv`/`mul_*_eqv` | Confirmed `WireJson.Golden` scoping isolates all `14` `WireJson`-opening downstream repos and `3/3` isolated `TemporaryDirectory()` compat builds (`undici-codecert`, `hazardcert-frontier`, `openssh-codecert`) pass; documented the `RatQ` local-duplicate removal step for `v1.5.0 -> v1.9.0` migrations in `README.md`. |
| **M2** | Med | `RatQ.equiv` was a `def` without a `Decidable` instance, preventing `by decide` | Added zero-axiom `instance instDecidableEquiv (a b : RatQ) : Decidable (equiv a b) := instDecidableEqv a b` and updated `neg_28_ratq_mul_add_wrong_rhs.lean` to use `equiv` directly under `by decide` (`rc = 1` genuine kernel refutation). |
| **L1** | Low | Stale `v1.8.0` counts/labels in `WireJson.lean:5`, `CryptoPrim.lean:5`, `.github/workflows/ci.yml`, and `mine_constellation_canon.py:1837` | Updated module header axiom tallies (`WireJson`: `34 [] + 12 [propext]` / `46`; `CryptoPrim`: `6 [] + 8 [propext]` / `14`), CI step names (`14-pillar`, `30/30 neg`, `TC1-TC22`), and miner comment (`14 pillars`). |
| **R1** | Rec | `Baseline14` hardcoded 8 zero footer bytes; `FinSum.lean` had unused `open RatQ` and duplicated `sumFin_nonneg`/`sumFin_le_sum` | Added faithful inline `bUint64BE (msg.length * 8)` to `Baseline14_FinSumGolden.lean` (`Bench14`: `87.66%` LOC cut, overall `88.37%`) and simplified `FinSum.lean` to delegate directly to `LinAlg.sumFin_nonneg`/`sumFin_le_sum`. |

---

## Independent Verification Summary (`v1.9.0`)

- **Lean 4.37.0 Axiom Ceiling (`lean/VerifyAxioms.lean`):** **420 / 420** public theorems strictly `<= {propext}` (`218` `[]`, `202` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `grind`).
- **Palomar 5/5 Multi-Kernel Replay:** **522** checks (`420` public + `102` `Challenge.lean` flagship restatements, `47 []` + `55 [propext]`) across `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`.
- **Single-File Amalgamation & Downstream Compatibility (`artifacts/downstream_compat_receipt.json`):** `dist/ConstellationCoreSingle.lean` (`5,605` code LOC, `310,459 B`, SHA-256 `9b57124608f46be2f360ac83cadcaab0e515cf2583e1e3532508c29244c13db1`) compiles standalone with `0` warnings and passes isolated `TemporaryDirectory()` `lake build` across `undici-codecert`, `hazardcert-frontier`, and `openssh-codecert` (`3/3`).
- **Golden Vectors, Negative Controls & Trust Boundary:** `81/81` bit-exact differential golden vectors, `30/30` genuine kernel refutations (`lean/neg/neg_01..30_*.lean`, `rc = 1`), `beta_audit = 0.0000%` (`PASS_BOUNDARY_WITHIN_BUDGET`), `26/26` `pytest` (`TC1–TC22`), `0` ruff diagnostics, `0` fabricated `v1.9.0` DOIs, `0` local paths or non-shipped repo leaks.
