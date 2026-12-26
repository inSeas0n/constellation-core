# Independent Deep Review Report: ConstellationCore `v2.0.0`

**Review Methodology:** Independent blind read-only adversarial Deep Review executed by a fresh-context `research` subagent (`Model="inherit"`, zero edits by reviewer), paired with isolated `TemporaryDirectory()` downstream compatibility builds (`undici-codecert`, `hazardcert-frontier`, `openssh-codecert`), `rc trust-audit boundary` (`beta_audit = 0.0000%`), `citation-checker` (`4/4` verified), `TC1–TC23` offline `pytest`, and 5-kernel Palomar replay (`agy-verify`).

**Final Verdict:** **`PASS`** (all High, Medium, Low, and Recommendation findings resolved and independently verified before sealing).

---

## Findings & Verified Resolutions (`v2.0.0`)

| ID | Sev | Finding | Verified Resolution |
| :---: | :---: | :--- | :--- |
| **H1** | High | `SHA256SUMS.txt` and governance receipts (`deep_review_report.md`, `prepublish_gate_receipt.json`) still held `v1.9.0` digests and omitted the `5` new `v2.0.0` Lean files | Refreshed `rc trust-audit boundary` (`beta_audit = 0.0000%`), updated this `v2.0.0` Deep Review report, re-ran `rc conference prepublish-gate` (`PASS_PREPUBLISH_READY`, relative `repo_root`), and regenerated `SHA256SUMS.txt` over all `114` tracked files (`0` mismatches). |
| **H2** | High | `lean/Challenge.lean` pinned `rfl` for `mkVec`/`jsonEscapeChars` in the theorem section instead of `## Definitions`, omitting `rfl` unfolding checks for `shiftedProjDot`, `checkShiftedProjBound`, `checkAllShiftedProjPairs`, and `buildGoldenRowsChars` | Moved `mkVec`/`jsonEscapeChars` `rfl` checks to `## Definitions`, added `rfl` unfolding checks for `shiftedProjDot`, `checkShiftedProjBound`, `checkAllShiftedProjPairs`, and `buildGoldenRowsChars` (empty + single-row concrete check), and re-sealed `comparator.json`. |
| **H3** | High | `Baseline15_ShiftedProjRatQ.lean` leaked `Classical.choice` via overlapping `bJoinRows` match arms (`\| [r]` / `\| r :: rs`) | Replaced with disjoint structural pattern arms (`\| r :: []` / `\| r :: r2 :: rs`) matching `WireJson.lean`; added live `Bench15`/`Baseline15` zero-`Classical.choice` `#print axioms` assertion in `test_tc23`. |
| **M1** | Med | `mine_constellation_canon.py` `CANON_PILLAR_RULES` omitted `v2.0.0` needles, misclassifying `checkAllShiftedProjPairs*` into `CertComb` | Added `v2.0.0` needles to `PairwiseWitness`, `WireJson`, and `RatQ` rules, re-mined (`canon_mappings_exported` rose `760 -> 763`), synced catalog counts across docs/SVGs, and added full `classify_canon_pillar` assertions to `test_tc23`. |
| **M2** | Med | `PairwiseWitness.checkShiftedProjBound` omitted coordinate-length equality, and `shifted_v20_cases` did not test `p.shift ≠ q.shift` rejection, `buildGoldenRowsChars` parity, or `label == "v2_proj"` | Added `&& decide (p.coords.length = q.coords.length)` to `checkShiftedProjBound` (propagated to zero-axiom `*_sound` theorems and `Bench15`/`Challenge`), and added `check_shift_mismatch_reject`, `check_len_mismatch_reject`, `built_golden_rows_chars` LF-free JSON parity, and `label == "v2_proj"` checks to `EmitGoldenVectors.lean` & `verify_golden_vectors.py`. |
| **M3** | Med | `WireJson.Golden.buildGoldenRowsChars` docstring inaccurately claimed byte-level match with multi-line `buildGoldenJson` | Clarified docstring as the single-line LF-free JSON-equivalent character-level counterpart to multi-line `buildGoldenJson`. |
| **L1–L4** | Low | Four stale `v1.9.0` comments (`VerifyAxioms.lean:3`, `verify_golden_vectors.py:55`, `build_amalgamation.py:164`, `mine_constellation_canon.py:1093`), `formalization.yaml` summary, `README.md` migration note, and duplicate `int_sq_nonneg_pw` in `PairwiseWitness.lean` | Updated all 4 comments, added `v2.0.0` symbols to `formalization.yaml` & `README.md` migration note, and replaced `int_sq_nonneg_pw` with `RatQ.int_sq_nonneg`. |
| **R1** | Rec | Strengthen `TC6` Case M & `test_tc23` | Added Case M mutation probes for `dot_01`, `json_escape_out`, and `built_golden_json`, plus `Bench15`/`Baseline15` zero-choice and 14-symbol `classify_canon_pillar` checks in `test_tc23`. |

---

## Independent Verification Summary (`v2.0.0`)

- **Lean 4.37.0 Axiom Ceiling (`lean/VerifyAxioms.lean`):** **438 / 438** public theorems strictly `<= {propext}` (`227` `[]`, `211` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `grind`).
- **Palomar 5/5 Multi-Kernel Replay:** **546** checks (`438` public + `108` `Challenge.lean` flagship restatements, `49 []` + `59 [propext]`) across `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, and `con-ron`.
- **Single-File Amalgamation & Downstream Compatibility (`artifacts/downstream_compat_receipt.json`):** `dist/ConstellationCoreSingle.lean` (`318,445 B`, SHA-256 `70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044`) compiles standalone with `0` warnings and passes isolated `TemporaryDirectory()` `lake build` across `undici-codecert`, `hazardcert-frontier`, and `openssh-codecert` (`3/3`).
- **Golden Vectors, Negative Controls & Trust Boundary:** `87/87` bit-exact differential golden vectors, `15/15` ReplayBench tasks (`88.16%` LOC cut, `309 / 2,609` LOC), `33/33` genuine kernel refutations (`lean/neg/neg_01..33_*.lean`, `rc = 1`), `beta_audit = 0.0000%` (`PASS_BOUNDARY_WITHIN_BUDGET`), `27/27` `pytest` (`TC1–TC23`), `0` ruff diagnostics, `0` fabricated `v2.0.0` DOIs, `0` local paths or non-shipped repo leaks.
