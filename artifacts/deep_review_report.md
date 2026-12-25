# Independent Deep Review Report: ConstellationCore `v1.6.0` (`feat/v1.6.0-bugcert`)

**Review Methodology:** Two-pass blind read-only adversarial Deep Review executed by fresh-context `research` subagents (`Model="inherit"`, zero edits by reviewers), paired with isolated `TemporaryDirectory()` downstream compatibility builds (`undici-codecert`, `hazardcert-frontier`, `openssh-codecert`), live `undici-codecert` `BugCert` + `WireJson.sha256Hex` refactor proof (`artifacts/downstream_compat_receipt.json`), `rc trust-audit boundary` (`beta_audit = 0.0000%`), `citation-checker`, and 5-kernel Palomar replay (`agy-verify`).

**Final Verdict:** **`PASS`** (all Pass-1 High/Medium/Low defects and all Pass-2 follow-up items resolved and independently verified).

---

## Pass-1 Findings & Verified Resolutions

| ID | Sev | Finding | Verified Fix |
| :---: | :---: | :--- | :--- |
| **H1** | High | `uv.lock` pinned at `1.4.0` vs `pyproject.toml` `1.6.0` (breaks CI `uv sync --locked`) | Ran `uv lock` (`1.4.0 -> 1.6.0`), verified `uv lock --check` (`rc=0`), locked version parity in `test_tc19`. |
| **H2** | High | `mine_constellation_canon.py:classify_canon_pillar` prefix-shadowed `sha256Hex`, `digest256ToHex`, `renderGoldenVectorsJson`, `obsReachable_latch_mono`, and `sign_ofInt` | Switched `classify_canon_pillar` to longest-matching-needle resolution (order tie-break), added `"obsreachable"` to `BugCert`, re-mined 83-repo canon (`185,899` decls, `91,053` edges, `519` maps, `0` taint), locked all 6 anti-shadowing assertions in `test_tc19`. |
| **M1** | Med | `BugCert.obsInit` hardcoded `st.violated = false`, allowing initial-state violation blind spot in `obsSys_clean_safe` | Bound `obsInit initCore viol := fun st => initCore st.core ∧ st.violated = viol st.core`, required `(hinit : ∀ s, initCore s → viol s = false)` in `obsSys_clean_safe` & `obsSys_clean_and_buggy_separate`, added multi-step `obsSys_buggy_refutes_safe_of_reach`, synced `ReplayBench` (`Bench12`/`Baseline12`, `88.57%` overall) and `Challenge.lean`. |
| **M2** | Med | `firstFailCode` & `allSlotsPass` lacked membership/completeness/`_iff` theorems; unused `clausePassed` | Wired `clausePassed` into `allClausesPass` + proved `clausePassed_eq_true_iff`, `firstFailCode_some_mem`, `firstFailCode_none_iff`, `allSlotsPass_complete`, `allSlotsPass_iff` (`BugCert`: `35/35` zero-axiom `[]`; `296/296` total public theorems in `VerifyAxioms.lean`). |
| **M3** | Med | `assets/hero-{light,dark}.svg` and `AGENTS.md` stale at `v1.4.0` / 9 pillars | Updated both hero SVGs (`4,492` code LOC, `296` thms, `23/23` neg, `88.57%`, `185,899` decls) and `AGENTS.md` to `v1.6.0` / 12 pillars; locked version parity in `test_tc19`. |
| **M4** | Med | Stale `formalization.yaml` fields, placeholder `arXiv:2612.00698` authors, and v1.1.0 DOI in HF card | Corrected `formalization.yaml` counts + verified authors (Russel Arbore, Alvin Cheung, Max Willsey); updated `mine_constellation_canon.py` HF card BibTeX to Concept DOI `10.5281/zenodo.25448872`. |
| **M5** | Med | Stale/inaccurate axiom ceiling headers in `WireJson.lean:5` & `CryptoPrim.lean:5` | Updated headers to exact kernel-verified splits (`WireJson`: `23 [], 10 [propext]` across `33`; `CryptoPrim`: `5 [], 6 [propext]`). |
| **M6** | Med | `neg_22_bugcert_vacuous_separation.lean` misnamed (tested `ParityRow` mismatch) & vacuous separation untested | Renamed to `neg_22_bugcert_parity_mismatch.lean` (`neg_bugcert_parity_mismatch`) and added `neg_23_bugcert_vacuous_separation.lean` (`23/23` genuine kernel refutations `rc=1`). |
| **B0** | Gate | `lean/neg/neg_08_forbidden_classical_axiom.lean:16` bare `sorry` triggered `rc trust-audit boundary` (`beta_audit = 0.0087%`) | Kept `#guard_msgs` `Classical.em` refutation in `neg_08` (`rc=1`) and moved dynamic `sorry`-rejection probe into `tmp_path` inside `pytest`; `rc trust-audit boundary` passes with **`beta_audit = 0.0000%`** (`0` boundary LOC). |
| **L2–L6** | Low | Test gaps (`escaped_json`, 8/12 modules in TC5, `Quot.sound` on all 12 pillars, `sha256_hex` mutation), `Challenge.lean` unfolding (`obsInit`/`obsStep`/`obsSys`/`noViolation`, non-tautological `Sign.join`), empty-list docstrings, `"368 kernel replay checks"` wording | All closed and locked in `scripts/verify_golden_vectors.py`, `lean/Challenge.lean`, `lean/ConstellationCore/BugCert.lean`, `tests/test_constellation_core.py`, `README.md`, `llms.txt`, and `.github/workflows/ci.yml`. |

---

## Pass-2 Verification & Closure (`R1`–`R7`)

| ID | Sev | Pass-2 Finding | Closure |
| :---: | :---: | :--- | :--- |
| **R1** | High | `verify_golden_vectors.py` `exp_escaped_map` keys mismatched 4/6 `EmitGoldenVectors.lean` names | Replaced with exact emitted names (`be_roundtrip_standard`, `be_zero_boundary`, `be_max_boundary`, `truncated_3bytes_rejected`, `crlf_json_escaped`, `quotes_backslash_tab_escaped`), made check fail-closed, added `crlf_json_escaped.escaped_json` mutation test in `test_hn6`. |
| **R2** | High | `artifacts/rc_trust_boundary_receipt.json` carried a machine-local worktree path | Sanitized `repo_root` to `"."` and packet title to `constellation-core`; expanded `test_hn7` to scan all `artifacts/*.json` and `artifacts/*.md` against `MACHINE_PATH_RE`. |
| **R3–R4** | High | Final `comparator.json` (`file_sha256`, `comparator_hash`, note) & `SHA256SUMS.txt` pending final receipts | Regenerated `comparator.json` and `SHA256SUMS.txt` after final receipt commits and verified `5/5` Palomar replay (`agy-verify`, `0` violations). |
| **R5–R7** | Med/Low | Hero SVG Single-File LOC (`4,778` -> `4,492` code LOC), `llms.txt` edge count (`90,804` -> `91,053`), `VerifyAxioms.lean:3` header (`290` -> `296`) | All synced bit-exact. |

---

## Downstream Compatibility & Live `BugCert` Consumer Proof

Verified in isolated `TemporaryDirectory()` clones against final `dist/ConstellationCoreSingle.lean` (`246,695 B`, `4,492` code LOC, SHA-256 `aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1`) with **zero mutations to live repos** (`artifacts/downstream_compat_receipt.json`):

- **3/3 Drop-In Builds (`lake build`, `VerifyAxioms.lean`, `Challenge.lean` = `0`):** `undici-codecert` (`v1.5.0` CodeCert), `hazardcert-frontier` (`v1.5.0` Frontier), `openssh-codecert` (`v1.4.0` 2-minor jump).
- **Live `BugCert` + `WireJson.sha256Hex` Refactor Proof (`undici-codecert` `H07`, `H11`, `H12` + `V16BugCertSmoke`):** `91 -> 74` non-blank LOC (**`-18.68%`**) with 100% preserved downstream API, `lake build` / `VerifyAxioms` / `Challenge` / `V16BugCertSmoke` all `rc=0`, and **zero axioms** across all 3 live smoke theorems (`h07_clean_and_buggy_separated`, `undici_all_slots_pass`, `undici_sha256_hex_len`).
