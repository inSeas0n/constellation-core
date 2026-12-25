/-
  Negative Control 22: Attempts to certify `allParityMatch` as `true` when row 1 disagrees
  between the Lean reference (`true`) and upstream implementation (`false`).
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.BugCert

theorem neg_bugcert_vacuous_separation :
    allParityMatch [⟨0, true, true⟩, ⟨1, true, false⟩] = true := by
  decide
