/-
  Negative Control 23: Rejects vacuous separation (claiming an identical function
  separates from itself via `BugCert.nonvacuous_separates`).
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.BugCert

theorem neg_bugcert_vacuous_separation :
    (fun x : Nat => x) ≠ (fun x : Nat => x) :=
  nonvacuous_separates (fun x : Nat => x) (fun x : Nat => x) 0 (by decide)
