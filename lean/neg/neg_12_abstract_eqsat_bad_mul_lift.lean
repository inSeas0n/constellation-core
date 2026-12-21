/-
  Negative Control 12: Attempts to certify an unsound multiplicative preorder lift
  under a negative constant factor (`(-2) * 1 ≤ (-2) * 3` via `checkLeStep = true`).
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.AbstractEqSat

theorem neg_abstract_eqsat_bad_mul_lift :
    checkLeStep (fun _ => Sign.unknown)
      (.mul (.num (-2)) (.num 1))
      (.mul (.num (-2)) (.num 3)) = true := by
  decide
