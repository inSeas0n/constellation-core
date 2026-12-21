/-
  Negative Control 11: Attempts to certify an unsound Sign abstract-interpretation step
  claiming `0 ≤ var 0` when `ctx 0 = Sign.unknown` (`checkLeStep = true`).
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.AbstractEqSat

theorem neg_abstract_eqsat_unsound_sign :
    checkLeStep (fun _ => Sign.unknown) (.num 0) (.var 0) = true := by
  decide
