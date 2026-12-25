/-
  Negative Control 25: Rejects claiming point `2/1` lies inside `[1/2, 3/2]` via `checkContains`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval

theorem neg_ratinterval_outside :
    checkContains ⟨mkQ 1 2, mkQ 3 2, by decide⟩ (mkQ 2 1) = true := by
  decide
