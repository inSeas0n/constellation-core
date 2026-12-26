/-
  Negative Control 33: RatQ.le_of_eqv_left cannot force `2/4 ≤ 1/3` (since `1/2 > 1/3`).
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_33_ratq_le_of_eqv_left_false :
    le (mkQ 2 4) (mkQ 1 3) := by
  decide
