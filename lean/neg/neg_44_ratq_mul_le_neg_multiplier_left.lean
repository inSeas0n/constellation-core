/-
  Negative Control 44: RatQ.mul_le_mul_of_pos_left MUST fail when the left multiplier is negative (`(-2)*(1/4) ≤ (-2)*(1/2)` is false).
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_44_ratq_mul_le_neg_multiplier_left :
    le (mul (mkQ (-2) 1) (mkQ 1 4)) (mul (mkQ (-2) 1) (mkQ 1 2)) := by
  decide
