/-
  Negative Control 43: RatQ.mul_lt_mul_of_pos_right MUST fail when the multiplier is negative (`(1/2)*(-1/3) < (3/4)*(-1/3)` is false).
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_43_ratq_mul_lt_neg_multiplier :
    lt (mul (mkQ 1 2) (mkQ (-1) 3)) (mul (mkQ 3 4) (mkQ (-1) 3)) := by
  decide
