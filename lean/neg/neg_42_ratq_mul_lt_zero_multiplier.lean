/-
  Negative Control 42: RatQ.mul_lt_mul_of_pos_right MUST fail when the multiplier is zero (`1/2 * 0 < 3/4 * 0` is false).
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_42_ratq_mul_lt_zero_multiplier :
    lt (mul (mkQ 1 2) zero) (mul (mkQ 3 4) zero) := by
  decide
