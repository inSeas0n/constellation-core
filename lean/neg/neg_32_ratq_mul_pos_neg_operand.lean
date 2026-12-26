/-
  Negative Control 32: RatQ.mul_pos MUST fail when one operand is negative (`(-1/2) * (1/3) < 0`).
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_32_ratq_mul_pos_neg_operand :
    lt zero (mul (mkQ (-1) 2) (mkQ 1 3)) := by
  decide
