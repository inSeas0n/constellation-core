/-
  Negative Control 45: RatQ.mul_zero_eqv MUST reject claiming `(5/3) * 0 ≈ 1`.
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_45_ratq_mul_zero_eqv_one :
    eqv (mul (mkQ 5 3) zero) one := by
  decide
