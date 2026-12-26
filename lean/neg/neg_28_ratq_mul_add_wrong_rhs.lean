/-
  Negative Control 28 (MUST FAIL `lean -DwarningAsError=true`):
  Refutes a false distributive identity on `RatQ` (dropping the `a * c` term).
-/
import ConstellationCore.RatQ

open ConstellationCore.RatQ

theorem neg_28_ratq_mul_add_wrong_rhs :
    equiv (mul (mkQ 2 3) (add (mkQ 1 2) (mkQ 1 4))) (mul (mkQ 2 3) (mkQ 1 2)) := by
  decide
