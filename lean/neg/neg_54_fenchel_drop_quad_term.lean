/-
  Negative Control 54: Dropping the quadratic residual penalty `- 2 * M * (|w| * q)` from
  `FenchelDual.fenchel_dual_single_lag_lb` produces an unsound lower bound (`9 >= 15` is false).
-/
import ConstellationCore.FenchelDual

open ConstellationCore.FenchelDual
open ConstellationCore.AbstractEqSat

theorem neg_54_fenchel_drop_quad_term :
    let e : FenchelLagEntry := ⟨3, 5, -1, -1, 1, 1⟩
    (1 : Int) * 1 * (e.c * e.c) ≥
      2 * 1 * (e.w * e.K) - e.w * e.w - 2 * 1 * (intAbs e.w * e.L) := by
  decide
