/-
  Negative Control 29 (MUST FAIL `lean -DwarningAsError=true`):
  Refutes an invalid `listSum` / `finSum` upper bound (`1 + 2 + 3 <= 5`).
-/
import ConstellationCore.FinSum

open ConstellationCore.FinSum

theorem neg_29_finsum_bound_violated :
    listSum [1, 2, 3] ≤ 5 := by
  decide
