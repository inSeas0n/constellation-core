import ConstellationCore.RatQ

open ConstellationCore
open ConstellationCore.RatQ

-- NEG-48 (v2.3.0): Claiming `le (mkQ 3 4) (mkQ 1 2)` when `lt (mkQ 1 2) (mkQ 3 4)` MUST fail.
theorem neg_48_ratq_not_le_of_lt_false :
    RatQ.le (RatQ.mkQ 3 4) (RatQ.mkQ 1 2) := by
  decide
