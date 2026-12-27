/-
  Negative Control 69: Aggregated response `[5, -2, 4] + [5, 5, -2] = [10, 3, 2]` breaches infinity
  norm bound `aggBound = 8` (FSwA abort-region leakage) and MUST be rejected.
-/
import ConstellationCore.PQThreshold

open ConstellationCore.CryptoPrim
open ConstellationCore.PQThreshold

theorem neg_69_pqthreshold_abort_bound_exceeded :
    verifyThresholdAgg
      [⟨1, [5, -2, 4], sha256IV⟩, ⟨2, [5, 5, -2], sha256IV⟩]
      [sha256IV, sha256IV] 2 6 8 = true := by
  decide
