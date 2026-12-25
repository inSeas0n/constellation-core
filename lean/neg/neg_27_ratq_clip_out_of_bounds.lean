import ConstellationCore

-- Negative control 27: `RatQ.clip 9 0 4` is clamped to `4`, never `>= 5`.
theorem neg_ratq_clip_out_of_bounds :
    ConstellationCore.RatQ.le (ConstellationCore.RatQ.ofInt 5)
      (ConstellationCore.RatQ.clip (ConstellationCore.RatQ.ofInt 9)
        ConstellationCore.RatQ.zero (ConstellationCore.RatQ.ofInt 4)) := by
  decide
