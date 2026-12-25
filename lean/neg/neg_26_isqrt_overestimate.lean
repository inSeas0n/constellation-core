import ConstellationCore

-- Negative control 26: `RatQ.isqrtNat 15 = 4` is false (4^2 = 16 > 15; floor sqrt is 3).
theorem neg_isqrt_overestimate : ConstellationCore.RatQ.isqrtNat 15 = 4 := by
  decide
