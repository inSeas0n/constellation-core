/-
  Negative Control 01: Rejects constructing `RatQ` with a zero denominator.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore

def neg_ratq_zero_den : RatQ :=
  RatQ.mk 1 0 (by decide)
