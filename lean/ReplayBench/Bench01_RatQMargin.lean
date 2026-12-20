/-
  ReplayBench 01 (Consumer using ConstellationCore.RatQ):
  Proves exact rational AM-GM + additive margin monotonicity.
-/
import ConstellationCore.RatQ

namespace ReplayBench.Bench01

open ConstellationCore
open ConstellationCore.RatQ

theorem consumer_ratq_margin_bound (a b c d : RatQ)
    (hab : RatQ.le a b) (hcd : RatQ.le c d) :
    RatQ.le (RatQ.add a c) (RatQ.add b d) ∧
    RatQ.le (RatQ.mul (RatQ.ofInt 2) (RatQ.mul a b)) (RatQ.add (RatQ.sq a) (RatQ.sq b)) :=
  ⟨RatQ.add_le_add hab hcd, RatQ.ratq_am_gm a b⟩

end ReplayBench.Bench01
