/-
  ReplayBench 13 (Consumer using ConstellationCore.RatInterval):
  Certifies outward rational interval enclosure under Minkowski addition, negation,
  subtraction, symmetric padding, convex hull, and decidable containment checking.
-/
import ConstellationCore.RatInterval

namespace ReplayBench.Bench13

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval

theorem consumer_outward_interval_enclosure
    (iv1 iv2 : QInterval) (pad x y : RatQ)
    (hpad : RatQ.le RatQ.zero pad)
    (hx : checkContains iv1 x = true)
    (hy : checkContains iv2 y = true) :
    contains (widenPad (add iv1 iv2) pad hpad) (RatQ.add x y) ∧
    contains (sub iv1 iv2) (RatQ.sub x y) ∧
    contains (hull iv1 iv2) x ∧
    contains (hull iv1 iv2) y ∧
    RatQ.le RatQ.zero (width (hull iv1 iv2)) :=
  let hx' := checkContains_sound iv1 x hx
  let hy' := checkContains_sound iv2 y hy
  ⟨widenPad_contains (add iv1 iv2) pad hpad (add_contains hx' hy'),
   sub_contains hx' hy',
   hull_contains_left hx',
   hull_contains_right hy',
   width_nonneg (hull iv1 iv2)⟩

end ReplayBench.Bench13
