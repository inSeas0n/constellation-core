/-
  Negative Control 61: Equihua–Gershenson complexity `C(E) = 4*E*(1-E)` can NEVER exceed `1`
  (Law BM-8 global peak at `E = 1/2`).
-/
import ConstellationCore.BiomeCalculus

open ConstellationCore
open ConstellationCore.BiomeCalculus

theorem neg_61_biome_eg_complexity_gt_one :
    RatQ.bltRat RatQ.one (egComplexity (RatQ.mkQ 3 5)) = true := by
  decide
