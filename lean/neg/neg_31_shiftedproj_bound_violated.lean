/-
  Negative Control 31: PairwiseWitness.checkShiftedProjBound MUST fail on a pair whose
  unshifted dot product exceeds the bound (shift=5, [6,4]·[7,3] = 1*2 + (-1)*(-2) = 4 > 3).
-/
import ConstellationCore.PairwiseWitness

open ConstellationCore.PairwiseWitness

theorem neg_31_shiftedproj_bound_violated :
    checkShiftedProjBound 3 (mkVec 5 [6, 4]) (mkVec 5 [7, 3]) = true := by
  decide
