/-
  Negative Control 46: PairwiseWitness.normSq_eq_zero_iff MUST reject claiming `normSq [0, -3, 0] = 0`.
-/
import ConstellationCore.PairwiseWitness

open ConstellationCore.PairwiseWitness

theorem neg_46_pairwise_normsq_nonzero_claims_zero :
    normSq [0, -3, 0] = 0 := by
  decide
