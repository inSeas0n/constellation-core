/-
  Negative Control 19: Attempts to certify `checkAllNatPairs` as `true` on a list
  where strict upper-triangular pair `(i=0, j=2)` violates the predicate `a + b < 10`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.PairwiseWitness

theorem neg_pairwise_witness_pair_violation :
    checkAllNatPairs (fun a b => Nat.blt (a + b) 10) [4, 2, 7] = true := by
  decide
