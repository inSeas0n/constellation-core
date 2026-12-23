/-
  Negative Control 20: Attempts to certify `checkAllValid` as `true` on unequal-length
  frame and shifted-witness lists `[1, 2]` vs `[11]`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.PairwiseWitness

theorem neg_pairwise_witness_length_mismatch :
    checkAllValid (fun (f : Int) (s : Nat) => decide (f + 10 = (s : Int))) [1, 2] [11] = true := by
  decide
