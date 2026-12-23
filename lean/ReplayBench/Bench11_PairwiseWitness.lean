/-
  ReplayBench 11 (Consumer using ConstellationCore.PairwiseWitness):
  Certifies simultaneous paired frame/witness validity, strict upper-triangular pairwise
  bounds, sublist closure, semantic pairwise lifting, and shifted-Nat squared & linear
  inner-product bounds in one compact consumer proof.
-/
import ConstellationCore.PairwiseWitness

namespace ReplayBench.Bench11

open ConstellationCore.PairwiseWitness

theorem consumer_pairwise_witness_cert_guard
    {α : Type} {β : Type}
    (valid : α → β → Bool) (pairOk : β → β → Bool) (Rel : α → α → Prop)
    (frames : List α) (shifted sub : List β)
    (hCert : checkWitnessCert valid pairOk frames shifted = true)
    (hSub : List.Sublist sub shifted)
    (hBridge : ∀ (f1 f2 : α) (s1 s2 : β),
      valid f1 s1 = true → valid f2 s2 = true → pairOk s1 s2 = true → Rel f1 f2)
    (s si sj qScale pBound qSq rhsBound : Nat) (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hSq : checkShiftedSqLt qSq rhsBound
      (dotListNat xs ys + xs.length * (s * s))
      (s * (sumListNat xs + sumListNat ys)) = true)
    (hLin : checkShiftedLinearLt qScale pBound
      (dotListNat xs ys + xs.length * (si * sj))
      (sj * sumListNat xs + si * sumListNat ys) = true) :
    (∀ (i j : Nat) (hi : i < frames.length) (hj : j < frames.length),
      i < j → Rel frames[i] frames[j]) ∧
    checkAllNatPairs pairOk sub = true ∧
    (dotShiftedInt (s : Int) (s : Int) xs ys ≤ 0 ∨
      (qSq : Int) * (dotShiftedInt (s : Int) (s : Int) xs ys *
        dotShiftedInt (s : Int) (s : Int) xs ys) < (rhsBound : Int)) ∧
    (qScale : Int) * dotShiftedInt (si : Int) (sj : Int) xs ys < (pBound : Int) :=
  ⟨witness_pairwise_lift valid pairOk Rel frames shifted hCert hBridge,
   checkAllNatPairs_sublist pairOk hSub (ConstellationCore.CertComb.bool_and_right hCert),
   shiftedDot_bound_sound s qSq rhsBound xs ys hlen hSq,
   shiftedDot_linear_lt_sound si sj qScale pBound xs ys hlen hLin⟩

end ReplayBench.Bench11
