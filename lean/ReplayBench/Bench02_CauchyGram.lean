/-
  ReplayBench 02 (Consumer using ConstellationCore.LinAlg):
  Proves 2x2 Gram determinant non-negativity for arbitrary `Fin n → Int` vectors.
-/
import ConstellationCore.LinAlg

namespace ReplayBench.Bench02

open ConstellationCore.LinAlg

theorem consumer_gram_det_nonneg {n : Nat} (u v : Fin n → Int) :
    (0 : Int) ≤ normSqInt u * normSqInt v - dotInt u v * dotInt u v :=
  Int.sub_nonneg.mpr (cauchy_schwarz_int u v)

end ReplayBench.Bench02
