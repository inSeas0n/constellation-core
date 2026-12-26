/-
  Bench18_GaloisControl — ConstellationCore consumer proof for generic `Fin n` Galois
  adjunction, weighted surface conservation, and exact `RatQ` e-process Ville bound.
-/
import ConstellationCore.GaloisControl

namespace ReplayBench.Bench18

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open ConstellationCore.GaloisControl

theorem bench18_galois_control_cert {m n : Nat}
    (rel : Fin m → Fin n → Bool) (C : Mask m) (T : Mask n)
    (weights : Fin n → Int) (init alpha : RatQ) (factors : List RatQ)
    (hville : checkVilleThreshold init alpha factors = true) :
    (maskLe (galoisAlpha rel C) T ↔ maskLe C (galoisGamma rel T)) ∧
    coveredSurface n weights (galoisAlpha rel C) + residualSurface n weights (galoisAlpha rel C) =
      finSum n weights ∧
    lt zero (eProcessValue init factors) ∧
    le one (mul (eProcessValue init factors) alpha) :=
  let ⟨hpos, hv⟩ := ville_threshold_sound init alpha factors hville
  ⟨galois_adjunction rel C T,
   surface_partition_eq n weights (galoisAlpha rel C),
   hpos, hv⟩

end ReplayBench.Bench18
