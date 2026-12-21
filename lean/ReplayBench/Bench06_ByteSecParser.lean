/-
  ReplayBench 06 (Consumer using ConstellationCore.ByteSec):
  Proves bounded subwindow slicing, CRLF smuggling rejection, root path confinement,
  and HTTP CL/TE mutual-exclusion framing in a compact consumer proof.
-/
import ConstellationCore.ByteSec

namespace ReplayBench.Bench06

open ConstellationCore.ByteSec

theorem consumer_bytesec_guard (off len cap subOff subLen : Nat)
    (hwin : sliceInBounds off len cap = true) (hsub : sliceInBounds subOff subLen len = true)
    (pfx sfx root rel : List Nat) (hconf : confinedUnderRoot root rel = true)
    (hasCL hasTE : Bool) (hfr : clTeExclusive hasCL hasTE = true) :
    sliceInBounds (off + subOff) subLen cap = true ∧
    headerSanitized (pfx ++ (13 :: 10 :: sfx)) = false ∧
    pathNormalizedSafe (joinPath root rel) = true ∧
    ¬(hasCL = true ∧ hasTE = true) :=
  ⟨subwindow_safe off len cap subOff subLen hwin hsub,
   headerSanitized_rejects_smuggling pfx sfx,
   (confinedUnderRoot_sound root rel hconf).1,
   clTeExclusive_rejects_dual_framing hasCL hasTE hfr⟩

end ReplayBench.Bench06
