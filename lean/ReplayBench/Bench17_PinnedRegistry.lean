/-
  Bench17_PinnedRegistry — ConstellationCore consumer proof for SHA-256 pinned scoped
  registry dispatch, cross-scope non-shadowing, and case-insensitive ASCII normalization.
-/
import ConstellationCore.PinnedRegistry

namespace ReplayBench.Bench17

open ConstellationCore.ByteSec
open ConstellationCore.PinnedRegistry

theorem bench17_pinned_registry_cert
    (reg : List PinnedEntry) (attacker e : PinnedEntry)
    (hvalid : registryValid reg = true) (hmem : e ∈ reg)
    (hne : attacker.scopeId ≠ e.scopeId) (hdr : List Nat) :
    dispatchPinned (attacker :: reg) e.scopeId e.entryId = some e ∧
    asciiBytesEqIgnoreCase hdr (asciiLowerBytes hdr) = true :=
  ⟨by rw [dispatchPinned_immune_to_other_scope_shadowing attacker reg e.scopeId e.entryId hne]
      exact dispatchPinned_complete_of_valid reg hvalid e hmem,
   (asciiBytesEqIgnoreCase_iff hdr (asciiLowerBytes hdr)).2 (asciiLowerBytes_idempotent hdr).symm⟩

end ReplayBench.Bench17
