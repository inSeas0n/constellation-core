/-
  Negative Control 39: PinnedRegistry.registryNoShadowing must reject duplicate (scopeId, entryId) keys.
-/
import ConstellationCore.PinnedRegistry

open ConstellationCore.CryptoPrim
open ConstellationCore.PinnedRegistry

theorem neg_39_pinned_registry_shadowed_duplicate :
    let e : PinnedEntry := ⟨1, 7, [], sha256IV⟩
    registryNoShadowing [e, e] = true := by
  decide
