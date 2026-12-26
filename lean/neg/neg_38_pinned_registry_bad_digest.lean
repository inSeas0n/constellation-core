/-
  Negative Control 38: PinnedRegistry.checkEntryPin must reject payload whose SHA-256 differs from pin.
-/
import ConstellationCore.PinnedRegistry

open ConstellationCore.CryptoPrim
open ConstellationCore.PinnedRegistry

theorem neg_38_pinned_registry_bad_digest :
    checkEntryPin ⟨1, 1, nistAbcBytes, sha256IV⟩ = true := by
  unfold checkEntryPin
  rw [sha256_abc_nist]
  decide
