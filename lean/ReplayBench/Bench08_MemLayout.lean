/-
  ReplayBench 08 (Consumer using ConstellationCore.MemLayout):
  Proves power-of-two alignment, overflow-free alignPad (GGML_PAD/page align) idempotency,
  4D tensor shape non-overflow, fixed-block quantization reconstruction, adjacent aligned
  span disjointness, and page-aligned mmap subrange containment in a compact consumer proof.
-/
import ConstellationCore.MemLayout

namespace ReplayBench.Bench08

open ConstellationCore.ByteSec
open ConstellationCore.MemLayout

theorem consumer_memlayout_tensor_guard
    (nbytes align cap d0 d1 d2 d3 elems blck baseOff subOff subLen totalCap : Nat)
    (hpad : alignPadFits nbytes align cap = true)
    (hshape : shape4dFitsBound d0 d1 d2 d3 cap = true)
    (hblk : blockDivisible elems blck = true)
    (hmmap : mmapSubrangeSafe baseOff subOff subLen totalCap align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    nbytes ≤ alignPad nbytes align ∧
    alignPad (alignPad nbytes align) align = alignPad nbytes align ∧
    d0 * d1 * d2 * d3 ≤ cap ∧
    (elems / blck) * blck = elems ∧
    spansDisjoint baseOff nbytes (baseOff + alignPad nbytes align) ∧
    noOverflowWindow (baseOff + subOff) subLen totalCap := by
  have hp := alignPadFits_sound nbytes align cap hpad
  have hm := mmapSubrangeSafe_sound baseOff subOff subLen totalCap align hmmap
  exact ⟨hp.1, alignPad_ge_self nbytes align hp.1.1, alignPad_idempotent nbytes align hp.1.1,
    shape4dFitsBound_sound d0 d1 d2 d3 cap hshape, blockDivisible_reconstruct elems blck hblk,
    adjacent_aligned_spans_disjoint baseOff nbytes align hp.1.1, hm.2.2.2⟩

end ReplayBench.Bench08
