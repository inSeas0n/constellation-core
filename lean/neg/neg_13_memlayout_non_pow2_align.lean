/-
  Negative Control 13: Attempts to certify a non-power-of-two alignment (24)
  via `ConstellationCore.MemLayout.isPow2Nat 24 = true`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.MemLayout

theorem neg_memlayout_non_pow2_align : isPow2Nat 24 = true := by
  decide
