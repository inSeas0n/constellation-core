/-
  Negative Control 14: Attempts to certify an unaligned quantization block row
  (300 elements with Q4_K block size 256) via `ConstellationCore.MemLayout.blockDivisible`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.MemLayout

theorem neg_memlayout_unaligned_quant_block : blockDivisible 300 256 = true := by
  decide
