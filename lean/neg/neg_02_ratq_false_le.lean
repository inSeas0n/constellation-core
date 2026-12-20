/-
  Negative Control 02: Refutes false ordering `RatQ.le (ofInt 2) (ofInt 1)`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.RatQ

theorem neg_ratq_false_le : le (ofInt 2) (ofInt 1) := by
  decide
