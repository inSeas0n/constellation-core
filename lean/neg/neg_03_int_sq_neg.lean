/-
  Negative Control 03: Refutes negative integer square witness `∃ x : Int, x * x < 0`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.RatQ

theorem neg_int_sq_neg : ∃ x : Int, x * x < 0 :=
  ⟨-7, by decide⟩
