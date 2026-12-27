/-
  Negative Control 56: `FenchelDual.step8_improvement_of_mod8_eq` is sharp at step 8 (`19 <= 27 - 8`);
  claiming a tighter gap `19 <= 27 - 9` MUST be kernel-refuted.
-/
import ConstellationCore.FenchelDual

theorem neg_56_step8_mod8_wrong_gap :
    (19 : Nat) < 27 ∧ (19 : Nat) % 8 = 27 % 8 ∧ (19 : Nat) ≤ 27 - 9 := by
  decide
