/-
  Negative control: Doignon-Falmagne Knowledge Space outer-fringe prerequisite skip
  (mastered = [1, 2], target = 4, prereqs = [1, 3] missing 3) MUST be rejected.
-/
import ConstellationCore.DecompVault

open ConstellationCore.DecompVault in
example : kstInOuterFringe [1, 2] 4 [1, 3] = true := by
  decide
