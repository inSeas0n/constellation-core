/-
  Negative Control 55: Reversing `FenchelDual.cauchy_schwarz_sq_list` MUST be kernel-refuted
  on non-collinear integer vectors (`450 <= 64` is false).
-/
import ConstellationCore.FenchelDual

open ConstellationCore.LinAlg

theorem neg_55_cauchy_schwarz_reversed :
    normSqIntList [3, -4, 5] * normSqIntList [2, 1, -2] ≤
      dotIntList [3, -4, 5] [2, 1, -2] * dotIntList [3, -4, 5] [2, 1, -2] := by
  decide
