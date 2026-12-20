/-
  Negative Control 04: Refutes a forged Cauchy-Schwarz violation witness.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.LinAlg

private def uBad : Fin 2 → Int
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 4

private def vBad : Fin 2 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -2

theorem neg_linalg_cauchy_violated :
    normSqInt uBad * normSqInt vBad < dotInt uBad vBad * dotInt uBad vBad := by
  decide
