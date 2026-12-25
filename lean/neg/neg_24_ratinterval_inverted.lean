/-
  Negative Control 24: Rejects constructing a `QInterval` with inverted bounds `lo = 3/2 > 1/2 = hi`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval

def neg_ratinterval_inverted : QInterval :=
  ⟨mkQ 3 2, mkQ 1 2, by decide⟩
