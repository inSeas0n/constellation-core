/-
  Negative Control 41: GaloisControl.checkVilleThreshold must reject e-process * alpha < 1.
-/
import ConstellationCore.GaloisControl

open ConstellationCore.RatQ
open ConstellationCore.GaloisControl

theorem neg_41_galois_control_ville_below_one :
    checkVilleThreshold (mkQ 1 2) (mkQ 1 10) [mkQ 1 1] = true := by
  decide
