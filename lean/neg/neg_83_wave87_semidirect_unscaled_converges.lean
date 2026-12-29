-- Negative Control 79: Unscaled AddMultReg (omitting semidirect right-action) MUST NOT converge on the paper cycle.
import ConstellationCore.Wave87Canon

open ConstellationCore.Wave87Canon

theorem neg_79_wave87_semidirect_unscaled_converges :
    addMultOps.eff1 4 (addMultOps.eff2 3 (addMultOps.eff1 1 (addMultOps.eff2 2 1))) =
    addMultOps.eff1 1 (addMultOps.eff2 2 (addMultOps.eff1 4 (addMultOps.eff2 3 1))) := by
  decide
