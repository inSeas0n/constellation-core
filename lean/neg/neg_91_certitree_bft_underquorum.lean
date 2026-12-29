-- Negative Control 91: CertiTreeOS Accountable-Safety BFT MUST reject underquorum q1 < 2f + 1.
import ConstellationCore.CertiTreeOS

open ConstellationCore.CertiTreeOS

theorem neg_91_certitree_bft_underquorum :
    accountableBftAdmit
      { f := 1
        n := 4
        q1 := 2
        q2 := 3
        unionSz := 4
        interSz := 1 } = true := by
  decide
