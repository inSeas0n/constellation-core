-- Negative Control 77: CertiTreeOS Accountable-Safety BFT MUST reject underquorum q1 < 2f + 1.
import ConstellationCore.CertiTreeOS

open ConstellationCore.CertiTreeOS

theorem neg_77_certitree_bft_underquorum_admitted :
    accountableBftAdmit
      { f := 1
        n := 4
        q1 := 2
        q2 := 3
        unionSz := 4
        interSz := 1 } = true := by
  decide
