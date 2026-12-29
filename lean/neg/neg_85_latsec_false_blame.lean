-- Negative Control 77: LaTSEC NI-IA MUST NOT falsely blame an honest valid partial signature share.
import ConstellationCore.VeriStack

open ConstellationCore.VeriStack

theorem neg_77_latsec_false_blame_honest_share :
    latsecBlame
      { signerId := 1
        lhsMod := 37
        rhsMod := 20
        modulus := 17
        zVec := [3, -2, 1]
        shareL1Bound := 8 } = true := by
  decide
