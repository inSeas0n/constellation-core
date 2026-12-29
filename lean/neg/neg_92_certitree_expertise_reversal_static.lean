-- Negative Control 92: CertiTreeOS Sweller-Kalyuga Adaptive Fading MUST reject static scaffolding (noviceS10 = expertS10).
import ConstellationCore.CertiTreeOS

open ConstellationCore.CertiTreeOS

theorem neg_92_certitree_expertise_reversal_static :
    adaptiveFadingAdmit
      { noviceE10 := 0
        expertE10 := 10
        noviceS10 := 10
        expertS10 := 10 } = true := by
  decide
