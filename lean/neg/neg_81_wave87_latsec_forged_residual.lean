-- Negative Control 77: LaTSEC Native NI-IA MUST blame a forged Eq. (1) residual partial signature.
import ConstellationCore.Wave87Canon

open ConstellationCore.Wave87Canon

theorem neg_77_wave87_latsec_forged_residual_unblamed :
    blameParty [[3, 1], [2, 5]] 2 97 20 witnessForgedPartial = false := by
  decide
