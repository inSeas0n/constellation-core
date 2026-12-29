-- Negative Control 129: BFT safety MUST reject 3*f = n (split-brain threshold violation).
import ConstellationCore.UniversalSixPillarBridge

open ConstellationCore.UniversalSixPillarBridge

theorem neg_129_universal_bft_byz_third_splitbrain :
    bftSafeConfig 3 1 = true := by
  decide
