-- Negative Control 132: Universal Six-Pillar gate MUST reject Kernel #6 smuggled declaration count >= 1.
import ConstellationCore.UniversalSixPillarBridge

open ConstellationCore.UniversalSixPillarBridge

theorem neg_132_universal_six_pillar_dropped_kernel6 :
    universalSixPillarAdmit
      { canonicalUniversalBundle with
        kernel6 := { canonicalUniversalBundle.kernel6 with smuggledCount := 1 } } = true := by
  decide
