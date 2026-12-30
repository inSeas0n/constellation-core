-- Negative Control 148: Pillar 54 FIPS 203 s7.2 ByteDecode_12 MUST reject coefficient 3329.
import ConstellationCore.ProofCarryingPqcAttest

open ConstellationCore.ProofCarryingPqcAttest

theorem neg_148_pqc_noncanon_ek_3329_rejected :
    pqcEkAllCanonicalB [0, 3329] = true := by
  decide
