-- Negative Control 151: Pillar 54 Palomar K8 gate MUST reject nonzero K8 Refuto vacuity count.
import ConstellationCore.ProofCarryingPqcAttest

open ConstellationCore.ProofCarryingPqcAttest

theorem neg_151_pqc_k8_vacuity_rejected :
    pqcAttestAdmit { canonicalPqcAttestState with k8RefutoVacuous := 1 } = true := by
  decide
