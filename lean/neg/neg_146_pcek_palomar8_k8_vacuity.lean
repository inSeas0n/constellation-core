-- Negative Control 146: Pillar 53 Palomar 8/8 gate MUST reject nonzero K8 Refuto vacuity count.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_146_pcek_palomar8_k8_vacuity :
    ossPalomar8Admit { canonicalPcekMaster.oss with k8RefutoVacuityCount := 1 } = true := by
  decide
