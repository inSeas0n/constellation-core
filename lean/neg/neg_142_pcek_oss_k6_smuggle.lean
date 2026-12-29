-- Negative Control 142: Pillar 53 Open Source Palomar 7/7 MUST reject Kernel #6 smuggle.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_142_pcek_oss_k6_smuggle :
    ossPalomar7Admit { canonicalPcekBundle.oss with k6SmuggledCount := 1 } = true := by
  decide
