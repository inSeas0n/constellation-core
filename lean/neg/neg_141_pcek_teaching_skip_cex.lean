-- Negative Control 141: Pillar 53 Teaching Gate MUST award 0 credit when counterexample is skipped.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_141_pcek_teaching_skip_cex :
    pcekTeachingCredit { canonicalPcekBundle.teaching with counterexampleTriggered := false } = 15 := by
  decide
