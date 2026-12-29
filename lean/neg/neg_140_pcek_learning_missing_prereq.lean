-- Negative Control 140: Pillar 53 Learning Mastery MUST reject missing prerequisite bit.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_140_pcek_learning_missing_prereq :
    learningMasteryAdmit { canonicalPcekBundle.learning with masteredMask := 3 } = true := by
  decide
