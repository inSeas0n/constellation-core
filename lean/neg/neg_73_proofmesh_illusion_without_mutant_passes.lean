-- Negative Control 73: ProofMesh mastery gain CANNOT be positive when mutantCaught = false.
import ConstellationCore.ProofMesh

open ConstellationCore.ProofMesh

theorem neg_73_mastery_illusion_passes :
    0 < boundedMasteryGain false 15 20 := by
  decide
