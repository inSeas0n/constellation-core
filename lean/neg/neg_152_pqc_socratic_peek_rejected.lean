-- Negative Control 152: Pillar 54 anti-peek Socratic gate MUST reject peeked attempts.
import ConstellationCore.ProofCarryingPqcAttest

open ConstellationCore.ProofCarryingPqcAttest

theorem neg_152_pqc_socratic_peek_rejected :
    pqcSocraticCredit { committedBeforeReveal := true, peekedBeforeCommit := true, answerCorrect := true, prereqsMastered := true } = true := by
  decide
