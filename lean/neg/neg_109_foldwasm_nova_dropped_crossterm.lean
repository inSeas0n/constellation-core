-- Negative Control 98: Nova Relaxed-R1CS folding MUST reject a dropped cross-term (crossTerm := 0 when T = 1, r = 5).
import ConstellationCore.FoldWasmProof

open ConstellationCore.FoldWasmProof

theorem neg_98_foldwasm_nova_dropped_crossterm_admitted :
    novaVerifyFold
      { a1 := 3, b1 := 5, c1 := 7, u1 := 2, e1 := 1,
        a2 := 2, b2 := 9, c2 := 4, u2 := 4, e2 := 2,
        crossTerm := 0, r := 5, modulus := 97,
        transcriptDigest := 5151, expectedTranscriptDigest := 5151,
        fsDerivedChallenge := 5, domainTag := novaDomainTag } = true := by
  decide
