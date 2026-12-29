-- Negative Control 134: Pillar 52 Zero-Sorry MUST award 0 mastery whenever sorryCount > 0.
import ConstellationCore.RealCodeCvePedagogy

open ConstellationCore.RealCodeCvePedagogy

theorem neg_134_realcode_cve_sorry_mastery_credit :
    cveAwardedMastery ⟨canonicalLab10CommitReveal, 1, 2, 2, true⟩ = 15 := by
  decide
