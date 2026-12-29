import ConstellationCore.GrandSynthesis

open ConstellationCore.GrandSynthesis

/-- Negative control: smuggling 1 Kernel #6 constant must NOT admit `grandSynthesisAdmit`. -/
theorem neg_120_grand_synthesis_oss_smuggle :
    let b := canonicalGrandBundle
    grandSynthesisAdmit { b with ossKernel6 := { b.ossKernel6 with smuggledCount := 1 } } = true := by
  decide
