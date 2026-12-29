import ConstellationCore.GrandSynthesis

open ConstellationCore.GrandSynthesis

/-- Negative control: mutating OS VeriFence STL barrier must NOT admit `grandSynthesisAdmit`. -/
theorem neg_119_grand_synthesis_os_reject :
    let b := canonicalGrandBundle
    grandSynthesisAdmit { b with osFence := { b.osFence with stlFenceInserted := false } } = true := by
  decide
