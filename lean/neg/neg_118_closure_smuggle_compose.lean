import ConstellationCore.CrossPillarFibration

open ConstellationCore.CrossPillarFibration

/-- Negative control: composing a clean Kernel #6 receipt with a smuggled one must NOT pass `evalQedLeafGate`. -/
theorem neg_118_closure_smuggle_compose :
    let q1 : ConstellationCore.TrustedClosure.QedLeafInputs :=
      ⟨36, 36, 0, 0, 0, 0, 0, 12, 100, 1, 1⟩
    let q2 : ConstellationCore.TrustedClosure.QedLeafInputs :=
      ⟨36, 36, 0, 0, 0, 0, 1, 12, 100, 1, 1⟩
    ConstellationCore.TrustedClosure.evalQedLeafGate (composeQedLeaf q1 q2) = true := by
  decide
