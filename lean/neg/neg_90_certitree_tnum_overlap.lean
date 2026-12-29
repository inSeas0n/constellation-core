-- Negative Control 90: CertiTreeOS eBPF tnumValid MUST reject overlapping known-value and unknown-mask bits.
import ConstellationCore.CertiTreeOS

open ConstellationCore.CertiTreeOS

theorem neg_90_certitree_tnum_overlap :
    tnumValid 8 ⟨3, 1⟩ = true := by
  decide
