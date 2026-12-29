-- Negative Control 76: CertiTreeOS eBPF tnumValid MUST reject overlapping known-value and unknown-mask bits.
import ConstellationCore.CertiTreeOS

open ConstellationCore.CertiTreeOS

theorem neg_76_certitree_tnum_overlap_admitted :
    tnumValid 8 ⟨3, 1⟩ = true := by
  decide
