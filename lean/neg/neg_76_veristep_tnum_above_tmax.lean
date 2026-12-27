-- Negative Control 76: eBPF Theorem 4.2 MUST reject interval strictly above t_max (lo >= t_max).
import ConstellationCore.VeriStepFabric

open ConstellationCore.VeriStepFabric

theorem neg_76_tnum_above_tmax_admitted :
    tnumIntersectsInterval 4 4 0 5 10 = true := by
  decide
