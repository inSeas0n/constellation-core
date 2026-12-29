-- Negative Control: VeriWorldControl osSafeAdmit MUST reject nonzero dirtyCaps
import ConstellationCore.VeriWorldControl

theorem neg_veriworld_dirty_caps_admit :
    ConstellationCore.VeriWorldControl.osSafeAdmit
      { ConstellationCore.VeriWorldControl.canonicalBundle.os with dirtyCaps := 1 } 7 5 = true := by
  decide
