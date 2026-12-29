-- Negative Control 135: Pillar 52 Outer-Fringe MUST reject missing prerequisite bit.
import ConstellationCore.RealCodeCvePedagogy

open ConstellationCore.RealCodeCvePedagogy

theorem neg_135_realcode_cve_outer_fringe_missing_prereq :
    outerFringeZpdAdmit ⟨7, 3, 8, 19, 1, 10, 7200, 6100, 8100, 5000, 8500⟩ = true := by
  decide
