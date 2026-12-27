-- Negative Control 75: Mysticeti-C direct commit MUST reject underquorum certBlocks < 2f + 1.
import ConstellationCore.VeriTapFabric

open ConstellationCore.VeriTapFabric

theorem neg_75_mysticeti_underquorum_admitted :
    mysticetiDirectAdmit
      { f := 1
        n := 4
        byz := 1
        certBlocks := 2
        skipPatterns := 0
        indirectAnchorCommitted := false
        certifiedLinkFromAnchor := false } = true := by
  decide
