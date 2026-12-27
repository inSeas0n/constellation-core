/-
  Negative Control 64: Linux EEVDF MUST NOT select the negative-lag `ahead` task (`vruntime=11 > V=10`)
  despite its smallest slice (`slice=1`).
-/
import ConstellationCore.OSKernel

open ConstellationCore.OSKernel

theorem neg_64_oskernel_eevdf_picks_ahead :
    let tBatch : EevdfTask := ⟨1, 1024, 9, 12⟩
    let tInter : EevdfTask := ⟨2, 1024, 10, 2⟩
    let tAhead : EevdfTask := ⟨3, 1024, 11, 1⟩
    pickEevdf [tBatch, tInter, tAhead] = some tAhead := by
  decide
