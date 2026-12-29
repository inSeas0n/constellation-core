-- Negative Control 136: Pillar 52 TUF Snapshot Pin MUST reject version rollback (newVer <= prevVer).
import ConstellationCore.RealCodeCvePedagogy

open ConstellationCore.RealCodeCvePedagogy

theorem neg_136_realcode_cve_tuf_rollback_admit :
    tufSnapshotPinOk 12 12 2000 1500 true = true := by
  decide
