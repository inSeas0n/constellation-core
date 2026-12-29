-- Negative Control 81: WasmQuorumCert MUST reject GPLv2-only into Apache-2.0 SPDX license combination.
import ConstellationCore.WasmQuorumCert

open ConstellationCore.WasmQuorumCert

theorem neg_108_wasmquorum_gpl2_apache2_admit :
    sbomBundleAdmit
      { depCount := 12, pinnedDeps := 12, unpatchedCves := 0, cycleCount := 0,
        depLicense := .gpl2Only, targetLicense := .apache2, topoDepthOk := true } = true := by
  decide
