-- Negative Control 100: SLSA v1.0 Build L3 MUST reject any unverified dependency (unverifiedDeps := 1).
import ConstellationCore.FoldWasmProof

open ConstellationCore.FoldWasmProof

theorem neg_100_foldwasm_slsa_unverified_dep_admitted :
    slsaL3Admit
      { builderId := 3001, pinnedBuilderId := 3001, internalParamsIsolated := true,
        unverifiedDeps := 1, subjectDigest := 998877, expectedSubjectDigest := 998877,
        provenanceSigned := true, hermeticNetworkOff := true } = true := by
  decide
