-- Negative Control 99: Simplex Consensus MUST reject under-quorum finalization (< 2f + 1 without nullification quorum).
import ConstellationCore.FoldWasmProof

open ConstellationCore.FoldWasmProof

theorem neg_99_foldwasm_simplex_underquorum_finalize_admitted :
    simplexAdmit
      { f := 1, n := 4, byz := 1, notarizeVotes := 3, finalizeVotes := 2, nullifyVotes := 1,
        view := 10, nextView := 11, proposalMatchesHash := true } = true := by
  decide
