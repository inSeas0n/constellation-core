/-
  Negative Control 16: Attempts to admit a stale pre-compaction MVCC revision
  `(main=9, sub=99)` below compaction floor `(main=10, sub=0)` via
  `ConstellationCore.Consensus.compactionAdmit`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.Consensus

theorem neg_consensus_stale_pre_compaction :
    compactionAdmit ⟨10, 0⟩ ⟨9, 99⟩ = true := by
  decide
