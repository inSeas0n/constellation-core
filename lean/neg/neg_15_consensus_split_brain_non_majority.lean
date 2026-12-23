/-
  Negative Control 15: Attempts to certify a split-brain non-majority vote tally
  (2 of 5 cluster nodes voting for candidate 1 against quorum threshold 3)
  via `ConstellationCore.Consensus.quorumCheck`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.Consensus

private def splitVoteRecord : VoteRecord 5 :=
  { term := 7,
    votedFor := fun v =>
      if v.val < 2 then some 1
      else if v.val < 4 then some 2
      else none }

theorem neg_consensus_split_brain_non_majority :
    quorumCheck splitVoteRecord 1 3 = true := by
  decide
