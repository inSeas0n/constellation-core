/-
  ReplayBench 09 (Consumer using ConstellationCore.Consensus):
  Proves Raft election safety, log-matching prefix agreement, lexicographic up-to-date
  transitivity, commit monotonicity, MVCC compaction admission & stale rejection,
  lease TTL expiry, and RBAC half-open key-range containment in one compact consumer proof.
-/
import ConstellationCore.Consensus

namespace ReplayBench.Bench09

open ConstellationCore.Protocol
open ConstellationCore.Consensus

theorem consumer_consensus_kv_guard
    {n q : Nat} (vr : VoteRecord n) (c1 c2 : Nat)
    (hq1 : quorumCheck vr c1 q = true) (hq2 : quorumCheck vr c2 q = true)
    (hist : LogHistory) (log1 log2 : List LogEntry)
    (hv1 : LogValid hist log1) (hv2 : LogValid hist log2)
    {idx : Nat} (h1 : idx < log1.length) (h2 : idx < log2.length)
    (hterm : log1[idx].term = log2[idx].term)
    (p1 p2 p3 : LogPos) (hp12 : logUpToDate p1 p2 = true) (hp23 : logUpToDate p2 p3 = true)
    (compacted goodRev staleRev : RevPair)
    (hadm : compactionAdmit compacted goodRev = true) (hstale : revLt staleRev compacted)
    (ls : LeaseState) (nowTick : Nat) (hexp : ls.grantTick + ls.ttl ≤ nowTick)
    (outer inner : KeyRange) (hsub : rangeSubsumes outer inner = true) (k : Nat) (hk : keyInRange inner k) :
    c1 = c2 ∧
    (∀ (j : Nat) (hj : j ≤ idx),
      log1[j]'(Nat.lt_of_le_of_lt hj h1) = log2[j]'(Nat.lt_of_le_of_lt hj h2)) ∧
    logUpToDate p1 p3 = true ∧
    revLe compacted goodRev ∧
    compactionAdmit compacted staleRev = false ∧
    leaseActive ls nowTick = false ∧
    keyInRange outer k :=
  ⟨election_safety_of_check vr c1 c2 hq1 hq2,
   log_matching_prefix hist log1 log2 hv1 hv2 h1 h2 hterm,
   logUpToDate_trans hp12 hp23,
   compactionAdmit_sound compacted goodRev hadm,
   compaction_rejects_stale compacted staleRev hstale,
   lease_expired_after_ttl ls nowTick hexp,
   rangeSubsumes_sound outer inner hsub k hk⟩

end ReplayBench.Bench09
