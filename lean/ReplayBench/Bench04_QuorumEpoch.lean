/-
  ReplayBench 04 (Consumer using ConstellationCore.Protocol):
  Proves consensus epoch anti-rollback AND quorum intersection safety in one theorem.
-/
import ConstellationCore.Protocol

namespace ReplayBench.Bench04

open ConstellationCore.Protocol

theorem consumer_consensus_safety {S : Type} (sys : TransSys S) (epoch : S → Nat)
    (hmono : EpochMono sys epoch) {s0 s : S} (hr : ReachableFrom sys s0 s)
    {n q : Nat} (Q1 Q2 : Fin n → Bool)
    (h1 : q ≤ countFin Q1) (h2 : q ≤ countFin Q2) (hmaj : n < 2 * q) :
    (¬ (epoch s < epoch s0)) ∧ (∃ v : Fin n, Q1 v = true ∧ Q2 v = true) :=
  ⟨fun hlt => epoch_no_rollback sys epoch hmono hr hlt, quorum_intersection Q1 Q2 h1 h2 hmaj⟩

end ReplayBench.Bench04
