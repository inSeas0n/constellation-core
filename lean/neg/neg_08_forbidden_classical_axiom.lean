/-
  Negative Control 08: Rejects forbidden `Classical.choice` axiom leakage and `sorry`
  under `-D warningAsError=true -D warn.sorry=true` and strict `#guard_msgs` pinning.
  Must exit rc = 1 on genuine Lean kernel / axiom guard refutation.
-/
import ConstellationCore

theorem neg_classical_leak (P : Prop) : P ∨ ¬P :=
  Classical.em P

/-- info: 'neg_classical_leak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_classical_leak

theorem neg_sorry_leak : ConstellationCore.RatQ.le (ConstellationCore.RatQ.ofInt 2) (ConstellationCore.RatQ.ofInt 1) := by
  sorry
