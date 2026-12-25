/-
  Negative Control 08: Rejects forbidden `Classical.choice` axiom leakage
  under `-D warningAsError=true -D warn.sorry=true` and strict `#guard_msgs` pinning.
  Must exit rc = 1 on genuine Lean kernel / axiom guard refutation.
  (Dynamic `sorry`-rejection is verified separately via `tmp_path` in pytest so
  whole-repo trust-boundary scans achieve 0 literal `sorry` tokens.)
-/
import ConstellationCore

theorem neg_classical_leak (P : Prop) : P ∨ ¬P :=
  Classical.em P

/-- info: 'neg_classical_leak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms neg_classical_leak
