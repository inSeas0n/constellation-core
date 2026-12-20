/-
  ReplayBench 03 (Consumer using ConstellationCore.CertComb):
  Proves witness non-zero and strict rational margin soundness over a concrete table.
-/
import ConstellationCore.CertComb

namespace ReplayBench.Bench03

open ConstellationCore
open ConstellationCore.CertComb

def witnessTable : List Int := [5, -3, 17, -11, 29]
def gapEps : RatQ := ⟨1, 8, by decide⟩
def marginTable : List (RatQ × RatQ) :=
  [(⟨1, 3, by decide⟩, ⟨1, 2, by decide⟩), (⟨2, 5, by decide⟩, ⟨3, 4, by decide⟩)]

theorem consumer_cert_table_sound :
    (∀ x, x ∈ witnessTable → x ≠ 0) ∧
    (∀ pr, pr ∈ marginTable → RatQ.lt pr.1 pr.2) := by
  refine ⟨witnessAllNonzero_sound witnessTable rfl, ?_⟩
  intro pr hmem
  have hm := checkAllMargins_sound gapEps marginTable rfl pr hmem
  exact checkMargin_strict (decide_eq_true hm) (by decide : RatQ.lt RatQ.zero gapEps)

end ReplayBench.Bench03
