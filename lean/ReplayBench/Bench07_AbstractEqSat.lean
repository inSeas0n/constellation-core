/-
  ReplayBench 07 (Consumer using ConstellationCore.AbstractEqSat):
  Proves flow-sensitive Sign abstract-interpretation soundness, cleared-denominator 2x2 Schur PSD,
  weighted Young inequality, and transitive preorder e-graph chain certification in a compact proof.
-/
import ConstellationCore.AbstractEqSat

namespace ReplayBench.Bench07

open ConstellationCore.AbstractEqSat

theorem consumer_abstract_eqsat_guard
    (ctx : Nat → Sign) (env : Nat → Int) (hctx : CtxSound ctx env)
    (start : ATerm) (steps : List ATerm) (hchain : checkLeChain ctx start steps = true)
    (a b c x y eps : Int) (ha : 0 < a) (hdet : 0 ≤ a * c - b * b) :
    evalTerm env start ≤ evalTerm env (lastTerm start steps) ∧
    0 ≤ a * (x * x) + 2 * b * x * y + c * (y * y) ∧
    2 * eps * x * y ≤ eps * eps * (x * x) + y * y ∧
    intAbs (x + y) ≤ intAbs x + intAbs y :=
  ⟨checkLeChain_sound ctx env hctx steps start hchain,
   schur_2x2_psd_cleared ha hdet x y,
   weighted_young_cleared eps x y,
   intAbs_triangle x y⟩

end ReplayBench.Bench07
