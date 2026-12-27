/-
  Negative Control 67: At `n = 3f` (`n = 3, f = 1`), two quorums of size `2f = 2` (`{0,1}` and `{1,2}`)
  can intersect ONLY on the single Byzantine validator `1`, yielding `0` honest intersection nodes.
-/
import ConstellationCore.DecentralizedCRDT

open ConstellationCore.DecentralizedCRDT

theorem neg_67_decentralized_bft_3f_splitbrain :
    let q1 : Fin 3 → Bool := fun i => decide (i.val < 2)
    let q2 : Fin 3 → Bool := fun i => decide (0 < i.val)
    let honest : Fin 3 → Bool := fun i => decide (i.val ≠ 1)
    0 < countFin (fun i => q1 i && q2 i && honest i) := by
  decide
