/-
  Negative Control 40: GaloisControl.maskLeBool must reject full target mask against empty control set.
-/
import ConstellationCore.GaloisControl

open ConstellationCore.GaloisControl

theorem neg_40_galois_control_uncovered_target :
    let rel : Fin 2 → Fin 2 → Bool := fun c t => decide (c.val = t.val)
    maskLeBool (fun _ : Fin 2 => true) (galoisAlpha rel (fun _ : Fin 2 => false)) = true := by
  decide
