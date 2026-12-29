/-
  Negative Control 97: Pillar 36 VeriRefine — Alive2 `add nsw` Unsound at `INT8_MAX = 127`.
  MUST fail `lake env lean` with exit code 1 (genuine kernel refutation via `decide`).
-/
import ConstellationCore.VeriRefine

open ConstellationCore.VeriRefine

theorem neg_113_verirefine_alive2_nsw_unsound :
    alive2NswAdmit { x := 127, sumVal := -128, tgtNonPoison := true, tgtVal := true } = true := by
  decide
