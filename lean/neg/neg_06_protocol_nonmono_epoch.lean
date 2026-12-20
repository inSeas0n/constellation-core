/-
  Negative Control 06: Refutes decreasing epoch transition under `EpochMono`.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.Protocol

private def rollbackSys : TransSys Nat :=
  { init := fun s => s = 5,
    step := fun s s' => s = 5 ∧ s' = 3 }

theorem neg_protocol_nonmono_epoch : EpochMono rollbackSys (fun s => s) := by
  intro s s' h
  cases h with
  | intro hs hs' =>
    rw [hs, hs']
    decide
