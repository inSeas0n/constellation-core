/-
  Negative Control 62: Unclamped post-lapse stability (`27/10`) exceeds prior stability (`2`),
  demonstrating why `PedagogyDSR.fsrsPostLapseStability` requires the hard `min(S, S_raw)` clamp.
-/
import ConstellationCore.PedagogyDSR

open ConstellationCore
open ConstellationCore.PedagogyDSR

theorem neg_62_pedagogy_unclamped_lapse_le :
    RatQ.bleRat (RatQ.mkQ 27 10) (RatQ.ofInt 2) = true := by
  decide
