/-
  Negative Control 47: WireJson.Golden.jRatChars MUST reject conflating negative `-1/2` with positive `+1/2` (bad sign dropped).
-/
import ConstellationCore.WireJson

open ConstellationCore

theorem neg_47_wirejson_jrat_bad_sign_format :
    WireJson.Golden.jRatChars (RatQ.mkQ (-1) 2) = WireJson.Golden.jRatChars (RatQ.mkQ 1 2) := by
  decide
