/-
  Negative Control 52: WireJson.Golden.jRatListChars MUST reject a non-empty RatQ list claiming empty JSON array `[]`.
-/
import ConstellationCore.WireJson

open ConstellationCore

theorem neg_52_wirejson_jratlist_nonempty_claims_empty :
    WireJson.Golden.jRatListChars [RatQ.zero] = ['[', ']'] := by
  decide
