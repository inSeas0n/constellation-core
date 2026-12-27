/-
  Negative Control 53: WireJson.Golden.goldenVectorsNonEmpty MUST reject an empty fixture list claiming non-empty.
-/
import ConstellationCore.WireJson

open ConstellationCore.WireJson.Golden

theorem neg_53_wirejson_goldenvectors_empty_claims_nonempty :
    goldenVectorsNonEmpty ([] : List GoldenVector) = true := by
  decide
