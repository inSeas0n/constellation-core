/-
  Negative Control 30 (MUST FAIL `lean -DwarningAsError=true`):
  Refutes a false `WireJson.renderJson` parity claim when `expected` is flipped.
-/
import ConstellationCore.WireJson

open ConstellationCore.WireJson.Golden

theorem neg_30_golden_json_row_mismatch :
    renderJson (mkRow "gv-1" "ok" true "[]") = renderJson (mkRow "gv-1" "ok" false "[]") := by
  decide
