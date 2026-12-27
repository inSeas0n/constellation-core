/-
  Negative Control 51: WireJson.Golden.jsonStrChars MUST reject unescaped interior double-quote output.
-/
import ConstellationCore.WireJson

open ConstellationCore.WireJson.Golden

theorem neg_51_wirejson_jsonstr_unescaped_quote :
    jsonStrChars ['a', '"', 'b'] = ['"', 'a', '"', 'b', '"'] := by
  decide
