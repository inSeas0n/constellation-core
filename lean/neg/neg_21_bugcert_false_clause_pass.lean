/-
  Negative Control 21: Attempts to certify `allClausesPass` as `true` when clause 2 fails
  with error code `403`. Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.BugCert

theorem neg_bugcert_false_clause_pass :
    allClausesPass [ClauseResult.pass, ClauseResult.fail 403, ClauseResult.pass] = true := by
  decide
