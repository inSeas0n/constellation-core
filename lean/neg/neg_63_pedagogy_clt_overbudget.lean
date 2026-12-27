/-
  Negative Control 63: Cognitive Load Theory working-memory budget `5 + 3 + 2 = 10 > 9` MUST fail
  `PedagogyDSR.cltBudgetOk`.
-/
import ConstellationCore.PedagogyDSR

open ConstellationCore
open ConstellationCore.PedagogyDSR

theorem neg_63_pedagogy_clt_overbudget :
    cltBudgetOk (RatQ.ofInt 5) (RatQ.ofInt 3) (RatQ.ofInt 2) (RatQ.ofInt 9) = true := by
  decide
