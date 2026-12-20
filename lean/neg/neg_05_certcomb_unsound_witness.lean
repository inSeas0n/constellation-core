/-
  Negative Control 05: Refutes `checkAll` accepting a witness list containing a failing element.
  Must exit rc = 1 on genuine Lean kernel refutation.
-/
import ConstellationCore

open ConstellationCore.CertComb

theorem neg_certcomb_unsound_witness :
    checkAll (fun x : Int => decide (0 < x)) [3, -1, 5] = true := by
  decide
