import ConstellationCore.CertComb

open ConstellationCore
open ConstellationCore.CertComb

-- NEG-49 (v2.3.0): Claiming `containsNat 9 [1, 3, 5, 7] = true` MUST fail.
theorem neg_49_certcomb_containsnat_absent :
    CertComb.containsNat 9 [1, 3, 5, 7] = true := by
  decide
