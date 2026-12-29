/-
  Negative Control 98: Pillar 36 VeriRefine — NIST FIPS 204 ML-DSA `z >= gamma1 - beta` Leak Rejected.
  MUST fail `lake env lean` with exit code 1 (genuine kernel refutation via `decide`).
-/
import ConstellationCore.VeriRefine

open ConstellationCore.VeriRefine

theorem neg_114_verirefine_mldsa_z_exceeds_bound :
    mldsaRejectAdmit
      { y := 130950, cs1 := 50, z := 131000, gamma1 := 131072, beta := 78,
        r0 := 1200, gamma2 := 95232, ct0 := 4000, hintWt := 12, omega := 80 } = true := by
  decide
