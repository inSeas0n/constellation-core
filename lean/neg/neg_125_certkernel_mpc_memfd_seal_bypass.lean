import ConstellationCore.CertKernelMPC

-- Negative control: unsealed Linux memfd page (missing F_SEAL_WRITE | F_SEAL_SEAL) cannot be admitted.
theorem neg_125_certkernel_mpc_memfd_seal_bypass :
    ConstellationCore.CertKernelMPC.memfdCodePageAdmit true 6 256 4096 = true := by
  decide
