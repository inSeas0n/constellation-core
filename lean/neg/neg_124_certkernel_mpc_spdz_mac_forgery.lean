import ConstellationCore.CertKernelMPC

-- Negative control: forged SPDZ share offset delta=1 cannot pass global-MAC check modulo M_61.
theorem neg_124_certkernel_mpc_spdz_mac_forgery :
    ConstellationCore.CertKernelMPC.spdzMacCheck
      ConstellationCore.CertKernelMPC.M61 37 101
      ((37 * 100) % ConstellationCore.CertKernelMPC.M61) = true := by
  decide
