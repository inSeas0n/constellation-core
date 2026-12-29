-- Negative Control 144: Pillar 53 deterministic bytecode VM MUST reject zero-fuel execution as ok.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_144_pcek_vm_zero_fuel_ok :
    pcekVmExec pcekCanonicalProg1 0 = .ok 42 10 := by
  decide
