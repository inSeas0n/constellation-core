import ConstellationCore.CrossPillarFibration

open ConstellationCore.CrossPillarFibration

/-- Negative control: composing a clean sandbox with a host-writing sandbox must NOT pass `sandboxAdmit`. -/
theorem neg_117_cross_pillar_fiber_breach :
    let s1 : ConstellationCore.CoopProof.SandboxEnvelope :=
      { memOuterMiB := 4096, memInnerMiB := 2048, cpuOuterSec := 120, cpuInnerSec := 60,
        landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
        seccompBlockPtraceMount := true, hostWrites := 0 }
    let s2 : ConstellationCore.CoopProof.SandboxEnvelope :=
      { memOuterMiB := 4096, memInnerMiB := 1024, cpuOuterSec := 120, cpuInnerSec := 30,
        landlockRo := true, nnpEnabled := true, seccompBlockSocket := true,
        seccompBlockPtraceMount := true, hostWrites := 1 }
    ConstellationCore.CoopProof.sandboxAdmit (composeSandbox s1 s2) = true := by
  decide
