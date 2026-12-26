/-
  Bench16_CapFlow — ConstellationCore consumer proof for bounded capability lattice,
  policy monotonicity, and strict-pc trusted-trace noninterference.
-/
import ConstellationCore.CapFlow

namespace ReplayBench.Bench16

open ConstellationCore.CapFlow

theorem bench16_capflow_strict_pc_cert {α : Type u}
    (pc1 pc2 c1 c2 v : Cap) (req : ReaderMask) (p : α)
    (tr1 tr2 : List (TaggedEvent α))
    (hallow : policyAllows (capJoin c1 c2) req = true)
    (hinv : StrictPcTraceInv pc1 pc2 tr1 tr2)
    (hpc1 : pc1.taint = .untrusted) :
    policyAllows c1 req = true ∧
    policyAllows c2 req = true ∧
    filterTrustedEvents (tr1 ++ [⟨modeCap .strictPc pc1 v, p⟩]) = filterTrustedEvents tr2 :=
  let ⟨h1, h2⟩ := policyAllows_monotone_join c1 c2 req hallow
  ⟨h1, h2, strictPcTraceInv_implies_trusted_trace_eq
    (strictPcTraceInv_emit_untrusted_left pc1 pc2 v p tr1 tr2 hinv hpc1)⟩

end ReplayBench.Bench16
