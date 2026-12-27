/-
  Negative Control 66: An interleaved concurrent block sequence `[r1, r2, r1, r2]` MUST fail
  `DecentralizedCRDT.noInterleave`.
-/
import ConstellationCore.DecentralizedCRDT

open ConstellationCore.DecentralizedCRDT

theorem neg_66_decentralized_crdt_interleaved :
    noInterleave 1 2 false [⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩] = true := by
  decide
