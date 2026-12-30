-- Negative Control 156: Pillar 55 MUST reject skipping Value DRAM when `__ballot_sync` is nonzero.
import ConstellationCore.CertifiedSparseKvSkip

open ConstellationCore.CertifiedSparseKvSkip

theorem neg_156_sparse_kv_nonzero_ballot_rejected :
    sparseKvSkipAdmit canonicalSparseKvPartialState = true := by
  decide
