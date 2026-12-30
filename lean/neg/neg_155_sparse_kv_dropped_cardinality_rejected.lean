-- Negative Control 155: Pillar 55 MUST reject dropped `N_skip` cardinality factor.
import ConstellationCore.CertifiedSparseKvSkip

open ConstellationCore.CertifiedSparseKvSkip

theorem neg_155_sparse_kv_dropped_cardinality_rejected :
    sparseKvSkipAdmit { canonicalSparseKvSkipState with cardinalityCounted := false } = true := by
  decide
