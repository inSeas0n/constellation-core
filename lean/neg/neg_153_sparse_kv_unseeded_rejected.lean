-- Negative Control 153: Pillar 55 MUST reject unseeded local Split-K max (`seedIsSubset = false`).
import ConstellationCore.CertifiedSparseKvSkip

open ConstellationCore.CertifiedSparseKvSkip

theorem neg_153_sparse_kv_unseeded_rejected :
    sparseKvSkipAdmit { canonicalSparseKvSkipState with seedIsSubset := false } = true := by
  decide
