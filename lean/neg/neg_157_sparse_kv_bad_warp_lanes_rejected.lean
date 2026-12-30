-- Negative Control 157: Pillar 55 MUST reject non-32-lane warp geometry (`warpLaneCount != 32`).
import ConstellationCore.CertifiedSparseKvSkip

open ConstellationCore.CertifiedSparseKvSkip

theorem neg_157_sparse_kv_bad_warp_lanes_rejected :
    sparseKvSkipAdmit { canonicalSparseKvSkipState with warpLaneCount := 16 } = true := by
  decide
