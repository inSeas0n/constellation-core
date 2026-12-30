-- Negative Control 154: Pillar 55 MUST reject existential GQA skipping (`gqaAllHeadsDominated = false`).
import ConstellationCore.CertifiedSparseKvSkip

open ConstellationCore.CertifiedSparseKvSkip

theorem neg_154_sparse_kv_existential_gqa_rejected :
    sparseKvSkipAdmit { canonicalSparseKvSkipState with gqaAllHeadsDominated := false } = true := by
  decide
