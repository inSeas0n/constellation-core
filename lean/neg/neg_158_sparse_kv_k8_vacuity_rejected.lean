-- Negative Control 158: Pillar 55 MUST reject Refuto K8 vacuity (`k8RefutoVacuous > 0`).
import ConstellationCore.CertifiedSparseKvSkip

open ConstellationCore.CertifiedSparseKvSkip

theorem neg_158_sparse_kv_k8_vacuity_rejected :
    sparseKvSkipAdmit { canonicalSparseKvSkipState with k8RefutoVacuous := 1 } = true := by
  decide
