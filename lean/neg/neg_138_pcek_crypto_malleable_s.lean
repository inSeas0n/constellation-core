-- Negative Control 138: Pillar 53 Crypto Receipt MUST reject malleable Ed25519 scalar s.
import ConstellationCore.ProofCarryingExecKernel

open ConstellationCore.ProofCarryingExecKernel

theorem neg_138_pcek_crypto_malleable_s :
    cryptoReceiptAdmit { canonicalPcekBundle.crypto with sCanonical := false } = true := by
  decide
