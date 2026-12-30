-- Negative Control 149: Pillar 54 M4 d=10 Barrett bias 1664 MUST NOT equal exact at x=2079.
import ConstellationCore.ProofCarryingPqcAttest

open ConstellationCore.ProofCarryingPqcAttest

theorem neg_149_pqc_barrett_bias_2079_rejected :
    (((2079 * 2 ^ 10 + 1664) * 1290167) / (2 ^ 32)) % (2 ^ 10) = pqcCompressExact .d10 2079 := by
  decide
