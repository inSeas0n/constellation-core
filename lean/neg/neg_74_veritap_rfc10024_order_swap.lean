-- Negative Control 74: RFC 10024 X25519MLKEM768 MUST reject classicalFirst concatenation order swap.
import ConstellationCore.VeriTapFabric

open ConstellationCore.VeriTapFabric

theorem neg_74_rfc10024_order_swap_admitted :
    verifyHybridKem
      { suite := .x25519MLKEM768
        concatOrder := .classicalFirst
        pqShareBytes := 32
        clShareBytes := 32
        outputBytes := 64
        clAllZero := false
        transcriptBoundHkdf := true
        pqUnbroken := true
        clUnbroken := true } = true := by
  decide
