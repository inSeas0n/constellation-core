import ConstellationCore.PeerLeadV2

-- Hard Negative 80: Superdelegate >= 50% voting power MUST NOT be admitted.
theorem neg_101_peerleadv2_cycle_superdelegate :
    ConstellationCore.PeerLeadV2.peerV2DecenAdmit
      { ConstellationCore.PeerLeadV2.canonDecen with effectiveWeight := 4, totalPeers := 7 } = true := by
  decide
