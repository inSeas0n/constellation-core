import ConstellationCore.PeerLeadV2

-- Hard Negative 81: Constant-echo 3-class CA_3 MUST NOT be admitted.
theorem neg_102_peerleadv2_ca3_echo_positive :
    ConstellationCore.PeerLeadV2.peerV2LearnAdmit
      { ConstellationCore.PeerLeadV2.canonLearn with c10 := 0, c11 := 0, c12 := 0, c20 := 0, c21 := 0, c22 := 0 } = true := by
  decide
