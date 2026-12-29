-- Negative Control 98: PeerLeadFabric MUST refute positive co-agreement surplus for a constant-echo peer (c00 = 0, c01 = 0).
import ConstellationCore.PeerLeadFabric

open ConstellationCore.PeerLeadFabric

theorem neg_104_peerlead_echo_surplus_pos :
    (0 : Int) < caSurplusRaw 0 0 12 18 := by
  decide
