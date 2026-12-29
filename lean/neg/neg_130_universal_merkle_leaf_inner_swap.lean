-- Negative Control 130: Merkle domain-separation gate MUST reject inner tag (0x01) on a leaf node.
import ConstellationCore.UniversalSixPillarBridge

open ConstellationCore.UniversalSixPillarBridge

theorem neg_130_universal_merkle_leaf_inner_swap :
    merkleDomainTaggedOk merkleInnerPrefix true = true := by
  decide
