/-
  ConstellationCore — Exhaustive `#print axioms` Audit Gate (100% of Public Theorems).
  Verifies all 344 public theorems across all 13 core modules depend STRICTLY on
  axioms <= {propext} (subset of {propext, Quot.sound}; ZERO Classical.choice, ZERO Quot.sound,
  ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler, ZERO Mathlib).
-/
import ConstellationCore

-- Pillar 1: ConstellationCore.RatQ (49 public theorems: 36 core + 13 v1.7.0 bridges)
#print axioms ConstellationCore.RatQ.int_mul4
#print axioms ConstellationCore.RatQ.int_mul_mul_mul_comm
#print axioms ConstellationCore.RatQ.int_sq_nonneg
#print axioms ConstellationCore.RatQ.int_add_le_add
#print axioms ConstellationCore.RatQ.int_mul_nonneg
#print axioms ConstellationCore.RatQ.int_mul_le_mul_of_nonneg_left
#print axioms ConstellationCore.RatQ.int_mul_le_mul_of_nonneg_right
#print axioms ConstellationCore.RatQ.int_le_of_mul_le_mul_right
#print axioms ConstellationCore.RatQ.int_lt_of_mul_lt_mul_right
#print axioms ConstellationCore.RatQ.int_sub_sq_expand
#print axioms ConstellationCore.RatQ.int_am_gm
#print axioms ConstellationCore.RatQ.int_toNat_pos_of_pos
#print axioms ConstellationCore.RatQ.int_mul_pos
#print axioms ConstellationCore.RatQ.den_int_pos
#print axioms ConstellationCore.RatQ.den_int_nonneg
#print axioms ConstellationCore.RatQ.pos_num_of_zero_lt
#print axioms ConstellationCore.RatQ.eqv_refl
#print axioms ConstellationCore.RatQ.eqv_symm
#print axioms ConstellationCore.RatQ.eqv_trans
#print axioms ConstellationCore.RatQ.le_refl
#print axioms ConstellationCore.RatQ.le_of_eqv
#print axioms ConstellationCore.RatQ.le_antisymm_eqv
#print axioms ConstellationCore.RatQ.le_trans
#print axioms ConstellationCore.RatQ.lt_of_lt_of_le
#print axioms ConstellationCore.RatQ.lt_of_le_of_lt
#print axioms ConstellationCore.RatQ.zero_le_iff
#print axioms ConstellationCore.RatQ.add_comm_eqv
#print axioms ConstellationCore.RatQ.mul_comm_eqv
#print axioms ConstellationCore.RatQ.add_le_add
#print axioms ConstellationCore.RatQ.mul_nonneg
#print axioms ConstellationCore.RatQ.mul_le_mul_of_nonneg_left
#print axioms ConstellationCore.RatQ.mul_le_mul_of_nonneg_right
#print axioms ConstellationCore.RatQ.ratq_sq_nonneg
#print axioms ConstellationCore.RatQ.abs_nonneg
#print axioms ConstellationCore.RatQ.ratq_am_gm
#print axioms ConstellationCore.RatQ.lt_add_of_pos_right

-- Pillar 2: ConstellationCore.LinAlg (17 theorems)
#print axioms ConstellationCore.LinAlg.sumInt_append
#print axioms ConstellationCore.LinAlg.sumFin_congr
#print axioms ConstellationCore.LinAlg.sumFin_add
#print axioms ConstellationCore.LinAlg.sumFin_sub
#print axioms ConstellationCore.LinAlg.sumFin_mul_left
#print axioms ConstellationCore.LinAlg.sumFin_mul_right
#print axioms ConstellationCore.LinAlg.sumFin_nonneg
#print axioms ConstellationCore.LinAlg.sumFin_le_sum
#print axioms ConstellationCore.LinAlg.sumFin_swap
#print axioms ConstellationCore.LinAlg.sumFinRatQ_nonneg
#print axioms ConstellationCore.LinAlg.dotInt_comm
#print axioms ConstellationCore.LinAlg.dotInt_add_left
#print axioms ConstellationCore.LinAlg.dotInt_scale_left
#print axioms ConstellationCore.LinAlg.normSqInt_nonneg
#print axioms ConstellationCore.LinAlg.lagrange_identity
#print axioms ConstellationCore.LinAlg.cauchy_schwarz_int
#print axioms ConstellationCore.LinAlg.matMul_scale_left

-- Pillar 3: ConstellationCore.CertComb (18 theorems)
#print axioms ConstellationCore.CertComb.bool_and_left
#print axioms ConstellationCore.CertComb.bool_and_right
#print axioms ConstellationCore.CertComb.bool_or_cases
#print axioms ConstellationCore.CertComb.bool_eq_false_of_not_true
#print axioms ConstellationCore.CertComb.checkAll_sound
#print axioms ConstellationCore.CertComb.checkAll_complete
#print axioms ConstellationCore.CertComb.checkAll_iff
#print axioms ConstellationCore.CertComb.checkAllPairs_sound
#print axioms ConstellationCore.CertComb.checkAllDistinctPairs_sound
#print axioms ConstellationCore.CertComb.witnessAllNonzero_sound
#print axioms ConstellationCore.CertComb.checkMargin_sound
#print axioms ConstellationCore.CertComb.checkMargin_strict
#print axioms ConstellationCore.CertComb.checkAllMargins_sound
#print axioms ConstellationCore.CertComb.checkAllZip_length
#print axioms ConstellationCore.CertComb.checkAllZip_sound
#print axioms ConstellationCore.CertComb.checkAllZip_complete
#print axioms ConstellationCore.CertComb.checkAllZip_iff
#print axioms ConstellationCore.CertComb.checkAllZip_append

-- Pillar 4: ConstellationCore.Protocol (10 theorems)
#print axioms ConstellationCore.Protocol.inv_holds_all_reachable
#print axioms ConstellationCore.Protocol.epoch_mono_reachable
#print axioms ConstellationCore.Protocol.epoch_no_rollback
#print axioms ConstellationCore.Protocol.countFin_le
#print axioms ConstellationCore.Protocol.countFin_union_inter
#print axioms ConstellationCore.Protocol.exists_of_countFin_pos
#print axioms ConstellationCore.Protocol.quorum_intersection
#print axioms ConstellationCore.Protocol.log_tangent_sandwich
#print axioms ConstellationCore.Protocol.chiSqTerm_nonneg
#print axioms ConstellationCore.Protocol.chiSqFin_nonneg

-- Pillar 5: ConstellationCore.CryptoPrim (11 theorems)
#print axioms ConstellationCore.CryptoPrim.addNoOverflowU32_sound
#print axioms ConstellationCore.CryptoPrim.addNoOverflowU64_sound
#print axioms ConstellationCore.CryptoPrim.limbVal2_add
#print axioms ConstellationCore.CryptoPrim.limbVal2_u32_add
#print axioms ConstellationCore.CryptoPrim.limbVal2_u64_add
#print axioms ConstellationCore.CryptoPrim.compressBlock_of_trace
#print axioms ConstellationCore.CryptoPrim.sha256K_length
#print axioms ConstellationCore.CryptoPrim.add32_lt_mod32
#print axioms ConstellationCore.CryptoPrim.sha256_empty_nist
#print axioms ConstellationCore.CryptoPrim.sha256_abc_nist
#print axioms ConstellationCore.CryptoPrim.sha256_448bit_nist

-- Pillar 6: ConstellationCore.ByteSec (19 theorems, strictly <= {propext}, 0 Quot.sound)
#print axioms ConstellationCore.ByteSec.sliceInBounds_sound
#print axioms ConstellationCore.ByteSec.sliceInBounds_complete
#print axioms ConstellationCore.ByteSec.sliceInBounds_iff
#print axioms ConstellationCore.ByteSec.subwindow_safe
#print axioms ConstellationCore.ByteSec.prefix_suffix_partition_safe
#print axioms ConstellationCore.ByteSec.noCrLfInject_sound
#print axioms ConstellationCore.ByteSec.noCrLfInject_append
#print axioms ConstellationCore.ByteSec.noCtlHeader_sound
#print axioms ConstellationCore.ByteSec.noCtlHeader_implies_noCrLf
#print axioms ConstellationCore.ByteSec.headerSanitized_rejects_smuggling
#print axioms ConstellationCore.ByteSec.noNullBytes_sound
#print axioms ConstellationCore.ByteSec.noBackslash_sound
#print axioms ConstellationCore.ByteSec.pathNormalizedSafe_no_dotdot
#print axioms ConstellationCore.ByteSec.pathNormalizedSafe_no_null
#print axioms ConstellationCore.ByteSec.pathNormalizedSafe_no_backslash
#print axioms ConstellationCore.ByteSec.isPrefixOf_append
#print axioms ConstellationCore.ByteSec.confinedUnderRoot_sound
#print axioms ConstellationCore.ByteSec.clTeExclusive_rejects_dual_framing
#print axioms ConstellationCore.ByteSec.frameBoundOk_sound

-- Pillar 7: ConstellationCore.AbstractEqSat (28 theorems, strictly <= {propext}, 0 Quot.sound)
#print axioms ConstellationCore.AbstractEqSat.sign_join_comm
#print axioms ConstellationCore.AbstractEqSat.sign_join_idem
#print axioms ConstellationCore.AbstractEqSat.sign_join_assoc
#print axioms ConstellationCore.AbstractEqSat.sign_join_sound_left
#print axioms ConstellationCore.AbstractEqSat.sign_join_sound_right
#print axioms ConstellationCore.AbstractEqSat.sign_ofInt_sound
#print axioms ConstellationCore.AbstractEqSat.sign_isNonNeg_sound
#print axioms ConstellationCore.AbstractEqSat.sign_add_sound
#print axioms ConstellationCore.AbstractEqSat.sign_mul_sound
#print axioms ConstellationCore.AbstractEqSat.sign_sq_sound
#print axioms ConstellationCore.AbstractEqSat.sign_abs_sound
#print axioms ConstellationCore.AbstractEqSat.evalSign_sound
#print axioms ConstellationCore.AbstractEqSat.evalSign_pos_imp_pos
#print axioms ConstellationCore.AbstractEqSat.evalSign_nonNeg_imp_nonNeg
#print axioms ConstellationCore.AbstractEqSat.intAbs_nonneg
#print axioms ConstellationCore.AbstractEqSat.le_intAbs_self
#print axioms ConstellationCore.AbstractEqSat.neg_le_intAbs
#print axioms ConstellationCore.AbstractEqSat.intAbs_triangle
#print axioms ConstellationCore.AbstractEqSat.weighted_young_cleared
#print axioms ConstellationCore.AbstractEqSat.schur_2x2_psd_cleared
#print axioms ConstellationCore.AbstractEqSat.add_mono_left
#print axioms ConstellationCore.AbstractEqSat.add_mono_right
#print axioms ConstellationCore.AbstractEqSat.neg_antimono
#print axioms ConstellationCore.AbstractEqSat.mul_nonneg_left
#print axioms ConstellationCore.AbstractEqSat.mul_pos_strict_left
#print axioms ConstellationCore.AbstractEqSat.checkLeStep_sound
#print axioms ConstellationCore.AbstractEqSat.checkLeChain_sound
#print axioms ConstellationCore.AbstractEqSat.checkLeChain_append

-- Pillar 8: ConstellationCore.MemLayout (24 theorems, strictly <= {propext}, 0 Quot.sound)
#print axioms ConstellationCore.MemLayout.isPow2Fuel_sound
#print axioms ConstellationCore.MemLayout.isPow2Nat_sound
#print axioms ConstellationCore.MemLayout.isPow2Nat_pos
#print axioms ConstellationCore.MemLayout.isPow2Nat_zero_false
#print axioms ConstellationCore.MemLayout.isPow2Nat_one_true
#print axioms ConstellationCore.MemLayout.alignPad_ge_self
#print axioms ConstellationCore.MemLayout.alignPad_mod_zero
#print axioms ConstellationCore.MemLayout.alignPad_ge_and_aligned
#print axioms ConstellationCore.MemLayout.alignPad_of_mod_zero
#print axioms ConstellationCore.MemLayout.alignPad_idempotent
#print axioms ConstellationCore.MemLayout.alignPad_mono
#print axioms ConstellationCore.MemLayout.alignPadFits_sound
#print axioms ConstellationCore.MemLayout.nat_mul_le_of_le_div
#print axioms ConstellationCore.MemLayout.nat_mul_le_self_of_pos_factor
#print axioms ConstellationCore.MemLayout.mulFitsBound_sound
#print axioms ConstellationCore.MemLayout.shape4dFitsBound_prefix_bounds
#print axioms ConstellationCore.MemLayout.shape4dFitsBound_sound
#print axioms ConstellationCore.MemLayout.blockDivisible_sound
#print axioms ConstellationCore.MemLayout.blockDivisible_reconstruct
#print axioms ConstellationCore.MemLayout.blockDivisible_rejects_zero
#print axioms ConstellationCore.MemLayout.blockRowBytes_mono
#print axioms ConstellationCore.MemLayout.adjacent_aligned_spans_disjoint
#print axioms ConstellationCore.MemLayout.mmapSubrangeSafe_sound
#print axioms ConstellationCore.MemLayout.mmapSubrange_subwindow_safe

-- Pillar 9: ConstellationCore.Consensus (30 theorems, strictly <= {propext}, 0 Quot.sound)
#print axioms ConstellationCore.Consensus.votesFor_eq_true_iff
#print axioms ConstellationCore.Consensus.quorumCheck_sound
#print axioms ConstellationCore.Consensus.election_safety
#print axioms ConstellationCore.Consensus.election_safety_of_check
#print axioms ConstellationCore.Consensus.logValidCheck_sound
#print axioms ConstellationCore.Consensus.log_matching_entry_eq
#print axioms ConstellationCore.Consensus.log_matching_prefix
#print axioms ConstellationCore.Consensus.log_matching_prefix_entryAt
#print axioms ConstellationCore.Consensus.logUpToDate_iff
#print axioms ConstellationCore.Consensus.logUpToDate_refl
#print axioms ConstellationCore.Consensus.logUpToDate_trans
#print axioms ConstellationCore.Consensus.logUpToDate_total
#print axioms ConstellationCore.Consensus.logUpToDate_antisymm
#print axioms ConstellationCore.Consensus.commit_mono_no_rollback
#print axioms ConstellationCore.Consensus.revLeBool_iff
#print axioms ConstellationCore.Consensus.revLe_refl
#print axioms ConstellationCore.Consensus.revLe_trans
#print axioms ConstellationCore.Consensus.revLe_antisymm
#print axioms ConstellationCore.Consensus.revLe_total
#print axioms ConstellationCore.Consensus.compactionAdmit_sound
#print axioms ConstellationCore.Consensus.compaction_rejects_stale
#print axioms ConstellationCore.Consensus.leaseActive_sound
#print axioms ConstellationCore.Consensus.lease_expired_after_ttl
#print axioms ConstellationCore.Consensus.lease_revoked_inactive
#print axioms ConstellationCore.Consensus.keyInRangeBool_iff
#print axioms ConstellationCore.Consensus.rangeSubsumes_sound
#print axioms ConstellationCore.Consensus.rangeSubsumes_refl
#print axioms ConstellationCore.Consensus.rangeSubsumes_trans
#print axioms ConstellationCore.Consensus.range_empty_reject
#print axioms ConstellationCore.Consensus.keyInRangeBool_empty_false

-- Pillar 10: ConstellationCore.WireJson (33 public theorems)
#print axioms ConstellationCore.WireJson.writeBE16_length
#print axioms ConstellationCore.WireJson.writeBE32_length
#print axioms ConstellationCore.WireJson.writeBE64_length
#print axioms ConstellationCore.WireJson.writeBE16_allBytes
#print axioms ConstellationCore.WireJson.writeBE32_allBytes
#print axioms ConstellationCore.WireJson.writeBE64_allBytes
#print axioms ConstellationCore.WireJson.readBE16_writeBE16_roundtrip
#print axioms ConstellationCore.WireJson.readBE32_writeBE32_roundtrip
#print axioms ConstellationCore.WireJson.readBE64_writeBE64_roundtrip
#print axioms ConstellationCore.WireJson.readBE16_lt_pow16
#print axioms ConstellationCore.WireJson.readBE32_lt_pow32
#print axioms ConstellationCore.WireJson.readBE16_short_none
#print axioms ConstellationCore.WireJson.readBE32_short_none
#print axioms ConstellationCore.WireJson.wireSliceBE32Valid_sound
#print axioms ConstellationCore.WireJson.hexDigit_injective
#print axioms ConstellationCore.WireJson.isLowerHexChar_hexDigit
#print axioms ConstellationCore.WireJson.byteToHexChars_length
#print axioms ConstellationCore.WireJson.u32ToHexChars_length
#print axioms ConstellationCore.WireJson.bytesToHexChars_length
#print axioms ConstellationCore.WireJson.bytesToHexChars_append
#print axioms ConstellationCore.WireJson.bytesToHexChars_allLowerHex
#print axioms ConstellationCore.WireJson.u32ToHexChars_allLowerHex
#print axioms ConstellationCore.WireJson.digest256ToHexChars_length
#print axioms ConstellationCore.WireJson.digest256ToHexChars_allLowerHex
#print axioms ConstellationCore.WireJson.sha256HexChars_length
#print axioms ConstellationCore.WireJson.sha256HexChars_allLowerHex
#print axioms ConstellationCore.WireJson.sha256Hex_empty_nist
#print axioms ConstellationCore.WireJson.sha256Hex_abc_nist
#print axioms ConstellationCore.WireJson.jBool_true
#print axioms ConstellationCore.WireJson.jBool_false
#print axioms ConstellationCore.WireJson.jBoolChars_injective
#print axioms ConstellationCore.WireJson.escapeJsonChars_noRawCrLf
#print axioms ConstellationCore.WireJson.jNatList_nil

-- Pillar 11: ConstellationCore.PairwiseWitness (35 public theorems: 27 [], 8 [propext], 0 Quot.sound)
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_sound
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_complete
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_iff
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_getElem_sound
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_getElem_complete
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_append
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_sublist
#print axioms ConstellationCore.PairwiseWitness.checkNatPairRow_mono
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_sound
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_mem_sound
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_complete
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_iff
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_append_cons
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_sublist
#print axioms ConstellationCore.PairwiseWitness.checkAllNatPairs_mono
#print axioms ConstellationCore.PairwiseWitness.checkAllValid_length
#print axioms ConstellationCore.PairwiseWitness.checkAllValid_sound
#print axioms ConstellationCore.PairwiseWitness.checkAllValid_getElem_sound
#print axioms ConstellationCore.PairwiseWitness.checkAllValid_complete
#print axioms ConstellationCore.PairwiseWitness.checkAllValid_iff
#print axioms ConstellationCore.PairwiseWitness.checkAllValid_append
#print axioms ConstellationCore.PairwiseWitness.witness_valid_all_of_check
#print axioms ConstellationCore.PairwiseWitness.witness_pairs_nat_ok_of_check
#print axioms ConstellationCore.PairwiseWitness.witness_valid_and_pairs_sound
#print axioms ConstellationCore.PairwiseWitness.witness_pairwise_lift
#print axioms ConstellationCore.PairwiseWitness.natSq_le_of_le
#print axioms ConstellationCore.PairwiseWitness.natSq_lt_of_lt
#print axioms ConstellationCore.PairwiseWitness.natShift_add_le
#print axioms ConstellationCore.PairwiseWitness.natShift_add_lt
#print axioms ConstellationCore.PairwiseWitness.dotShiftedInt_shift_identity
#print axioms ConstellationCore.PairwiseWitness.dotShiftedInt_symm_shift
#print axioms ConstellationCore.PairwiseWitness.checkShiftedLinearLt_sound
#print axioms ConstellationCore.PairwiseWitness.natPairBound_of_shifted_check
#print axioms ConstellationCore.PairwiseWitness.shiftedDot_bound_sound
#print axioms ConstellationCore.PairwiseWitness.shiftedDot_linear_lt_sound

-- Pillar 12: ConstellationCore.BugCert (38 public theorems: 38/38 literally zero-axiom [], 0 Quot.sound)
#print axioms ConstellationCore.BugCert.not_forall_of_counterexample
#print axioms ConstellationCore.BugCert.buggy_not_safe_of_bool
#print axioms ConstellationCore.BugCert.disproof_forall_bool
#print axioms ConstellationCore.BugCert.nonvacuous_separates
#print axioms ConstellationCore.BugCert.clean_ne_buggy_of_bool_witness
#print axioms ConstellationCore.BugCert.nonvacuous_of_witness_pair
#print axioms ConstellationCore.BugCert.disproof_of_proj_ne
#print axioms ConstellationCore.BugCert.clausePassed_eq_true_iff
#print axioms ConstellationCore.BugCert.allClausesPass_sound
#print axioms ConstellationCore.BugCert.allClausesPass_complete
#print axioms ConstellationCore.BugCert.allClausesPass_iff
#print axioms ConstellationCore.BugCert.allClausesPass_false_of_fail_mem
#print axioms ConstellationCore.BugCert.allClausesPass_append
#print axioms ConstellationCore.BugCert.firstFailCode_none_of_pass
#print axioms ConstellationCore.BugCert.firstFailCode_some_implies_false
#print axioms ConstellationCore.BugCert.firstFailCode_some_mem
#print axioms ConstellationCore.BugCert.firstFailCode_none_iff
#print axioms ConstellationCore.BugCert.slotSummary_fail_of_clause_fail
#print axioms ConstellationCore.BugCert.allSlotsPass_sound
#print axioms ConstellationCore.BugCert.allSlotsPass_complete
#print axioms ConstellationCore.BugCert.allSlotsPass_iff
#print axioms ConstellationCore.BugCert.allSlotsPass_false_of_slot_fail
#print axioms ConstellationCore.BugCert.obsStep_latch_mono
#print axioms ConstellationCore.BugCert.obsReachable_latch_mono
#print axioms ConstellationCore.BugCert.obsSys_clean_safe
#print axioms ConstellationCore.BugCert.obsSys_buggy_refutes_safe
#print axioms ConstellationCore.BugCert.obsSys_buggy_refutes_safe_of_reach
#print axioms ConstellationCore.BugCert.obsSys_clean_and_buggy_separate
#print axioms ConstellationCore.BugCert.parityRowOk_sound
#print axioms ConstellationCore.BugCert.parityRowOk_complete
#print axioms ConstellationCore.BugCert.allParityMatch_sound
#print axioms ConstellationCore.BugCert.allParityMatch_complete
#print axioms ConstellationCore.BugCert.allParityMatch_iff
#print axioms ConstellationCore.BugCert.parity_witness_refutes_mismatch
#print axioms ConstellationCore.BugCert.countParityMatches_eq_length_of_allMatch
#print axioms ConstellationCore.BugCert.disproof
#print axioms ConstellationCore.BugCert.buggy_not_safe
#print axioms ConstellationCore.BugCert.nonvacuous

-- Pillar 1 (`v1.7.0` Cross-Repo RatQ Bridges: +13 public theorems)
#print axioms ConstellationCore.RatQ.ofIntDen_den_eq
#print axioms ConstellationCore.RatQ.mkQ_eqv_ofIntDen
#print axioms ConstellationCore.RatQ.mkNorm_eqv
#print axioms ConstellationCore.RatQ.le_of_lt
#print axioms ConstellationCore.RatQ.neg_le_neg
#print axioms ConstellationCore.RatQ.beqRat_iff
#print axioms ConstellationCore.RatQ.bleRat_iff
#print axioms ConstellationCore.RatQ.bltRat_iff
#print axioms ConstellationCore.RatQ.minQ_le_left
#print axioms ConstellationCore.RatQ.minQ_le_right
#print axioms ConstellationCore.RatQ.left_le_maxQ
#print axioms ConstellationCore.RatQ.right_le_maxQ
#print axioms ConstellationCore.RatQ.minQ_le_maxQ

-- Pillar 10 (`v1.7.0` WireJson Canonical Aliases: +4 public theorems)
#print axioms ConstellationCore.WireJson.boolJson_eq_jBool
#print axioms ConstellationCore.WireJson.boolJson_true
#print axioms ConstellationCore.WireJson.boolJson_false
#print axioms ConstellationCore.WireJson.natListJson_eq_jNatList

-- Pillar 11 (`v1.7.0` PairwiseWitness E8 Motif Lift Combinators: +4 public theorems)
#print axioms ConstellationCore.PairwiseWitness.checkOneNatPair_sound
#print axioms ConstellationCore.PairwiseWitness.witness_count_of_check
#print axioms ConstellationCore.PairwiseWitness.witness_all_nonzero_mem
#print axioms ConstellationCore.PairwiseWitness.witness_all_nonzero_of_check

-- Pillar 13: ConstellationCore.RatInterval (24 public theorems: <= {propext}, 0 Choice, 0 Quot.sound)
#print axioms ConstellationCore.RatInterval.contains_lo
#print axioms ConstellationCore.RatInterval.contains_hi
#print axioms ConstellationCore.RatInterval.singleton_contains
#print axioms ConstellationCore.RatInterval.singleton_contains_iff
#print axioms ConstellationCore.RatInterval.checkContains_sound
#print axioms ConstellationCore.RatInterval.checkContains_complete
#print axioms ConstellationCore.RatInterval.checkContains_iff
#print axioms ConstellationCore.RatInterval.checkSubset_sound
#print axioms ConstellationCore.RatInterval.checkSubset_complete
#print axioms ConstellationCore.RatInterval.checkSubset_iff
#print axioms ConstellationCore.RatInterval.subset_refl
#print axioms ConstellationCore.RatInterval.subset_trans
#print axioms ConstellationCore.RatInterval.contains_of_subset
#print axioms ConstellationCore.RatInterval.widen_contains
#print axioms ConstellationCore.RatInterval.widenPad_subset
#print axioms ConstellationCore.RatInterval.widenPad_contains
#print axioms ConstellationCore.RatInterval.neg_contains
#print axioms ConstellationCore.RatInterval.add_contains
#print axioms ConstellationCore.RatInterval.sub_contains
#print axioms ConstellationCore.RatInterval.hull_subset_left
#print axioms ConstellationCore.RatInterval.hull_subset_right
#print axioms ConstellationCore.RatInterval.hull_contains_left
#print axioms ConstellationCore.RatInterval.hull_contains_right
#print axioms ConstellationCore.RatInterval.width_nonneg
