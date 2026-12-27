#!/usr/bin/env python3
"""Differential verifier for ConstellationCore golden vectors.

Independently checks `artifacts/golden_vectors.json` emitted by Lean 4.37.0
(`lean/EmitGoldenVectors.lean`) bit-for-bit against Python `fractions.Fraction`
and NIST FIPS 180-4 `hashlib.sha256`. Fails closed (`rc = 1`) on any mismatch.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import struct
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


def _to_fraction(obj: dict[str, Any], label: str) -> Fraction:
    num = obj.get("num")
    den = obj.get("den")
    if not isinstance(num, int) or isinstance(num, bool):
        raise ValueError(f"{label}: invalid num {num!r}")
    if not isinstance(den, int) or isinstance(den, bool) or den <= 0:
        raise ValueError(f"{label}: invalid non-positive den {den!r}")
    return Fraction(num, den)


def _py_has_dotdot_seg(bs: list[int]) -> bool:
    """Independent Python oracle for POSIX/URL `..` path-traversal segment detection."""
    seg: list[int] = []
    for b in bs:
        if b in (47, 92):
            if seg == [46, 46]:
                return True
            seg = []
        else:
            seg.append(b)
    return seg == [46, 46]


def _py_path_safe(bs: list[int]) -> bool:
    return (
        all(0 <= b <= 255 for b in bs)
        and (0 not in bs)
        and (92 not in bs)
        and not _py_has_dotdot_seg(bs)
    )


def verify_payload(data: dict[str, Any]) -> dict[str, int]:
    """Verify all 17 pillars + v1.8.0–v2.1.0 bridges (103 vectors) in golden_vectors.json; raise ValueError on mismatch."""
    if data.get("schema") != "constellation_core.golden_vectors.v1":
        raise ValueError(f"Unexpected schema: {data.get('schema')!r}")
    if data.get("lean_toolchain") != "leanprover/lean4:v4.37.0":
        raise ValueError(f"Unexpected lean_toolchain: {data.get('lean_toolchain')!r}")

    # 1. RatQ differential verification against exact fractions.Fraction
    ratq_cases = data.get("ratq_cases", [])
    if len(ratq_cases) < 5:
        raise ValueError(f"Expected >= 5 ratq_cases, got {len(ratq_cases)}")
    for case in ratq_cases:
        name = str(case["name"])
        fa = _to_fraction(case["a"], f"{name}.a")
        fb = _to_fraction(case["b"], f"{name}.b")
        checks = [
            ("add", _to_fraction(case["add"], f"{name}.add"), fa + fb),
            ("sub", _to_fraction(case["sub"], f"{name}.sub"), fa - fb),
            ("mul", _to_fraction(case["mul"], f"{name}.mul"), fa * fb),
            ("sq_a", _to_fraction(case["sq_a"], f"{name}.sq_a"), fa * fa),
            ("abs_a", _to_fraction(case["abs_a"], f"{name}.abs_a"), abs(fa)),
        ]
        for field, got, expected in checks:
            if got != expected:
                raise ValueError(f"RATQ_MISMATCH[{name}.{field}]: got {got} != expected {expected}")
        for field, expected_bool in (
            ("le", fa <= fb),
            ("lt", fa < fb),
            ("eqv", fa == fb),
        ):
            if case[field] is not expected_bool:
                raise ValueError(
                    f"RATQ_BOOL_MISMATCH[{name}.{field}]: got {case[field]!r} != {expected_bool!r}"
                )

    # 2. LinAlg differential verification against exact Python arbitrary-precision Int
    linalg_cases = data.get("linalg_cases", [])
    if len(linalg_cases) < 4:
        raise ValueError(f"Expected >= 4 linalg_cases, got {len(linalg_cases)}")
    for case in linalg_cases:
        name = str(case["name"])
        u: list[int] = [int(x) for x in case["u"]]
        v: list[int] = [int(x) for x in case["v"]]
        exp_add = [a + b for a, b in zip(u, v, strict=True)]
        exp_dot = sum(a * b for a, b in zip(u, v, strict=True))
        exp_nu = sum(a * a for a in u)
        exp_nv = sum(b * b for b in v)
        exp_margin = exp_nu * exp_nv - exp_dot * exp_dot
        if exp_margin < 0:
            raise ValueError(f"LINALG_CAUCHY_VIOLATION[{name}]: margin={exp_margin}")
        if case["vec_add"] != exp_add:
            raise ValueError(f"LINALG_MISMATCH[{name}.vec_add]: {case['vec_add']} != {exp_add}")
        if case["dot"] != exp_dot:
            raise ValueError(f"LINALG_MISMATCH[{name}.dot]: {case['dot']} != {exp_dot}")
        if case["norm_sq_u"] != exp_nu:
            raise ValueError(f"LINALG_MISMATCH[{name}.norm_sq_u]: {case['norm_sq_u']} != {exp_nu}")
        if case["norm_sq_v"] != exp_nv:
            raise ValueError(f"LINALG_MISMATCH[{name}.norm_sq_v]: {case['norm_sq_v']} != {exp_nv}")
        if case["cauchy_margin"] != exp_margin:
            raise ValueError(
                f"LINALG_MISMATCH[{name}.cauchy_margin]: {case['cauchy_margin']} != {exp_margin}"
            )

    # 3. CertComb differential verification
    cert = data.get("certcomb_cases", {})
    expected_cert = {
        "check_margin_ok": True,
        "check_margin_fail": False,
        "witness_nonzero_ok": True,
        "witness_nonzero_fail": False,
        "check_all_zip_ok": True,
        "check_all_zip_fail": False,
    }
    for key, exp_val in expected_cert.items():
        if cert.get(key) is not exp_val:
            raise ValueError(f"CERTCOMB_MISMATCH[{key}]: got {cert.get(key)!r} != {exp_val!r}")

    # 4. Protocol Padé log tangent sandwich differential verification
    protocol_cases = data.get("protocol_cases", [])
    if len(protocol_cases) < 4:
        raise ValueError(f"Expected >= 4 protocol_cases, got {len(protocol_cases)}")
    for case in protocol_cases:
        name = str(case["name"])
        fx = _to_fraction(case["x"], f"{name}.x")
        if fx < 0:
            raise ValueError(f"PROTOCOL_NEG_X[{name}]: {fx}")
        exp_lo = fx / (1 + fx)
        exp_pade = (2 * fx) / (2 + fx)
        got_lo = _to_fraction(case["log_lower"], f"{name}.log_lower")
        got_pade = _to_fraction(case["pade_log"], f"{name}.pade_log")
        if got_lo != exp_lo:
            raise ValueError(f"PROTOCOL_MISMATCH[{name}.log_lower]: {got_lo} != {exp_lo}")
        if got_pade != exp_pade:
            raise ValueError(f"PROTOCOL_MISMATCH[{name}.pade_log]: {got_pade} != {exp_pade}")
        if not (got_lo <= got_pade <= fx) or case["bracket_ok"] is not True:
            raise ValueError(f"PROTOCOL_BRACKET_FAIL[{name}]: {got_lo}, {got_pade}, {fx}")

    # 5. CryptoPrim NIST FIPS 180-4 SHA-256 + Limb + U64 overflow verification
    crypto = data.get("crypto_cases", {})
    if crypto.get("sha256_k_length") != 64:
        raise ValueError(f"CRYPTO_MISMATCH[sha256_k_length]: {crypto.get('sha256_k_length')}")
    pow32 = 1 << 32
    s = 4294967290 + 20
    exp_lo_limb = s % pow32
    exp_hi_limb = 7 + 13 + (s // pow32)
    exp_val_limb = exp_lo_limb + exp_hi_limb * pow32
    limb = crypto.get("limb_u32_add", {})
    if (
        limb.get("lo") != exp_lo_limb
        or limb.get("hi") != exp_hi_limb
        or limb.get("val") != exp_val_limb
    ):
        raise ValueError(
            f"CRYPTO_LIMB_MISMATCH: got {limb} != {(exp_lo_limb, exp_hi_limb, exp_val_limb)}"
        )
    if crypto.get("u64_no_overflow_small") is not True:
        raise ValueError("CRYPTO_MISMATCH[u64_no_overflow_small]")
    if crypto.get("u64_no_overflow_wrap") is not False:
        raise ValueError("CRYPTO_MISMATCH[u64_no_overflow_wrap]")

    sha_vectors = crypto.get("sha256_vectors", [])
    if len(sha_vectors) < 5:
        raise ValueError(f"Expected >= 5 sha256_vectors, got {len(sha_vectors)}")
    seen_names: set[str] = set()
    for vec in sha_vectors:
        name = str(vec["name"])
        seen_names.add(name)
        msg = str(vec["message"])
        digest_bytes = hashlib.sha256(msg.encode("utf-8")).digest()
        exp_hex = digest_bytes.hex()
        exp_words = list(struct.unpack(">8I", digest_bytes))
        if vec.get("digest_hex") != exp_hex:
            raise ValueError(
                f"SHA256_HEX_MISMATCH[{name}]: got {vec.get('digest_hex')!r} != {exp_hex!r}"
            )
        if vec.get("words") != exp_words:
            raise ValueError(
                f"SHA256_WORDS_MISMATCH[{name}]: got {vec.get('words')!r} != {exp_words!r}"
            )
    required_nist = {"nist_empty", "nist_abc", "nist_448bit"}
    missing_nist = required_nist - seen_names
    if missing_nist:
        raise ValueError(f"Missing required NIST FIPS 180-4 vectors: {sorted(missing_nist)}")

    # 6. ByteSec differential verification against independent Python ASCII/path/framing oracle
    bytesec_cases = data.get("bytesec_cases", [])
    if len(bytesec_cases) < 5:
        raise ValueError(f"Expected >= 5 bytesec_cases, got {len(bytesec_cases)}")
    for case in bytesec_cases:
        name = str(case["name"])
        off = int(case["off"])
        length = int(case["len"])
        cap = int(case["cap"])
        hdr = [int(b) for b in case["header_bytes"]]
        root = [int(b) for b in case["root_bytes"]]
        rel = [int(b) for b in case["rel_bytes"]]
        has_cl = bool(case["has_cl"])
        has_te = bool(case["has_te"])
        declared = int(case["declared"])
        payload = int(case["payload"])
        max_frame = int(case["max_frame"])

        exp_slice = (off + length) <= cap
        exp_no_crlf = all(b not in (13, 10) for b in hdr)
        exp_no_ctl = all(not ((b < 32 and b != 9) or b == 127) for b in hdr)
        exp_hdr_san = all(0 <= b <= 255 for b in hdr) and exp_no_ctl
        exp_dotdot_rel = _py_has_dotdot_seg(rel)
        exp_path_safe_rel = _py_path_safe(rel)
        exp_confined = _py_path_safe(root) and exp_path_safe_rel
        exp_joined_safe = _py_path_safe(root + [47] + rel)
        exp_cl_te = not (has_cl and has_te)
        exp_frame = (declared <= max_frame) and (payload <= declared)

        for field, expected_bool in (
            ("slice_in_bounds", exp_slice),
            ("no_crlf", exp_no_crlf),
            ("no_ctl_header", exp_no_ctl),
            ("header_sanitized", exp_hdr_san),
            ("has_dotdot_rel", exp_dotdot_rel),
            ("path_safe_rel", exp_path_safe_rel),
            ("confined_under_root", exp_confined),
            ("joined_safe", exp_joined_safe),
            ("cl_te_exclusive", exp_cl_te),
            ("frame_bound_ok", exp_frame),
        ):
            if case.get(field) is not expected_bool:
                raise ValueError(
                    f"BYTESEC_MISMATCH[{name}.{field}]: got {case.get(field)!r} != {expected_bool!r}"
                )

    # 7. AbstractEqSat differential verification against independent Python Sign/preorder oracle
    eqsat_cases = data.get("abstract_eqsat_cases", [])
    if len(eqsat_cases) < 6:
        raise ValueError(f"Expected >= 6 abstract_eqsat_cases, got {len(eqsat_cases)}")
    expected_eqsat: dict[str, tuple[str, int, int, bool, bool]] = {
        "pos_sq_add_chain": ("nonNeg", 0, 11, True, True),
        "mul_nonneg_lift_chain": ("unknown", -20, 20, True, True),
        "add_mono_left_chain": ("unknown", -5, 9, True, True),
        "unknown_var_rejected": ("nonNeg", 0, -3, False, False),
        "neg_mul_lift_rejected": ("unknown", -2, -6, False, False),
        "sq_nonneg_from_unknown": ("nonNeg", 0, 81, True, True),
    }
    seen_eqsat: set[str] = set()
    for case in eqsat_cases:
        name = str(case["name"])
        seen_eqsat.add(name)
        if name not in expected_eqsat:
            raise ValueError(f"ABSTRACTEQSAT_UNKNOWN_CASE[{name}]")
        exp_sign, exp_vs, exp_vl, exp_ok, exp_le = expected_eqsat[name]
        if case.get("eval_sign_start") != exp_sign:
            raise ValueError(
                f"ABSTRACTEQSAT_SIGN_MISMATCH[{name}]: {case.get('eval_sign_start')!r} != {exp_sign!r}"
            )
        if int(case["eval_val_start"]) != exp_vs:
            raise ValueError(
                f"ABSTRACTEQSAT_VAL_START_MISMATCH[{name}]: {case['eval_val_start']} != {exp_vs}"
            )
        if int(case["eval_val_last"]) != exp_vl:
            raise ValueError(
                f"ABSTRACTEQSAT_VAL_LAST_MISMATCH[{name}]: {case['eval_val_last']} != {exp_vl}"
            )
        if case.get("chain_ok") is not exp_ok:
            raise ValueError(
                f"ABSTRACTEQSAT_CHAIN_MISMATCH[{name}]: {case.get('chain_ok')!r} != {exp_ok!r}"
            )
        if case.get("le_holds") is not exp_le:
            raise ValueError(
                f"ABSTRACTEQSAT_LE_MISMATCH[{name}]: {case.get('le_holds')!r} != {exp_le!r}"
            )
        if case.get("chain_ok") is True and case.get("le_holds") is not True:
            raise ValueError(f"ABSTRACTEQSAT_SOUNDNESS_BREACH[{name}]")
    missing_eqsat = set(expected_eqsat) - seen_eqsat
    if missing_eqsat:
        raise ValueError(f"Missing required AbstractEqSat vectors: {sorted(missing_eqsat)}")

    # 8. MemLayout differential verification against independent Python alignment/shape/block/mmap oracle
    memlayout_cases = data.get("memlayout_cases", [])
    if len(memlayout_cases) < 6:
        raise ValueError(f"Expected >= 6 memlayout_cases, got {len(memlayout_cases)}")
    for case in memlayout_cases:
        name = str(case["name"])
        nbytes = int(case["nbytes"])
        align = int(case["align"])
        cap = int(case["cap"])
        d0, d1, d2, d3 = int(case["d0"]), int(case["d1"]), int(case["d2"]), int(case["d3"])
        elems, blck = int(case["elems"]), int(case["blck"])
        base_off, sub_off, sub_len, total_cap = (
            int(case["base_off"]),
            int(case["sub_off"]),
            int(case["sub_len"]),
            int(case["total_cap"]),
        )

        exp_is_pow2 = align > 0 and (align & (align - 1)) == 0
        exp_pad = nbytes if align == 0 else ((nbytes + align - 1) // align) * align
        exp_pad_fits = (
            exp_is_pow2
            and (align - 1) <= cap
            and nbytes <= cap - (align - 1)
            and exp_pad <= cap
        )
        exp_shape4d = (
            d0 <= cap
            and (d0 * d1) <= cap
            and (d0 * d1 * d2) <= cap
            and (d0 * d1 * d2 * d3) <= cap
        )
        exp_block_div = blck > 0 and (elems % blck == 0)
        exp_mmap_safe = (
            exp_is_pow2
            and (base_off % align == 0)
            and (sub_off % align == 0)
            and (base_off + sub_off + sub_len <= total_cap)
        )

        if int(case["align_pad"]) != exp_pad:
            raise ValueError(
                f"MEMLAYOUT_PAD_MISMATCH[{name}]: got {case['align_pad']} != {exp_pad}"
            )
        for field, expected_bool in (
            ("is_pow2", exp_is_pow2),
            ("align_pad_fits", exp_pad_fits),
            ("shape4d_fits", exp_shape4d),
            ("block_divisible", exp_block_div),
            ("mmap_subrange_safe", exp_mmap_safe),
        ):
            if case.get(field) is not expected_bool:
                raise ValueError(
                    f"MEMLAYOUT_MISMATCH[{name}.{field}]: got {case.get(field)!r} != {expected_bool!r}"
                )

    # 9. Consensus differential verification against independent Python Raft/MVCC/Lease/RBAC oracle
    consensus_cases = data.get("consensus_cases", [])
    if len(consensus_cases) < 6:
        raise ValueError(f"Expected >= 6 consensus_cases, got {len(consensus_cases)}")
    for case in consensus_cases:
        name = str(case["name"])
        votes = list(case["votes"])
        cand = int(case["cand"])
        q = int(case["q"])
        voter_pos = tuple(int(x) for x in case["voter_pos"])
        cand_pos = tuple(int(x) for x in case["cand_pos"])
        compacted = tuple(int(x) for x in case["compacted"])
        rev = tuple(int(x) for x in case["rev"])
        lease_grant = int(case["lease_grant"])
        lease_ttl = int(case["lease_ttl"])
        lease_revoked = bool(case["lease_revoked"])
        now_tick = int(case["now_tick"])
        outer_lo, outer_hi = int(case["outer_range"][0]), int(case["outer_range"][1])
        inner_lo, inner_hi = int(case["inner_range"][0]), int(case["inner_range"][1])
        probe_key = int(case["probe_key"])

        exp_qvotes = sum(1 for v in votes if v is not None and int(v) == cand)
        exp_qcheck = (q <= exp_qvotes) and (len(votes) < 2 * q)
        exp_utd = voter_pos <= cand_pos
        exp_comp = compacted <= rev
        exp_lease = (not lease_revoked) and (now_tick < lease_grant + lease_ttl)
        exp_in_inner = inner_lo <= probe_key < inner_hi
        exp_in_outer = outer_lo <= probe_key < outer_hi
        exp_subsumes = (outer_lo <= inner_lo) and (inner_hi <= outer_hi)

        if int(case["quorum_votes"]) != exp_qvotes:
            raise ValueError(
                f"CONSENSUS_QVOTES_MISMATCH[{name}]: got {case['quorum_votes']} != {exp_qvotes}"
            )
        for field, expected_bool in (
            ("quorum_check", exp_qcheck),
            ("log_up_to_date", exp_utd),
            ("compaction_admit", exp_comp),
            ("lease_active", exp_lease),
            ("key_in_inner", exp_in_inner),
            ("key_in_outer", exp_in_outer),
            ("range_subsumes", exp_subsumes),
        ):
            if case.get(field) is not expected_bool:
                raise ValueError(
                    f"CONSENSUS_MISMATCH[{name}.{field}]: got {case.get(field)!r} != {expected_bool!r}"
                )

    # 10. WireJson differential verification against independent Python BE/hex/JSON oracle
    wirejson_cases = data.get("wirejson_cases", [])
    if len(wirejson_cases) < 6:
        raise ValueError(f"Expected >= 6 wirejson_cases, got {len(wirejson_cases)}")
    exp_escaped_map = {
        "be_roundtrip_standard": "hello",
        "be_zero_boundary": "",
        "be_max_boundary": "max",
        "truncated_3bytes_rejected": "short",
        "crlf_json_escaped": "line1\r\nline2",
        "quotes_backslash_tab_escaped": 'a"b\\c\td',
    }
    seen_wj_names: set[str] = set()
    for case in wirejson_cases:
        name = str(case["name"])
        seen_wj_names.add(name)
        v16 = int(case["v16"])
        v32 = int(case["v32"])
        v64 = int(case["v64"])
        off = int(case["off"])
        cap = int(case["cap"])
        raw_bytes = [int(b) for b in case["raw_bytes"]]
        exp_be16 = list(struct.pack(">H", v16 & 0xFFFF))
        exp_be32 = list(struct.pack(">I", v32 & 0xFFFFFFFF))
        exp_be64 = list(struct.pack(">Q", v64 & 0xFFFFFFFFFFFFFFFF))
        exp_raw_be32 = (
            struct.unpack(">I", bytes(raw_bytes[:4]))[0] if len(raw_bytes) >= 4 else None
        )
        exp_slice = (off + 4) <= cap
        exp_u32_hex = f"{v32 & 0xFFFFFFFF:08x}"
        exp_bytes_hex = bytes(b & 0xFF for b in raw_bytes).hex()
        exp_sha256_hex = hashlib.sha256(bytes(b & 0xFF for b in raw_bytes)).hexdigest()

        if case.get("be16_bytes") != exp_be16:
            raise ValueError(f"WIREJSON_BE16_MISMATCH[{name}]: {case.get('be16_bytes')} != {exp_be16}")
        if case.get("be32_bytes") != exp_be32:
            raise ValueError(f"WIREJSON_BE32_MISMATCH[{name}]: {case.get('be32_bytes')} != {exp_be32}")
        if case.get("be64_bytes") != exp_be64:
            raise ValueError(f"WIREJSON_BE64_MISMATCH[{name}]: {case.get('be64_bytes')} != {exp_be64}")
        if case.get("read_be16") != (v16 & 0xFFFF):
            raise ValueError(f"WIREJSON_READ16_MISMATCH[{name}]")
        if case.get("read_be32") != (v32 & 0xFFFFFFFF):
            raise ValueError(f"WIREJSON_READ32_MISMATCH[{name}]")
        if case.get("read_be64") != (v64 & 0xFFFFFFFFFFFFFFFF):
            raise ValueError(f"WIREJSON_READ64_MISMATCH[{name}]")
        if case.get("read_raw_be32") != exp_raw_be32:
            raise ValueError(f"WIREJSON_RAW_BE32_MISMATCH[{name}]: {case.get('read_raw_be32')} != {exp_raw_be32}")
        if case.get("wire_slice_be32_valid") is not exp_slice:
            raise ValueError(f"WIREJSON_SLICE_MISMATCH[{name}]")
        if case.get("u32_hex") != exp_u32_hex:
            raise ValueError(f"WIREJSON_U32HEX_MISMATCH[{name}]: {case.get('u32_hex')} != {exp_u32_hex}")
        if case.get("bytes_hex") != exp_bytes_hex:
            raise ValueError(f"WIREJSON_BYTESHEX_MISMATCH[{name}]: {case.get('bytes_hex')} != {exp_bytes_hex}")
        if case.get("sha256_hex") != exp_sha256_hex:
            raise ValueError(f"WIREJSON_SHA256HEX_MISMATCH[{name}]: {case.get('sha256_hex')} != {exp_sha256_hex}")
        if case.get("all_lower_hex") is not True or case.get("no_raw_crlf") is not True:
            raise ValueError(f"WIREJSON_HYGIENE_MISMATCH[{name}]")
        if name not in exp_escaped_map:
            raise ValueError(f"WIREJSON_UNEXPECTED_CASE_NAME[{name}]")
        if case.get("escaped_json") != exp_escaped_map[name]:
            raise ValueError(
                f"WIREJSON_ESCAPED_JSON_MISMATCH[{name}]: {case.get('escaped_json')!r} != {exp_escaped_map[name]!r}"
            )
    missing_wj = sorted(set(exp_escaped_map) - seen_wj_names)
    if missing_wj:
        raise ValueError(f"WIREJSON_MISSING_EXPECTED_CASES: {missing_wj}")

    # 11. PairwiseWitness differential verification against independent Python shifted-Nat oracle
    pw_cases = data.get("pairwise_witness_cases", [])
    if len(pw_cases) < 6:
        raise ValueError(f"Expected >= 6 pairwise_witness_cases, got {len(pw_cases)}")
    for case in pw_cases:
        name = str(case["name"])
        shift_a = int(case["shift_a"])
        shift_b = int(case["shift_b"])
        q_scale = int(case["q_scale"])
        p_bound = int(case["p_bound"])
        q_sq = int(case["q_sq"])
        rhs_bound = int(case["rhs_bound"])
        frames = [[int(x) for x in row] for row in case["frames"]]
        shifted = [[int(x) for x in row] for row in case["shifted"]]
        probe_x = [int(x) for x in case["probe_x"]]
        probe_y = [int(x) for x in case["probe_y"]]

        def _check_sq_lt(u: list[int], v: list[int], s: int = shift_a, qs: int = q_sq, rb: int = rhs_bound) -> bool:
            raw = sum(a * b for a, b in zip(u, v, strict=False)) + len(u) * (s * s)
            sh = s * (sum(u) + sum(v))
            if raw <= sh:
                return True
            d = raw - sh
            return qs * (d * d) < rb

        exp_valid = len(frames) == len(shifted) and all(
            f == [x - shift_a for x in sh] for f, sh in zip(frames, shifted, strict=True)
        )
        exp_pairs = all(
            _check_sq_lt(shifted[i], shifted[j])
            for i in range(len(shifted))
            for j in range(i + 1, len(shifted))
        )
        exp_cert = exp_valid and exp_pairs
        exp_dot_sym = sum((a - shift_a) * (b - shift_a) for a, b in zip(probe_x, probe_y, strict=False))
        exp_dot_asym = sum((a - shift_a) * (b - shift_b) for a, b in zip(probe_x, probe_y, strict=False))
        exp_sq_lt = _check_sq_lt(probe_x, probe_y)
        raw_asym = sum(a * b for a, b in zip(probe_x, probe_y, strict=False)) + len(probe_x) * (shift_a * shift_b)
        sh_asym = shift_b * sum(probe_x) + shift_a * sum(probe_y)
        exp_lin_lt = (q_scale * raw_asym) < (p_bound + q_scale * sh_asym)

        if int(case["dot_shifted_sym"]) != exp_dot_sym:
            raise ValueError(
                f"PAIRWISE_WITNESS_DOT_SYM_MISMATCH[{name}]: {case['dot_shifted_sym']} != {exp_dot_sym}"
            )
        if int(case["dot_shifted_asym"]) != exp_dot_asym:
            raise ValueError(
                f"PAIRWISE_WITNESS_DOT_ASYM_MISMATCH[{name}]: {case['dot_shifted_asym']} != {exp_dot_asym}"
            )
        for field, expected_bool in (
            ("check_all_valid", exp_valid),
            ("check_all_nat_pairs", exp_pairs),
            ("check_witness_cert", exp_cert),
            ("check_shifted_sq_lt", exp_sq_lt),
            ("check_shifted_linear_lt", exp_lin_lt),
        ):
            if case.get(field) is not expected_bool:
                raise ValueError(
                    f"PAIRWISE_WITNESS_MISMATCH[{name}.{field}]: got {case.get(field)!r} != {expected_bool!r}"
                )

    # 12. BugCert differential verification against independent Python clause/slot/parity oracle
    bugcert_cases = data.get("bugcert_cases", [])
    if len(bugcert_cases) < 6:
        raise ValueError(f"Expected >= 6 bugcert_cases, got {len(bugcert_cases)}")
    for case in bugcert_cases:
        name = str(case["name"])
        clause_codes = list(case["clause_codes"])
        slots = list(case["slots"])
        parity_rows = list(case["parity_rows"])

        exp_all_clauses = all(c is None for c in clause_codes)
        exp_first_fail = next((int(c) for c in clause_codes if c is not None), None)
        exp_all_slots = all(all(c is None for c in s["clause_codes"]) for s in slots)
        exp_all_parity = all(bool(r["lean_accept"]) == bool(r["impl_accept"]) for r in parity_rows)
        exp_count_parity = sum(
            1 for r in parity_rows if bool(r["lean_accept"]) == bool(r["impl_accept"])
        )

        if case.get("first_fail_code") != exp_first_fail:
            raise ValueError(
                f"BUGCERT_FIRST_FAIL_MISMATCH[{name}]: {case.get('first_fail_code')} != {exp_first_fail}"
            )
        if int(case["count_parity_matches"]) != exp_count_parity:
            raise ValueError(
                f"BUGCERT_COUNT_PARITY_MISMATCH[{name}]: {case['count_parity_matches']} != {exp_count_parity}"
            )
        for field, expected_bool in (
            ("all_clauses_pass", exp_all_clauses),
            ("all_slots_pass", exp_all_slots),
            ("all_parity_match", exp_all_parity),
        ):
            if case.get(field) is not expected_bool:
                raise ValueError(
                    f"BUGCERT_MISMATCH[{name}.{field}]: got {case.get(field)!r} != {expected_bool!r}"
                )

    # 13. RatInterval differential verification against independent Python fractions.Fraction oracle
    ratinterval_cases = data.get("ratinterval_cases", [])
    if len(ratinterval_cases) < 6:
        raise ValueError(f"Expected >= 6 ratinterval_cases, got {len(ratinterval_cases)}")
    for case in ratinterval_cases:
        name = str(case["name"])
        iv1_lo = _to_fraction(case["iv1"]["lo"], f"{name}.iv1.lo")
        iv1_hi = _to_fraction(case["iv1"]["hi"], f"{name}.iv1.hi")
        iv2_lo = _to_fraction(case["iv2"]["lo"], f"{name}.iv2.lo")
        iv2_hi = _to_fraction(case["iv2"]["hi"], f"{name}.iv2.hi")
        pad = _to_fraction(case["pad"], f"{name}.pad")
        x = _to_fraction(case["x"], f"{name}.x")
        if iv1_lo > iv1_hi or iv2_lo > iv2_hi or pad < 0:
            raise ValueError(f"RATINTERVAL_INVALID_INPUT[{name}]")

        for label, got_iv, exp_lo, exp_hi in (
            ("add", case["add"], iv1_lo + iv2_lo, iv1_hi + iv2_hi),
            ("sub", case["sub"], iv1_lo - iv2_hi, iv1_hi - iv2_lo),
            ("neg", case["neg"], -iv1_hi, -iv1_lo),
            ("widen", case["widen"], iv1_lo - pad, iv1_hi + pad),
            ("hull", case["hull"], min(iv1_lo, iv2_lo), max(iv1_hi, iv2_hi)),
        ):
            got_lo = _to_fraction(got_iv["lo"], f"{name}.{label}.lo")
            got_hi = _to_fraction(got_iv["hi"], f"{name}.{label}.hi")
            if got_lo != exp_lo or got_hi != exp_hi:
                raise ValueError(
                    f"RATINTERVAL_ARITH_MISMATCH[{name}.{label}]: "
                    f"[{got_lo}, {got_hi}] != [{exp_lo}, {exp_hi}]"
                )
        got_width = _to_fraction(case["width"], f"{name}.width")
        if got_width != iv1_hi - iv1_lo:
            raise ValueError(f"RATINTERVAL_WIDTH_MISMATCH[{name}]: {got_width} != {iv1_hi - iv1_lo}")

        exp_c1 = iv1_lo <= x <= iv1_hi
        exp_cw = (iv1_lo - pad) <= x <= (iv1_hi + pad)
        exp_sub12 = iv2_lo <= iv1_lo and iv1_hi <= iv2_hi
        exp_sub1h = min(iv1_lo, iv2_lo) <= iv1_lo and iv1_hi <= max(iv1_hi, iv2_hi)
        for field, expected_bool in (
            ("contains_iv1", exp_c1),
            ("contains_widen", exp_cw),
            ("subset_1_2", exp_sub12),
            ("subset_1_hull", exp_sub1h),
        ):
            if case.get(field) is not expected_bool:
                raise ValueError(
                    f"RATINTERVAL_BOOL_MISMATCH[{name}.{field}]: got {case.get(field)!r} != {expected_bool!r}"
                )

    # 14. v1.8.0 RatQ reduce/half/clip/isqrtNat differential verification
    ratq_v18_cases = data.get("ratq_v18_cases", [])
    if len(ratq_v18_cases) < 4:
        raise ValueError(f"Expected >= 4 ratq_v18_cases, got {len(ratq_v18_cases)}")
    for case in ratq_v18_cases:
        name = str(case["name"])
        fx = _to_fraction(case["x"], f"{name}.x")
        flo = _to_fraction(case["lo"], f"{name}.lo")
        fhi = _to_fraction(case["hi"], f"{name}.hi")
        n_val = int(case["n"])
        red_obj = case["reduce"]
        fred = _to_fraction(red_obj, f"{name}.reduce")
        if fred != fx or red_obj["num"] != fx.numerator or red_obj["den"] != fx.denominator:
            raise ValueError(f"RATQ_V18_REDUCE_MISMATCH[{name}]: got {red_obj} != {fx.numerator}/{fx.denominator}")
        fhalf = _to_fraction(case["half"], f"{name}.half")
        if fhalf != fx / 2:
            raise ValueError(f"RATQ_V18_HALF_MISMATCH[{name}]: got {fhalf} != {fx / 2}")
        fclip = _to_fraction(case["clip"], f"{name}.clip")
        exp_clip = min(fhi, max(flo, fx))
        if fclip != exp_clip:
            raise ValueError(f"RATQ_V18_CLIP_MISMATCH[{name}]: got {fclip} != {exp_clip}")
        if int(case["isqrt"]) != math.isqrt(n_val):
            raise ValueError(f"RATQ_V18_ISQRT_MISMATCH[{name}]: got {case['isqrt']} != {math.isqrt(n_val)}")

    # 15. v1.9.0 Pillar 14 FinSum, RatQ ring-hom/eValue, WireJson GoldenVector/renderJson & CryptoPrim.padSha256
    finsum_v19_cases = data.get("finsum_v19_cases", [])
    if len(finsum_v19_cases) < 6:
        raise ValueError(f"Expected >= 6 finsum_v19_cases, got {len(finsum_v19_cases)}")
    for case in finsum_v19_cases:
        name = str(case["name"])
        xs = [int(v) for v in case["xs"]]
        scale = int(case["scale"])
        exp_sum = sum(xs)
        exp_scaled = sum(scale * v for v in xs)
        if int(case["list_sum"]) != exp_sum or int(case["fin_sum"]) != exp_sum:
            raise ValueError(f"FINSUM_V19_SUM_MISMATCH[{name}]: {case['list_sum']}/{case['fin_sum']} != {exp_sum}")
        if int(case["list_sum_scaled"]) != exp_scaled or int(case["sum_range_scaled"]) != exp_scaled:
            raise ValueError(f"FINSUM_V19_SCALED_MISMATCH[{name}]: {case['list_sum_scaled']}/{case['sum_range_scaled']} != {exp_scaled}")
        fa = _to_fraction(case["a"], f"{name}.a")
        fb = _to_fraction(case["b"], f"{name}.b")
        fc = _to_fraction(case["c"], f"{name}.c")
        flhs = _to_fraction(case["mul_add_lhs"], f"{name}.mul_add_lhs")
        frhs = _to_fraction(case["mul_add_rhs"], f"{name}.mul_add_rhs")
        if flhs != fa * (fb + fc) or frhs != fa * fb + fa * fc or flhs != frhs:
            raise ValueError(f"FINSUM_V19_DISTRIB_MISMATCH[{name}]: {flhs} vs {frhs}")
        favg = _to_fraction(case["evalue_half_avg"], f"{name}.evalue_half_avg")
        if favg != (fb + fc) / 2:
            raise ValueError(f"FINSUM_V19_AVG_MISMATCH[{name}]: {favg} != {(fb + fc) / 2}")
        exp_int_list = "[" + ",".join(str(v) for v in xs) + "]"
        if case["wire_json_int_list"] != exp_int_list:
            raise ValueError(f"FINSUM_V19_INTLIST_MISMATCH[{name}]: {case['wire_json_int_list']!r} != {exp_int_list!r}")
        gv_obj = json.loads(str(case["rendered_row"]))
        if (
            gv_obj.get("id") != case["gv_id"]
            or gv_obj.get("label") != case["gv_label"]
            or gv_obj.get("expected") is not bool(case["gv_expected"])
            or gv_obj.get("params") != xs
        ):
            raise ValueError(f"FINSUM_V19_RENDER_ROW_MISMATCH[{name}]: {gv_obj!r}")
        safe_bytes = [int(b) for b in case["safe_bytes"]]
        exp_safe = all(32 <= b <= 126 and b not in (34, 92) for b in safe_bytes)
        if case.get("check_json_safe_bytes") is not exp_safe:
            raise ValueError(f"FINSUM_V19_SAFEBYTES_MISMATCH[{name}]: {case.get('check_json_safe_bytes')!r} != {exp_safe!r}")
        msg_len = int(case["msg_len"])
        rem = (msg_len + 1) % 64
        pad_zeros = (56 - rem) if rem <= 56 else (120 - rem)
        exp_pad_len = msg_len + 1 + pad_zeros + 8
        if int(case["pad_sha256_len"]) != exp_pad_len or int(case["pad_sha256_mod64"]) != 0:
            raise ValueError(f"FINSUM_V19_PADSHA256_MISMATCH[{name}]: {case['pad_sha256_len']} != {exp_pad_len}")

    # 16. ShiftedProj, RatQ congruence/positivity & WireJson.Golden v2.0.0 differential verification
    shifted_v20_cases = data.get("shifted_v20_cases", [])
    if len(shifted_v20_cases) < 6:
        raise ValueError(f"Expected >= 6 shifted_v20_cases, got {len(shifted_v20_cases)}")
    for case in shifted_v20_cases:
        name = str(case["name"])
        shift = int(case["shift"])
        vecs = [[int(x) for x in row] for row in case["vecs"]]
        bound = int(case["bound"])
        v0 = vecs[0] if vecs else []
        v1 = vecs[1] if len(vecs) > 1 else v0
        exp_dot01 = sum((x - shift) * (y - shift) for x, y in zip(v0, v1, strict=False))
        exp_dot00 = sum((x - shift) * (x - shift) for x in v0)
        exp_bound01 = exp_dot01 <= bound
        exp_all_pairs = all(
            sum((x - shift) * (y - shift) for x, y in zip(vecs[i], vecs[j], strict=False)) <= bound
            for i in range(len(vecs))
            for j in range(i + 1, len(vecs))
        )
        if int(case["dot_01"]) != exp_dot01 or int(case["dot_10"]) != exp_dot01:
            raise ValueError(f"V20_DOT_MISMATCH[{name}]: {case['dot_01']}/{case['dot_10']} != {exp_dot01}")
        if int(case["dot_00"]) != exp_dot00 or exp_dot00 < 0:
            raise ValueError(f"V20_DOT00_MISMATCH[{name}]: {case['dot_00']} != {exp_dot00}")
        if case.get("check_bound_01") is not exp_bound01:
            raise ValueError(f"V20_BOUND01_MISMATCH[{name}]")
        if case.get("check_all_pairs") is not exp_all_pairs:
            raise ValueError(f"V20_ALLPAIRS_MISMATCH[{name}]")
        if case.get("check_shift_mismatch_reject") is not False:
            raise ValueError(f"V20_SHIFT_MISMATCH_NOT_REJECTED[{name}]")
        if case.get("check_len_mismatch_reject") is not False:
            raise ValueError(f"V20_LEN_MISMATCH_NOT_REJECTED[{name}]")
        fa = _to_fraction(case["a"], f"{name}.a")
        fb = _to_fraction(case["b"], f"{name}.b")
        fmul = _to_fraction(case["mul_ab"], f"{name}.mul_ab")
        fsq = _to_fraction(case["sq_a"], f"{name}.sq_a")
        if fmul != fa * fb or fsq != fa * fa or fsq < 0:
            raise ValueError(f"V20_RATQ_MISMATCH[{name}]")
        if case.get("mul_pos_ok") is not (fmul > 0):
            raise ValueError(f"V20_MULPOS_MISMATCH[{name}]")
        raw_esc = str(case["raw_escape_input"])
        exp_esc = (
            raw_esc.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        if case.get("json_escape_out") != exp_esc:
            raise ValueError(f"V20_JSONESC_MISMATCH[{name}]: {case.get('json_escape_out')!r} != {exp_esc!r}")
        built = json.loads(str(case["built_golden_json"]))
        built_chars_raw = str(case["built_golden_rows_chars"])
        if "\r" in built_chars_raw or "\n" in built_chars_raw:
            raise ValueError(f"V20_BUILDROWSCHARS_CRLF[{name}]")
        built_chars = json.loads(built_chars_raw)
        if (
            not isinstance(built, list)
            or len(built) != 1
            or built[0].get("id") != name
            or built[0].get("label") != "v2_proj"
            or built[0].get("expected") is not exp_all_pairs
            or built[0].get("params") != [exp_dot01]
            or built_chars != built
        ):
            raise ValueError(f"V20_BUILDGOLDEN_MISMATCH[{name}]: {built!r} vs {built_chars!r}")

    # 17. CapFlow v2.1.0 differential verification
    capflow_v21_cases = data.get("capflow_v21_cases", [])
    if len(capflow_v21_cases) < 4:
        raise ValueError(f"Expected >= 4 capflow_v21_cases, got {len(capflow_v21_cases)}")
    for case in capflow_v21_cases:
        name = str(case["name"])
        t1 = bool(case["t1_trusted"])
        t2 = bool(case["t2_trusted"])
        m1 = int(case["mask1"]) & 0xF
        m2 = int(case["mask2"]) & 0xF
        req = int(case["req_mask"]) & 0xF
        mj = m1 & m2
        tj = t1 and t2
        exp_p1 = t1 and ((req & m1) == req)
        exp_p2 = t2 and ((req & m2) == req)
        exp_pj = tj and ((req & mj) == req)
        exp_strict_len = 1 if tj else 0
        exp_base_len = 1 if t2 else 0
        for field, exp in (
            ("join_trusted", tj),
            ("policy_c1", exp_p1),
            ("policy_c2", exp_p2),
            ("policy_join", exp_pj),
            ("cap_le_c1_join", True),
        ):
            if case.get(field) is not exp:
                raise ValueError(f"V21_CAPFLOW_MISMATCH[{name}.{field}]: {case.get(field)!r} != {exp!r}")
        if int(case["strict_filtered_len"]) != exp_strict_len or int(case["base_filtered_len"]) != exp_base_len:
            raise ValueError(f"V21_CAPFLOW_TRACE_MISMATCH[{name}]")

    # 18. PinnedRegistry v2.1.0 differential verification (real hashlib.sha256 oracle)
    pinned_v21_cases = data.get("pinned_registry_v21_cases", [])
    if len(pinned_v21_cases) < 4:
        raise ValueError(f"Expected >= 4 pinned_registry_v21_cases, got {len(pinned_v21_cases)}")
    for case in pinned_v21_cases:
        name = str(case["name"])
        payload_s = str(case["payload"])
        raw_b = payload_s.encode("utf-8")
        tamper = bool(case["tamper"])
        atk_scope = int(case["atk_scope"])
        dup_key = bool(case["dup_key"])
        exp_hyg = all(b != 0 and not ((b < 32 and b != 9) or b == 127) for b in raw_b)
        exp_pin = exp_hyg and (not tamper)
        exp_ns = (not dup_key) and (atk_scope != 1)
        exp_atk_hyg = True
        exp_valid = exp_pin and exp_atk_hyg and exp_ns
        exp_disp = True if (not dup_key and atk_scope == 1) else exp_pin
        exp_hex = hashlib.sha256(raw_b).hexdigest()
        if case.get("sha256_hex") != exp_hex:
            raise ValueError(f"V21_PIN_SHA256_MISMATCH[{name}]: {case.get('sha256_hex')} != {exp_hex}")
        for field, exp in (
            ("hygiene_ok", exp_hyg),
            ("pin_ok", exp_pin),
            ("no_shadowing", exp_ns),
            ("registry_valid", exp_valid),
            ("dispatched_ok", exp_disp),
        ):
            if case.get(field) is not exp:
                raise ValueError(f"V21_PIN_MISMATCH[{name}.{field}]: {case.get(field)!r} != {exp!r}")

    # 19. GaloisControl v2.1.0 differential verification (Galois adjunction + Fraction e-process)
    galois_v21_cases = data.get("galois_control_v21_cases", [])
    if len(galois_v21_cases) < 4:
        raise ValueError(f"Expected >= 4 galois_control_v21_cases, got {len(galois_v21_cases)}")
    for case in galois_v21_cases:
        name = str(case["name"])
        c_mask = int(case["c_mask"])
        t_mask = int(case["t_mask"])
        C = [bool((c_mask >> i) & 1) for i in range(4)]
        T = [bool((t_mask >> i) & 1) for i in range(4)]
        rel = [[(c == t) or (c == 0 and t == 1) for t in range(4)] for c in range(4)]
        ws = [(i + 1) * 10 for i in range(4)]
        cov = [any(C[c] and rel[c][t] for c in range(4)) for t in range(4)]
        gam = [all((not rel[c][t]) or T[t] for t in range(4)) for c in range(4)]
        exp_alpha_le_t = all((not cov[t]) or T[t] for t in range(4))
        exp_c_le_gam = all((not C[c]) or gam[c] for c in range(4))
        if exp_alpha_le_t != exp_c_le_gam:
            raise ValueError(f"V21_GALOIS_ADJUNCTION_ORACLE_BUG[{name}]")
        exp_cov_s = sum(w for w, flag in zip(ws, cov, strict=True) if flag)
        exp_res_s = sum(w for w, flag in zip(ws, cov, strict=True) if not flag)
        exp_tot_s = sum(ws)
        if (
            case.get("alpha_le_t") is not exp_alpha_le_t
            or case.get("c_le_gamma_t") is not exp_c_le_gam
            or int(case["covered_surface"]) != exp_cov_s
            or int(case["residual_surface"]) != exp_res_s
            or int(case["total_surface"]) != exp_tot_s
            or exp_cov_s + exp_res_s != exp_tot_s
        ):
            raise ValueError(f"V21_GALOIS_SURFACE_MISMATCH[{name}]")
        f_init = _to_fraction(case["init"], f"{name}.init")
        f_alpha = _to_fraction(case["alpha"], f"{name}.alpha")
        f_factors = [_to_fraction(x, f"{name}.factor") for x in case["factors"]]
        f_prod = Fraction(1, 1)
        for fac in f_factors:
            f_prod *= fac
        f_ep = f_init * f_prod
        if _to_fraction(case["eprocess_val"], f"{name}.eprocess_val") != f_ep:
            raise ValueError(f"V21_GALOIS_EPROCESS_MISMATCH[{name}]")
        exp_ville = f_init > 0 and all(fac > 0 for fac in f_factors) and (f_ep * f_alpha >= 1)
        if case.get("ville_ok") is not exp_ville:
            raise ValueError(f"V21_GALOIS_VILLE_MISMATCH[{name}]")
        f_pi = _to_fraction(case["pi"], f"{name}.pi")
        f_tpr = _to_fraction(case["tpr"], f"{name}.tpr")
        f_tnr_b = _to_fraction(case["tnr_bad"], f"{name}.tnr_bad")
        f_tnr_g = _to_fraction(case["tnr_good"], f"{name}.tnr_good")
        exp_db = f_pi * f_tpr + (1 - f_pi) * (1 - f_tnr_b)
        exp_dg = f_pi * f_tpr + (1 - f_pi) * (1 - f_tnr_g)
        if (
            _to_fraction(case["ppv_den_bad"], f"{name}.ppv_den_bad") != exp_db
            or _to_fraction(case["ppv_den_good"], f"{name}.ppv_den_good") != exp_dg
            or case.get("tnr_lift_shrinks_den") is not (exp_dg < exp_db)
        ):
            raise ValueError(f"V21_GALOIS_PPV_MISMATCH[{name}]")

    # 20. ByteSec.asciiLowerByte v2.1.0 differential verification
    bytesec_ascii_v21_cases = data.get("bytesec_ascii_v21_cases", [])
    if len(bytesec_ascii_v21_cases) < 4:
        raise ValueError(f"Expected >= 4 bytesec_ascii_v21_cases, got {len(bytesec_ascii_v21_cases)}")
    for case in bytesec_ascii_v21_cases:
        name = str(case["name"])
        ba = [int(x) for x in case["a_bytes"]]
        bb = [int(x) for x in case["b_bytes"]]
        exp_la = [x + 32 if 65 <= x <= 90 else x for x in ba]
        exp_lb = [x + 32 if 65 <= x <= 90 else x for x in bb]
        if (
            case.get("lower_a") != exp_la
            or case.get("lower_lower_a") != exp_la
            or case.get("eq_ignore_case") is not (exp_la == exp_lb)
        ):
            raise ValueError(f"V21_BYTESEC_ASCII_MISMATCH[{name}]")

    # 21. v2.2.0 WireJson.Golden.jRat, PairwiseWitness.normSq & RatQ mul_zero/mul_lt_mul_of_pos verification
    canon_v22_cases = data.get("canon_v22_cases", [])
    if len(canon_v22_cases) < 6:
        raise ValueError(f"Expected >= 6 canon_v22_cases, got {len(canon_v22_cases)}")
    for case in canon_v22_cases:
        name = str(case["name"])
        fa = _to_fraction(case["a"], f"{name}.a")
        fb = _to_fraction(case["b"], f"{name}.b")
        fc = _to_fraction(case["c"], f"{name}.c")
        a_num = int(case["a"]["num"])
        a_den = int(case["a"]["den"])
        xs = [int(x) for x in case["xs"]]
        shift = int(case["shift"])
        coords = [int(x) for x in case["coords"]]
        exp_jrat = f'{{"num": {a_num}, "den": {a_den}}}'
        exp_jrat_norm = f'{{"num": {fa.numerator}, "den": {fa.denominator}}}'
        exp_jrat_pair = f"[{a_num}, {a_den}]"
        if case.get("jrat") != exp_jrat:
            raise ValueError(f"V22_JRAT_MISMATCH[{name}]: {case.get('jrat')!r} != {exp_jrat!r}")
        if case.get("jrat_norm") != exp_jrat_norm:
            raise ValueError(f"V22_JRAT_NORM_MISMATCH[{name}]: {case.get('jrat_norm')!r} != {exp_jrat_norm!r}")
        if case.get("jrat_pair") != exp_jrat_pair:
            raise ValueError(f"V22_JRAT_PAIR_MISMATCH[{name}]: {case.get('jrat_pair')!r} != {exp_jrat_pair!r}")
        jrat_parsed = json.loads(str(case["jrat"]))
        if jrat_parsed != {"num": a_num, "den": a_den}:
            raise ValueError(f"V22_JRAT_JSON_PARSE_MISMATCH[{name}]: {jrat_parsed!r}")
        if case.get("jrat_no_crlf") is not True or "\r" in str(case["jrat"]) or "\n" in str(case["jrat"]):
            raise ValueError(f"V22_JRAT_CRLF[{name}]")
        if int(case["eval_num"]) != a_num or int(case["eval_den"]) != a_den:
            raise ValueError(f"V22_JRAT_ROUNDTRIP_MISMATCH[{name}]")
        exp_norm_sq = sum(x * x for x in xs)
        exp_sp_norm_sq = sum((x - shift) * (x - shift) for x in coords)
        if int(case["norm_sq"]) != exp_norm_sq or exp_norm_sq < 0:
            raise ValueError(f"V22_NORMSQ_MISMATCH[{name}]: {case['norm_sq']} != {exp_norm_sq}")
        if (exp_norm_sq == 0) != all(x == 0 for x in xs):
            raise ValueError(f"V22_NORMSQ_ZERO_IFF_MISMATCH[{name}]")
        if int(case["shifted_proj_norm_sq"]) != exp_sp_norm_sq or exp_sp_norm_sq < 0:
            raise ValueError(f"V22_SP_NORMSQ_MISMATCH[{name}]: {case['shifted_proj_norm_sq']} != {exp_sp_norm_sq}")
        for field, exp in (
            ("mul_zero_eqv", True),
            ("zero_mul_eqv", True),
            ("mul_lt_right", (fa * fc) < (fb * fc)),
            ("mul_lt_left", (fc * fa) < (fc * fb)),
            ("mul_le_right", (fa * fc) <= (fb * fc)),
            ("mul_le_left", (fc * fa) <= (fc * fb)),
        ):
            if case.get(field) is not exp:
                raise ValueError(f"V22_RATQ_MISMATCH[{name}.{field}]: {case.get(field)!r} != {exp!r}")

    # 22. v2.3.0 Evergreen E8 Canon (reduceRat, not_le_of_lt, sumFinRatQ_le_sum, containsNat, AntiGoodhartDualTcbSpec)
    canon_v23_cases = data.get("canon_v23_cases", [])
    if len(canon_v23_cases) < 6:
        raise ValueError(f"Expected >= 6 canon_v23_cases, got {len(canon_v23_cases)}")
    for case in canon_v23_cases:
        name = str(case["name"])
        fa = _to_fraction(case["a"], f"{name}.a")
        fb = _to_fraction(case["b"], f"{name}.b")
        fra = _to_fraction(case["reduce_a"], f"{name}.reduce_a")
        fsum = _to_fraction(case["sum_fin_ab"], f"{name}.sum_fin_ab")
        if fra != fa or int(case["reduce_a"]["num"]) != fa.numerator or int(case["reduce_a"]["den"]) != fa.denominator:
            raise ValueError(f"V23_REDUCERAT_MISMATCH[{name}]: {case['reduce_a']} vs {fa}")
        if fsum != fa + fb:
            raise ValueError(f"V23_SUMFINRATQ_MISMATCH[{name}]: {fsum} != {fa + fb}")
        if case.get("lt_ab") is not (fa < fb) or case.get("le_ba") is not (fb <= fa):
            raise ValueError(f"V23_ORDER_MISMATCH[{name}]")
        if (fa < fb) and (fb <= fa):
            raise ValueError(f"V23_NOT_LE_OF_LT_VIOLATION[{name}]")
        probe = int(case["probe"])
        xs = [int(v) for v in case["xs"]]
        ys = [int(v) for v in case["ys"]]
        if case.get("contains_xs") is not (probe in xs) or case.get("contains_app") is not (probe in (xs + ys)):
            raise ValueError(f"V23_CONTAINSNAT_MISMATCH[{name}]")
        exp_tcb = (
            bool(case["lean_safe"])
            and bool(case["impl_safe"])
            and (not bool(case["buggy_safe"]))
            and bool(case["has_mutant_witness"])
            and bool(case["tcb_parity_ok"])
        )
        if case.get("dual_tcb_ok") is not exp_tcb:
            raise ValueError(f"V23_DUALTCB_MISMATCH[{name}]: {case.get('dual_tcb_ok')!r} != {exp_tcb!r}")

    # 23. v2.4.0 WireJson.Golden Motifs (jsonStr, jRatList, renderGoldenJson/Array, buildJson, allGoldenVectorsCount)
    canon_v24_cases = data.get("canon_v24_cases", [])
    if len(canon_v24_cases) < 6:
        raise ValueError(f"Expected >= 6 canon_v24_cases, got {len(canon_v24_cases)}")
    for case in canon_v24_cases:
        name = str(case["name"])
        raw_str = str(case["raw_str"])
        exp_esc = (
            raw_str.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        exp_json_str = '"' + exp_esc + '"'
        got_json_str = str(case["json_str"])
        if got_json_str != exp_json_str:
            raise ValueError(f"V24_JSONSTR_MISMATCH[{name}]: {got_json_str!r} != {exp_json_str!r}")
        if json.loads(got_json_str) != raw_str:
            raise ValueError(f"V24_JSONSTR_PARSE_MISMATCH[{name}]")
        got_len = int(case["json_str_chars_len"])
        if got_len != len(exp_json_str) or not (len(raw_str) + 2 <= got_len <= 2 * len(raw_str) + 2):
            raise ValueError(f"V24_JSONSTR_LEN_MISMATCH[{name}]: {got_len} vs {len(exp_json_str)}")
        if case.get("decode_roundtrip_ok") is not True:
            raise ValueError(f"V24_JSONSTR_ROUNDTRIP_FAIL[{name}]")

        rats = list(case["rats"])
        exp_jrat_list = "[" + ", ".join(f'{{"num": {int(r["num"])}, "den": {int(r["den"])}}}' for r in rats) + "]"
        got_jrat_list = str(case["jrat_list"])
        if got_jrat_list != exp_jrat_list:
            raise ValueError(f"V24_JRATLIST_MISMATCH[{name}]: {got_jrat_list!r} != {exp_jrat_list!r}")
        if json.loads(got_jrat_list) != [{"num": int(r["num"]), "den": int(r["den"])} for r in rats]:
            raise ValueError(f"V24_JRATLIST_PARSE_MISMATCH[{name}]")
        if case.get("jrat_list_no_crlf") is not True or "\r" in got_jrat_list or "\n" in got_jrat_list:
            raise ValueError(f"V24_JRATLIST_CRLF[{name}]")

        gv_rows = list(case["gv_rows"])
        if int(case["gv_count"]) != len(gv_rows):
            raise ValueError(f"V24_GVCOUNT_MISMATCH[{name}]: {case['gv_count']} != {len(gv_rows)}")
        if case.get("gv_nonempty") is not (len(gv_rows) > 0):
            raise ValueError(f"V24_GVNONEMPTY_MISMATCH[{name}]")

        rg_json = str(case["render_golden_json"])
        rg_arr = str(case["render_golden_array"])
        b_json = str(case["build_json"])
        arr_chars = str(case["render_golden_array_chars"])
        json_chars = str(case["render_golden_json_chars"])
        if not (rg_json == rg_arr == b_json == json_chars):
            raise ValueError(f"V24_RENDER_PARITY_MISMATCH[{name}]")
        if not (rg_json.startswith("[") and rg_json.endswith("]")):
            raise ValueError(f"V24_RENDER_BRACKETS[{name}]")
        if not (arr_chars.startswith("[") and arr_chars.endswith("]")):
            raise ValueError(f"V24_ARRCHARS_BRACKETS[{name}]")
        if case.get("render_golden_array_chars_no_crlf") is not True or "\r" in arr_chars or "\n" in arr_chars:
            raise ValueError(f"V24_ARRCHARS_CRLF[{name}]")
        parsed_rg = json.loads(rg_json)
        parsed_ac = json.loads(arr_chars)
        if parsed_rg != parsed_ac or len(parsed_rg) != len(gv_rows):
            raise ValueError(f"V24_RENDER_PARSE_MISMATCH[{name}]")
        for got_row, exp_row in zip(parsed_rg, gv_rows, strict=True):
            if (
                got_row.get("id") != exp_row["id"]
                or got_row.get("label") != exp_row["label"]
                or got_row.get("expected") is not bool(exp_row["expected"])
                or got_row.get("params") != json.loads(str(exp_row["payload"]))
            ):
                raise ValueError(f"V24_ROW_CONTENT_MISMATCH[{name}]: {got_row!r} vs {exp_row!r}")

    return {
        "ratq_cases": len(ratq_cases),
        "linalg_cases": len(linalg_cases),
        "certcomb_checks": len(expected_cert),
        "protocol_cases": len(protocol_cases),
        "sha256_vectors": len(sha_vectors),
        "bytesec_cases": len(bytesec_cases),
        "abstract_eqsat_cases": len(eqsat_cases),
        "memlayout_cases": len(memlayout_cases),
        "consensus_cases": len(consensus_cases),
        "wirejson_cases": len(wirejson_cases),
        "pairwise_witness_cases": len(pw_cases),
        "bugcert_cases": len(bugcert_cases),
        "ratinterval_cases": len(ratinterval_cases),
        "ratq_v18_cases": len(ratq_v18_cases),
        "finsum_v19_cases": len(finsum_v19_cases),
        "shifted_v20_cases": len(shifted_v20_cases),
        "capflow_v21_cases": len(capflow_v21_cases),
        "pinned_registry_v21_cases": len(pinned_v21_cases),
        "galois_control_v21_cases": len(galois_v21_cases),
        "bytesec_ascii_v21_cases": len(bytesec_ascii_v21_cases),
        "canon_v22_cases": len(canon_v22_cases),
        "canon_v23_cases": len(canon_v23_cases),
        "canon_v24_cases": len(canon_v24_cases),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--input",
        type=Path,
        default=Path(__file__).resolve().parent.parent / "artifacts" / "golden_vectors.json",
        help="Path to golden_vectors.json emitted by EmitGoldenVectors.lean.",
    )
    args = parser.parse_args(argv)
    if not args.input.is_file():
        print(f"GOLDEN_VECTOR_MISSING: {args.input}", file=sys.stderr)
        return 1
    try:
        payload = json.loads(args.input.read_text(encoding="utf-8"))
        counts = verify_payload(payload)
    except Exception as exc:  # noqa: BLE001
        print(f"GOLDEN_VECTOR_VERIFY_FAILED: {exc}", file=sys.stderr)
        return 1
    print(f"GOLDEN_VECTORS_VERIFIED: {json.dumps(counts, sort_keys=True)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
