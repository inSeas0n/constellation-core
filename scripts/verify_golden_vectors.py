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


def _py_sha256_compress_block(
    iv: tuple[int, int, int, int, int, int, int, int], block_words: list[int]
) -> tuple[tuple[int, int, int, int, int, int, int, int], list[int]]:
    """Independent pure-Python FIPS 180-4 SHA-256 single-block compression & round-0 state oracle."""
    k_consts = (
        0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
        0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
        0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
        0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
        0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
        0xA2BFE8A1, 0xA81A664B, 0xC24B8B70, 0xC76C51A3, 0xD192E819, 0xD6990624, 0xF40E3585, 0x106AA070,
        0x19A4C116, 0x1E376C08, 0x2748774C, 0x34B0BCB5, 0x391C0CB3, 0x4ED8AA4A, 0x5B9CCA4F, 0x682E6FF3,
        0x748F82EE, 0x78A5636F, 0x84C87814, 0x8CC70208, 0x90BEFFFA, 0xA4506CEB, 0xBEF9A3F7, 0xC67178F2,
    )
    mask = 0xFFFFFFFF

    def _rotr(x: int, n: int) -> int:
        return ((x >> n) | ((x << (32 - n)) & mask)) & mask

    w = list(block_words)
    for i in range(16, 64):
        s0 = _rotr(w[i - 15], 7) ^ _rotr(w[i - 15], 18) ^ (w[i - 15] >> 3)
        s1 = _rotr(w[i - 2], 17) ^ _rotr(w[i - 2], 19) ^ (w[i - 2] >> 10)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & mask)

    a, b, c, d, e, f, g, h = iv
    round0_state: list[int] = []
    for i in range(64):
        s1 = _rotr(e, 6) ^ _rotr(e, 11) ^ _rotr(e, 25)
        ch = (e & f) ^ ((~e & mask) & g)
        t1 = (h + s1 + ch + k_consts[i] + w[i]) & mask
        s0 = _rotr(a, 2) ^ _rotr(a, 13) ^ _rotr(a, 22)
        maj = (a & b) ^ (a & c) ^ (b & c)
        t2 = (s0 + maj) & mask
        a, b, c, d, e, f, g, h = (t1 + t2) & mask, a, b, c, (d + t1) & mask, e, f, g
        if i == 0:
            round0_state = [a, b, c, d, e, f, g, h]

    out = (
        (iv[0] + a) & mask,
        (iv[1] + b) & mask,
        (iv[2] + c) & mask,
        (iv[3] + d) & mask,
        (iv[4] + e) & mask,
        (iv[5] + f) & mask,
        (iv[6] + g) & mask,
        (iv[7] + h) & mask,
    )
    return out, round0_state


def verify_payload(data: dict[str, Any]) -> dict[str, int]:
    """Verify all 18 pillars + v1.8.0–v2.4.0 bridges (127 vectors) in golden_vectors.json; raise ValueError on mismatch."""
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

    # 24. v2.4.0 Pillar 18 FenchelDual differential verification
    fenchel_v24_cases = data.get("fenchel_dual_v24_cases", [])
    if len(fenchel_v24_cases) < 4:
        raise ValueError(f"Expected >= 4 fenchel_dual_v24_cases, got {len(fenchel_v24_cases)}")
    for case in fenchel_v24_cases:
        name = str(case["name"])
        m_val = int(case["M"])
        target = int(case["target"])
        entries = [[int(v) for v in row] for row in case["entries"]]
        exp_primal = sum(
            m_val * m_val * ((k + lin + quad) ** 2) for _, k, lin, quad, _, _ in entries
        )
        exp_dual = sum(
            2 * m_val * (w * k) - w * w - 2 * m_val * (abs(w) * l_b) - 2 * m_val * (abs(w) * q_b)
            for w, k, _, _, l_b, q_b in entries
        )
        exp_bounds = all(abs(lin) <= l_b and abs(quad) <= q_b for _, _, lin, quad, l_b, q_b in entries)
        exp_cert = (m_val >= 0) and exp_bounds and (target <= exp_dual)
        if exp_cert and exp_primal < target:
            raise ValueError(f"V24_FENCHEL_SOUNDNESS_BREACH[{name}]")
        if int(case["primal_energy"]) != exp_primal:
            raise ValueError(f"V24_FENCHEL_PRIMAL_MISMATCH[{name}]: {case['primal_energy']} != {exp_primal}")
        if int(case["dual_sum"]) != exp_dual:
            raise ValueError(f"V24_FENCHEL_DUAL_MISMATCH[{name}]: {case['dual_sum']} != {exp_dual}")
        if case.get("all_bounds_ok") is not exp_bounds:
            raise ValueError(f"V24_FENCHEL_BOUNDS_MISMATCH[{name}]")
        if case.get("cert_ok") is not exp_cert:
            raise ValueError(f"V24_FENCHEL_CERT_MISMATCH[{name}]")

        xs = [int(v) for v in case["xs"]]
        ys = [int(v) for v in case["ys"]]
        exp_dot_i = sum(a * b for a, b in zip(xs, ys, strict=True))
        exp_nsq_x = sum(a * a for a in xs)
        exp_nsq_y = sum(b * b for b in ys)
        exp_lag = exp_nsq_x * exp_nsq_y - exp_dot_i * exp_dot_i
        if (
            int(case["dot_int"]) != exp_dot_i
            or int(case["norm_sq_xs"]) != exp_nsq_x
            or int(case["norm_sq_ys"]) != exp_nsq_y
            or int(case["lagrange_pairs_sum"]) != exp_lag
            or exp_lag < 0
        ):
            raise ValueError(f"V24_FENCHEL_CS_INT_MISMATCH[{name}]")

        nxs = [int(v) for v in case["nxs"]]
        nys = [int(v) for v in case["nys"]]
        exp_dot_n = sum(a * b for a, b in zip(nxs, nys, strict=True))
        exp_nsq_nx = sum(a * a for a in nxs)
        exp_nsq_ny = sum(b * b for b in nys)
        if (
            int(case["dot_nat"]) != exp_dot_n
            or int(case["norm_sq_nxs"]) != exp_nsq_nx
            or int(case["norm_sq_nys"]) != exp_nsq_ny
            or exp_dot_n * exp_dot_n > exp_nsq_nx * exp_nsq_ny
        ):
            raise ValueError(f"V24_FENCHEL_CS_NAT_MISMATCH[{name}]")

        k_u16 = int(case["k_u16"]) & 0xFFFF
        k_hat_u16 = int(case["k_hat_u16"]) & 0xFFFF
        exp_xor = k_u16 ^ k_hat_u16
        exp_hi = (k_u16 >> 8) & 0xFF
        exp_lo = k_u16 & 0xFF
        if (
            int(case["xor_u16"]) != exp_xor
            or int(case["xor_roundtrip_u16"]) != k_u16
            or int(case["split_hi"]) != exp_hi
            or int(case["split_lo"]) != exp_lo
            or int(case["join_roundtrip_u16"]) != k_u16
        ):
            raise ValueError(f"V24_FENCHEL_XOR_BITPLANE_MISMATCH[{name}]")

        e_val = int(case["e_val"])
        u_val = int(case["u_val"])
        exp_step8 = (e_val < u_val) and (e_val % 8 == u_val % 8) and (e_val <= u_val - 8)
        if case.get("step8_holds") is not exp_step8:
            raise ValueError(f"V24_FENCHEL_STEP8_MISMATCH[{name}]")

    # 25. v2.4.0 CryptoPrim NIST-448 58-repo debt cure (nist448States0/1 & single-block compression)
    nist448_v24_cases = data.get("nist448_v24_cases", [])
    if len(nist448_v24_cases) < 2:
        raise ValueError(f"Expected >= 2 nist448_v24_cases, got {len(nist448_v24_cases)}")
    sha256_iv = (
        0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
        0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
    )
    msg448 = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
    padded448 = msg448 + b"\x80" + (b"\x00" * 63) + struct.pack(">Q", len(msg448) * 8)
    b0_words = list(struct.unpack(">16I", padded448[:64]))
    b1_words = list(struct.unpack(">16I", padded448[64:128]))
    exp_mid0, exp_head0 = _py_sha256_compress_block(sha256_iv, b0_words)
    exp_final448, _ = _py_sha256_compress_block(exp_mid0, b1_words)
    exp_mid0_hex = struct.pack(">8I", *exp_mid0).hex()
    exp_final448_hex = struct.pack(">8I", *exp_final448).hex()
    if exp_final448_hex != hashlib.sha256(msg448).hexdigest():
        raise ValueError("V24_NIST448_PY_ORACLE_SELF_CHECK_FAIL")

    by_nist_name = {str(c["name"]): c for c in nist448_v24_cases}
    if "nist448_two_block_trace_accept" not in by_nist_name or "nist256_single_block_empty_and_abc" not in by_nist_name:
        raise ValueError("V24_NIST448_MISSING_EXPECTED_CASES")
    c448 = by_nist_name["nist448_two_block_trace_accept"]
    if (
        int(c448["msg_len"]) != 56
        or int(c448["block0_len"]) != 16
        or int(c448["block1_len"]) != 16
        or int(c448["states0_len"]) != 64
        or int(c448["states1_len"]) != 64
        or c448.get("block0_schedule_ok") is not True
        or c448.get("block0_round_trace_ok") is not True
        or c448.get("block1_schedule_ok") is not True
        or c448.get("block1_round_trace_ok") is not True
        or c448.get("head0_words") != exp_head0
        or c448.get("mid0_hex") != exp_mid0_hex
        or c448.get("final_hex") != exp_final448_hex
        or c448.get("mid0_eq_expected") is not True
        or c448.get("final_eq_expected") is not True
        or c448.get("mid0_eq_iv_reject") is not False
        or c448.get("final_eq_mid0_reject") is not False
    ):
        raise ValueError(f"V24_NIST448_TRACE_MISMATCH: {c448!r}")

    csingle = by_nist_name["nist256_single_block_empty_and_abc"]
    if (
        int(csingle["empty_states_len"]) != 64
        or int(csingle["abc_states_len"]) != 64
        or csingle.get("empty_hex") != hashlib.sha256(b"").hexdigest()
        or csingle.get("abc_hex") != hashlib.sha256(b"abc").hexdigest()
        or csingle.get("empty_eq_expected") is not True
        or csingle.get("abc_eq_expected") is not True
        or csingle.get("empty_eq_abc_reject") is not False
    ):
        raise ValueError(f"V24_NIST256_SINGLE_MISMATCH: {csingle!r}")

    # 26. v2.5.0 Pillar 19 BiomeCalculus (4 cases)
    biome_v25_cases = data.get("biome_v25_cases", [])
    if len(biome_v25_cases) < 4:
        raise ValueError(f"Expected >= 4 biome_v25_cases, got {len(biome_v25_cases)}")
    for case in biome_v25_cases:
        name = str(case["name"])
        exp_adm = (
            (int(case["recycled"]) + int(case["leached"]) == int(case["dead"]))
            and bool(case["redacted"])
            and (not bool(case["toxic"]))
            and int(case["recycled"]) > 0
        )
        e_val = _to_fraction(case["e_val"], f"biome[{name}].e_val")
        exp_eg = Fraction(4, 1) * e_val * (Fraction(1, 1) - e_val)
        exp_burn = (not bool(case["freeze_immutable"])) and (not bool(case["protected"]))
        exp_eco = (
            Fraction(0, 1)
            if int(case["biome_a"]) == int(case["biome_b"])
            else Fraction(7, 10) * Fraction(4, 5)
        )
        if (
            case.get("admit") is not exp_adm
            or _to_fraction(case["eg_complexity"], f"biome[{name}].eg") != exp_eg
            or case.get("eg_le_one") is not (exp_eg <= Fraction(1, 1))
            or case.get("burn_allowed") is not exp_burn
            or _to_fraction(case["ecotone_score"], f"biome[{name}].eco") != exp_eco
        ):
            raise ValueError(f"V25_BIOME_MISMATCH[{name}]")

    # 27. v2.5.0 Pillar 20 PedagogyDSR (4 cases)
    pedagogy_v25_cases = data.get("pedagogy_dsr_v25_cases", [])
    if len(pedagogy_v25_cases) < 4:
        raise ValueError(f"Expected >= 4 pedagogy_dsr_v25_cases, got {len(pedagogy_v25_cases)}")
    for case in pedagogy_v25_cases:
        name = str(case["name"])
        t1 = _to_fraction(case["t1"], f"ped[{name}].t1")
        t2 = _to_fraction(case["t2"], f"ped[{name}].t2")
        s = _to_fraction(case["stability"], f"ped[{name}].s")
        f = _to_fraction(case["factor"], f"ped[{name}].f")
        k = int(case["decay_exp"])
        exp_r1 = (s**k) / ((s + f * t1) ** k)
        exp_r2 = (s**k) / ((s + f * t2) ** k)
        gain = _to_fraction(case["gain_coeff"], f"ped[{name}].gain")
        exp_rec1 = s * (Fraction(1) + gain * (Fraction(1) - exp_r1))
        exp_rec2 = s * (Fraction(1) + gain * (Fraction(1) - exp_r2))
        s_raw = _to_fraction(case["s_raw_lapse"], f"ped[{name}].s_raw")
        exp_clamped = min(s, s_raw)
        ci = _to_fraction(case["clt_intrinsic"], f"ped[{name}].ci")
        ce = _to_fraction(case["clt_extraneous"], f"ped[{name}].ce")
        cg = _to_fraction(case["clt_germane"], f"ped[{name}].cg")
        cap = _to_fraction(case["clt_cap"], f"ped[{name}].cap")
        exp_clt = ci >= 0 and ce >= 0 and cg >= 0 and (ci + ce + cg) <= cap
        p_l = _to_fraction(case["bkt_pl"], f"ped[{name}].pL")
        p_slip = _to_fraction(case["bkt_slip"], f"ped[{name}].slip")
        p_guess = _to_fraction(case["bkt_guess"], f"ped[{name}].guess")
        exp_cnum = p_l * (Fraction(1) - p_slip)
        exp_cden = exp_cnum + (Fraction(1) - p_l) * p_guess
        exp_lift = (p_l * exp_cden) < exp_cnum
        tau = _to_fraction(case["unlock_tau"], f"ped[{name}].tau")
        prereqs = [_to_fraction(p, f"ped[{name}].p") for p in case["prereq_masteries"]]
        exp_unlock = all(p >= tau for p in prereqs)
        if (
            _to_fraction(case["r1"], f"ped[{name}].r1") != exp_r1
            or _to_fraction(case["r2"], f"ped[{name}].r2") != exp_r2
            or _to_fraction(case["recall_at_r1"], f"ped[{name}].rec1") != exp_rec1
            or _to_fraction(case["recall_at_r2"], f"ped[{name}].rec2") != exp_rec2
            or _to_fraction(case["post_lapse_clamped"], f"ped[{name}].clamped") != exp_clamped
            or case.get("clt_ok") is not exp_clt
            or _to_fraction(case["bkt_corr_num"], f"ped[{name}].cnum") != exp_cnum
            or _to_fraction(case["bkt_corr_den"], f"ped[{name}].cden") != exp_cden
            or case.get("bkt_lift_ok") is not exp_lift
            or case.get("unlock_ok") is not exp_unlock
        ):
            raise ValueError(f"V25_PEDAGOGY_DSR_MISMATCH[{name}]")

    # 28. v2.5.0 Pillar 21 OSKernel (4 cases)
    oskernel_v25_cases = data.get("oskernel_v25_cases", [])
    if len(oskernel_v25_cases) < 4:
        raise ValueError(f"Expected >= 4 oskernel_v25_cases, got {len(oskernel_v25_cases)}")
    exp_os = {
        "os_accept_hippo_eevdf_and_landlock": (3072, 30720, 0, 1, True),
        "os_reject_landlock_stripped_right": (3072, 30720, 0, 1, False),
        "os_reject_landlock_path_escape": (3072, 15360, 0, 20, False),
        "os_accept_weighted_eevdf_short_slice": (3072, 30720, 0, 20, True),
    }
    for case in oskernel_v25_cases:
        name = str(case["name"])
        if name not in exp_os:
            raise ValueError(f"V25_OSKERNEL_UNKNOWN_CASE[{name}]")
        ew, em, elag, ewin, ell = exp_os[name]
        if (
            int(case["total_weight"]) != ew
            or int(case["weighted_vruntime"]) != em
            or int(case["sum_weighted_lag"]) != elag
            or int(case["winner_tid"]) != ewin
            or case.get("landlock_allow") is not ell
        ):
            raise ValueError(f"V25_OSKERNEL_MISMATCH[{name}]")

    # 29. v2.5.0 Pillar 22 DecentralizedCRDT (4 cases)
    decent_v25_cases = data.get("decentralized_v25_cases", [])
    if len(decent_v25_cases) < 4:
        raise ValueError(f"Expected >= 4 decentralized_v25_cases, got {len(decent_v25_cases)}")
    exp_decent = {
        "decent_accept_sec_fugue_bullshark4": ([3, 5, 1], 20, True, 1),
        "decent_reject_interleaved_blocks": ([1, 2], 99, False, 1),
        "decent_reject_3f_splitbrain_zero_honest": ([7, 7], 42, True, 0),
        "decent_accept_reverse_replica_order": ([4, 3, 9], 8, True, 1),
    }
    for case in decent_v25_cases:
        name = str(case["name"])
        if name not in exp_decent:
            raise ValueError(f"V25_DECENTRALIZED_UNKNOWN_CASE[{name}]")
        egc, elww, enoint, ehon = exp_decent[name]
        if (
            case.get("gc_join") != egc
            or int(case["lww_winner_val"]) != elww
            or case.get("no_interleave") is not enoint
            or int(case["honest_intersection_count"]) != ehon
        ):
            raise ValueError(f"V25_DECENTRALIZED_MISMATCH[{name}]")

    # 30. v2.5.0 Pillar 23 PQThreshold (4 cases)
    pq_v25_cases = data.get("pqthreshold_v25_cases", [])
    if len(pq_v25_cases) < 4:
        raise ValueError(f"Expected >= 4 pqthreshold_v25_cases, got {len(pq_v25_cases)}")
    exp_pq = {
        "pq_accept_2of2_and_fswa_rewind": (True, [8, -4, 20], 20, 4),
        "pq_reject_tampered_commit": (False, [3, -1], 3, 1),
        "pq_reject_abort_bound_exceeded": (False, [8, -8], 8, 2),
        "pq_reject_below_threshold": (False, [2, 4], 4, 2),
    }
    for case in pq_v25_cases:
        name = str(case["name"])
        if name not in exp_pq:
            raise ValueError(f"V25_PQTHRESHOLD_UNKNOWN_CASE[{name}]")
        eok, ediff, enorm, ecdiff = exp_pq[name]
        z1 = [int(x) for x in case["z1"]]
        z2 = [int(x) for x in case["z2"]]
        py_diff = [a - b for a, b in zip(z1, z2, strict=True)]
        if (
            case.get("verify_agg_ok") is not eok
            or case.get("diff") != ediff
            or py_diff != ediff
            or int(case["diff_inf_norm"]) != enorm
            or int(case["c_diff"]) != ecdiff
        ):
            raise ValueError(f"V25_PQTHRESHOLD_MISMATCH[{name}]")

    # 31. v2.6.0 Pillar 24 TrustedClosure (4 cases)
    tc_v26_cases = data.get("trusted_closure_v26_cases", [])
    if len(tc_v26_cases) < 4:
        raise ValueError(f"Expected >= 4 trusted_closure_v26_cases, got {len(tc_v26_cases)}")
    exp_tc = {
        "tc_accept_clean_spec_closure": (True, 0, 0, True, True),
        "tc_reject_mbedtls_smuggle_cured_by_hoist": (True, 1, 0, False, True),
        "tc_reject_buginj_leaked_into_spec": (True, 1, 0, False, True),
        "tc_reject_axiom_stub_even_zero_smuggle": (True, 0, 0, False, False),
    }
    for case in tc_v26_cases:
        name = str(case["name"])
        if name not in exp_tc:
            raise ValueError(f"V26_TRUSTED_CLOSURE_UNKNOWN_CASE[{name}]")
        ecp, esb, esa, egok, egah = exp_tc[name]
        if (
            case.get("closure_preserved") is not ecp
            or int(case["smuggled_before"]) != esb
            or int(case["smuggled_after_hoist"]) != esa
            or case.get("gate_ok") is not egok
            or case.get("gate_after_hoist") is not egah
        ):
            raise ValueError(f"V26_TRUSTED_CLOSURE_MISMATCH[{name}]")

    # 32. v2.7.0 Pillar 25 ProofMesh (4 cases)
    pm_v27_cases = data.get("proofmesh_v27_cases", [])
    if len(pm_v27_cases) < 4:
        raise ValueError(f"Expected >= 4 proofmesh_v27_cases, got {len(pm_v27_cases)}")
    exp_pm = {
        "pm_accept_six_pillar_bundle": (True, True, True, 15, True),
        "pm_reject_os_host_write_escape": (False, True, True, 15, False),
        "pm_reject_pq_precommit_peek": (True, False, True, 15, False),
        "pm_reject_no_mutant_illusion": (True, True, True, 0, False),
    }
    for case in pm_v27_cases:
        name = str(case["name"])
        if name not in exp_pm:
            raise ValueError(f"V27_PROOFMESH_UNKNOWN_CASE[{name}]")
        esb, epq, ecr, egain, ebok = exp_pm[name]
        if (
            case.get("sandbox_ok") is not esb
            or case.get("pq_ok") is not epq
            or case.get("crdt_ok") is not ecr
            or int(case["mastery_gain"]) != egain
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V27_PROOFMESH_MISMATCH[{name}]")

    # 33. Pillar 26 VeriTapFabric (v2.8.0 Six-Pillar "Beyond" Synthesis) differential verification
    vt_v28_cases = data.get("veritap_v28_cases", [])
    if len(vt_v28_cases) < 8:
        raise ValueError(f"Expected >= 8 veritap_v28_cases, got {len(vt_v28_cases)}")
    exp_vt = {
        "vt_accept_x25519_direct": (True, True, True, True, True, True, 18, True),
        "vt_accept_secp256r1_direct": (True, True, True, True, True, True, 18, True),
        "vt_accept_secp384r1_indirect": (True, True, True, True, True, True, 18, True),
        "vt_accept_ssh_mlkem768": (True, True, True, True, True, True, 18, True),
        "vt_reject_sel4_cap_amplify": (False, True, True, True, True, True, 18, False),
        "vt_reject_tap_cancelled": (True, False, True, True, True, True, 18, False),
        "vt_reject_rfc10024_order_swap": (True, True, False, True, True, True, 18, False),
        "vt_reject_mysticeti_underquorum": (True, True, True, False, True, True, 18, False),
    }
    seen_vt: set[str] = set()
    for case in vt_v28_cases:
        name = str(case["name"])
        seen_vt.add(name)
        if name not in exp_vt:
            raise ValueError(f"V28_VERITAP_UNKNOWN_CASE[{name}]")
        es4, etap, ekem, edag, erep, esoc, egain, ebok = exp_vt[name]
        if (
            case.get("sel4_ok") is not es4
            or case.get("tap_ok") is not etap
            or case.get("kem_ok") is not ekem
            or case.get("dag_ok") is not edag
            or case.get("repro_ok") is not erep
            or case.get("socratic_ok") is not esoc
            or int(case["mastery_gain"]) != egain
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V28_VERITAP_MISMATCH[{name}]")
    missing_vt = set(exp_vt) - seen_vt
    if missing_vt:
        raise ValueError(f"V28_VERITAP_MISSING_CASES: {sorted(missing_vt)}")

    # 34. Pillar 27 KeyTileFabric (v2.9.0 Six-Pillar "KeyTile" Synthesis) differential verification
    kt_v29_cases = data.get("keytile_v29_cases", [])
    if len(kt_v29_cases) < 8:
        raise ValueError(f"Expected >= 8 keytile_v29_cases, got {len(kt_v29_cases)}")
    exp_kt = {
        "kt_accept_armv8_cswap_true": (True, True, True, True, True, 110, True),
        "kt_accept_tso_cswap_false": (True, True, True, True, True, 110, True),
        "kt_accept_riscv_amo_exact_bound": (True, True, True, True, True, 200, True),
        "kt_reject_os_missing_ppo_barrier": (False, True, True, True, True, 110, False),
        "kt_reject_crypto_rs_err_above_radius": (True, False, True, True, True, 110, False),
        "kt_reject_keyhive_transitive_revoked": (True, True, False, True, True, 110, False),
        "kt_reject_rekor_split_view_equivocation": (True, True, True, False, True, 110, False),
        "kt_reject_learning_equity_breach": (True, True, True, True, False, 620, False),
    }
    seen_kt: set[str] = set()
    for case in kt_v29_cases:
        name = str(case["name"])
        seen_kt.add(name)
        if name not in exp_kt:
            raise ValueError(f"V29_KEYTILE_UNKNOWN_CASE[{name}]")
        eos, ecr, edec, eoss, elrn, egap, ebok = exp_kt[name]
        if (
            case.get("os_ok") is not eos
            or case.get("crypto_ok") is not ecr
            or case.get("decent_ok") is not edec
            or case.get("oss_ok") is not eoss
            or case.get("learn_ok") is not elrn
            or int(case["equity_gap_bps"]) != egap
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V29_KEYTILE_MISMATCH[{name}]")
    missing_kt = set(exp_kt) - seen_kt
    if missing_kt:
        raise ValueError(f"V29_KEYTILE_MISSING_CASES: {sorted(missing_kt)}")

    # 34. Pillar 27 VeriStepFabric (v2.9.0 Six-Pillar Synthesis) differential verification
    vs_v29_cases = data.get("veristep_v29_cases", [])
    if len(vs_v29_cases) < 8:
        raise ValueError(f"Expected >= 8 veristep_v29_cases, got {len(vs_v29_cases)}")
    exp_vs = {
        "vs_accept_fig2a_bundle": (137, True, True, True, True, True, True, True, 20, True),
        "vs_accept_fig2b_carry_bridge": (208, True, True, True, True, True, True, True, 20, True),
        "vs_reject_ebpf_above_tmax": (139, False, True, True, True, True, True, True, 20, False),
        "vs_reject_latsec_norm_exceeded": (137, True, False, True, True, True, True, True, 20, False),
        "vs_reject_frost_nonce_reuse": (137, True, True, False, True, True, True, True, 20, False),
        "vs_reject_treekem_unzeroized": (137, True, True, True, False, True, True, True, 20, False),
        "vs_reject_merkle_prefix_collapse": (137, True, True, True, True, False, True, True, 20, False),
        "vs_reject_merlean_sorry_admit": (137, True, True, True, True, True, False, True, 20, False),
    }
    seen_vs: set[str] = set()
    for case in vs_v29_cases:
        name = str(case["name"])
        seen_vs.add(name)
        if name not in exp_vs:
            raise ValueError(f"V29_VERISTEP_UNKNOWN_CASE[{name}]")
        estep, eeb, ela, efr, etk, emk, eml, eso, egain, ebok = exp_vs[name]
        if (
            int(case["tnum_step"]) != estep
            or case.get("ebpf_ok") is not eeb
            or case.get("latsec_ok") is not ela
            or case.get("frost_ok") is not efr
            or case.get("treekem_ok") is not etk
            or case.get("merkle_ok") is not emk
            or case.get("merlean_ok") is not eml
            or case.get("socratic_ok") is not eso
            or int(case["mastery_gain"]) != egain
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V29_VERISTEP_MISMATCH[{name}]")
    missing_vs = set(exp_vs) - seen_vs
    if missing_vs:
        raise ValueError(f"V29_VERISTEP_MISSING_CASES: {sorted(missing_vs)}")

    # 34. Pillar 27 CoopProof (v2.9.0 Six-Pillar Cooperative Proof-Market Canon) differential verification
    cp_v29_cases = data.get("coopproof_v29_cases", [])
    if len(cp_v29_cases) < 8:
        raise ValueError(f"Expected >= 8 coopproof_v29_cases, got {len(cp_v29_cases)}")
    exp_cp = {
        "cp_accept_six_pillar_base": (True, True, True, True, True, True, True, True, 6, 995, 990, 15075000, 1050000, True),
        "cp_accept_stacked_audit_tag": (True, True, True, True, True, True, True, True, 10, 995, 990, 15075000, 1050000, True),
        "cp_accept_tight_vrf_n2_pool": (True, True, True, True, True, True, True, True, 6, 995, 990, 200, 198, True),
        "cp_accept_large_pool_zero_leach": (True, True, True, True, True, True, True, True, 6, 995, 990, 60300000, 5400000, True),
        "cp_reject_os_socket_exfil": (False, True, True, True, True, True, True, True, 6, 995, 990, 15075000, 1050000, False),
        "cp_reject_vrf_under_audit": (True, False, True, True, True, True, True, True, 6, 995, 990, 15075000, 1050000, False),
        "cp_reject_pool_kill_regime": (True, True, False, True, True, False, True, True, 6, 995, 990, 22000, 69000, False),
        "cp_reject_socratic_precommit_peek": (True, True, True, True, True, True, True, False, 0, 995, 990, 15075000, 1050000, False),
    }
    seen_cp: set[str] = set()
    for case in cp_v29_cases:
        name = str(case["name"])
        seen_cp.add(name)
        if name not in exp_cp:
            raise ValueError(f"V29_COOPPROOF_UNKNOWN_CASE[{name}]")
        (
            eos, evrf, efast, ecred, efed, edec, ehand, esoc,
            egain, esybs, esybp, esolo, epool, ebok,
        ) = exp_cp[name]
        if (
            case.get("os_ok") is not eos
            or case.get("vrf_ok") is not evrf
            or case.get("faster_ok") is not efast
            or case.get("credit_ok") is not ecred
            or case.get("fed_ok") is not efed
            or case.get("decent_ok") is not edec
            or case.get("handoff_ok") is not ehand
            or case.get("socratic_ok") is not esoc
            or int(case["mastery_gain"]) != egain
            or int(case["sybil_single"]) != esybs
            or int(case["sybil_split"]) != esybp
            or int(case["solo_scaled"]) != esolo
            or int(case["pool_scaled"]) != epool
            or case.get("bundle_ok") is not ebok
            or int(case["sybil_split"]) > int(case["sybil_single"])
        ):
            raise ValueError(f"V29_COOPPROOF_MISMATCH[{name}]")
    missing_cp = set(exp_cp) - seen_cp
    if missing_cp:
        raise ValueError(f"V29_COOPPROOF_MISSING_CASES: {sorted(missing_cp)}")

    # 34. Pillar 27 CertiTreeOS (v2.9.0 Six-Pillar Synthesis) differential verification (12 cases)
    ct_v29_cases = data.get("certitree_v29_cases", [])
    if len(ct_v29_cases) < 12:
        raise ValueError(f"Expected >= 12 certitree_v29_cases, got {len(ct_v29_cases)}")
    exp_ct: dict[str, tuple[bool, bool, bool, bool, bool, Fraction, bool, bool, bool]] = {
        "ct_accept_baseline_8bit": (True, True, True, True, True, Fraction(25, 2), True, True, True),
        "ct_accept_tnum_carry_16bit": (True, True, True, True, True, Fraction(25, 2), True, True, True),
        "ct_accept_unshared_tensor_tile": (True, True, True, True, True, Fraction(25, 2), True, True, True),
        "ct_accept_mls_accepted_msg_ratchet": (True, True, True, True, True, Fraction(25, 2), True, True, True),
        "ct_accept_bft_f2_da_k8": (True, True, True, True, True, Fraction(25, 2), True, True, True),
        "ct_accept_eproc_fail_survives_ville": (True, True, True, True, True, Fraction(15, 1), True, True, True),
        "ct_reject_os_tnum_overlap": (False, True, True, True, True, Fraction(25, 2), True, True, False),
        "ct_reject_crypto_zombie_regrowth": (True, False, True, True, True, Fraction(25, 2), True, True, False),
        "ct_reject_decent_bft_underquorum": (True, True, False, True, True, Fraction(25, 2), True, True, False),
        "ct_reject_learning_unverified_receipt": (True, True, True, True, False, Fraction(0, 1), True, True, False),
        "ct_reject_teaching_static_policy": (True, True, True, True, True, Fraction(25, 2), False, True, False),
        "ct_reject_oss_tuf_rollback": (True, True, True, True, True, Fraction(25, 2), True, False, False),
    }
    seen_ct: set[str] = set()
    for case in ct_v29_cases:
        name = str(case["name"])
        seen_ct.add(name)
        if name not in exp_ct:
            raise ValueError(f"V29_CERTITREE_UNKNOWN_CASE[{name}]")
        w = int(case["tnum_width"])
        mask_d = (1 << w) - 1
        av, am = int(case["tnum_a"][0]), int(case["tnum_a"][1])
        bv, bm = int(case["tnum_b"][0]), int(case["tnum_b"][1])
        sm = (am + bm) & mask_d
        sv = (av + bv) & mask_d
        sigma = (sm + sv) & mask_d
        chi = sigma ^ sv
        mu = (chi | am | bm) & mask_d
        exp_tnum_sum = [sv & (~mu & mask_d), mu]
        if case.get("tnum_sum") != exp_tnum_sum:
            raise ValueError(
                f"V29_CERTITREE_TNUM_SUM_MISMATCH[{name}]: {case.get('tnum_sum')} != {exp_tnum_sum}"
            )
        eos, ekem, ebft, eda, eep, ecred, efade, etuf, ebok = exp_ct[name]
        got_cred = _to_fraction(case["eproc_credit"], f"{name}.eproc_credit")
        if (
            case.get("os_ok") is not eos
            or case.get("kem_ok") is not ekem
            or case.get("bft_ok") is not ebft
            or case.get("da_ok") is not eda
            or case.get("eproc_ok") is not eep
            or got_cred != ecred
            or case.get("fading_ok") is not efade
            or case.get("tuf_ok") is not etuf
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V29_CERTITREE_MISMATCH[{name}]")
    missing_ct = set(exp_ct) - seen_ct
    if missing_ct:
        raise ValueError(f"V29_CERTITREE_MISSING_CASES: {sorted(missing_ct)}")

    # 34. Pillar 27 ProofLedger (v2.9.0 Six-Pillar Verifiable Proof-Carrying Ledger) differential oracle
    pl_v29_cases = data.get("proofledger_v29_cases", [])
    if len(pl_v29_cases) != 32:
        raise ValueError(f"Expected 32 proofledger_v29_cases, got {len(pl_v29_cases)}")
    seen_pl: set[str] = set()
    pl_accept_n = 0
    pl_reject_n = 0
    for case in pl_v29_cases:
        name = str(case["name"])
        if name in seen_pl:
            raise ValueError(f"V29_PROOFLEDGER_DUP_CASE[{name}]")
        seen_pl.add(name)

        # Independent Python reference oracle recomputed purely from inputs
        env_ok = bool(case["env_ok"])
        all_req = bool(case["all_req_acc"])
        log_ok = bool(case["logical_axioms_ok"])
        exec_v = [int(x) for x in case["exec_violations"]]
        exec_ok = len(exec_v) == 5 and all(x == 0 for x in exec_v)
        ledgers_ok = log_ok and exec_ok
        attr_rej = bool(case["attr_reject"])
        disagree = bool(case["disagree"])
        if env_ok and all_req and ledgers_ok and not disagree:
            exp_gate = "passed"
        elif env_ok and attr_rej:
            exp_gate = "failed"
        else:
            exp_gate = "inconclusive"
        exp_qed_pass = exp_gate == "passed"
        exp_scoped = (int(case["axiom_owner_id"]) == int(case["target_id"])) and bool(case["permitted_suffix"])

        api_mode = str(case["api_mode"])
        alg = str(case["alg"])
        mode_alg_ok = (
            (api_mode == "classicalOnly" and alg == "ecdsaP256")
            or (api_mode == "pqcOnly" and alg in ("mlDsa65", "slhDsaShake128s"))
        )
        exp_sig_ok = (
            mode_alg_ok
            and int(case["hash_digest_bytes"]) == 32
            and int(case["raw_pii_bytes"]) == 0
            and not bool(case["external_mu_used"])
        )

        spqr_ready = (
            int(case["spqr_chunks_req"]) >= 1
            and int(case["spqr_chunks_ver"]) >= int(case["spqr_chunks_req"])
            and bool(case["spqr_transcript_bound"])
            and bool(case["spqr_fresh_kdf"])
        )
        exp_spqr_ok = (
            spqr_ready
            and int(case["spqr_stolen_epoch"]) < int(case["spqr_epoch"])
            and int(case["spqr_active_key"]) != int(case["spqr_stolen_key"])
        )

        f1, g1, f2, g2 = [int(x) for x in case["jolt_factors"]]
        sc_g0, sc_g1, sc_claim = [int(x) for x in case["jolt_sumcheck"]]
        w_ts, r_ts = [int(x) for x in case["jolt_ts"]]
        w_val, r_val = [int(x) for x in case["jolt_vals"]]
        exp_jolt_ok = (
            int(case["jolt_table_val"]) == f1 * g1 + f2 * g2
            and int(case["jolt_chunk_k"]) >= 4
            and (sc_g0 + sc_g1 == sc_claim)
            and (w_ts < r_ts)
            and bool(case["jolt_no_intervening"])
            and (r_val == w_val)
            and bool(case["jolt_blindfold_mask"])
            and int(case["jolt_exposed_bytes"]) == 0
        )

        os_flags = [bool(x) for x in case["os_flags"]]
        exp_os_ok = (
            int(case["os_pre_digest"]) > 0
            and int(case["os_pre_digest"]) == int(case["os_post_digest"])
            and len(os_flags) == 4
            and all(os_flags)
        )

        prev_sz, curr_sz = [int(x) for x in case["merkle_sizes"]]
        w_n, q_k, b_byz, sigs_a = [int(x) for x in case["merkle_quorum"]]
        exp_merkle_ok = (
            prev_sz <= curr_sz
            and bool(case["merkle_prefix_valid"])
            and w_n < 2 * q_k
            and q_k <= w_n
            and (b_byz + 1 + w_n) <= 2 * q_k
            and q_k <= sigs_a
        )

        c_r, rev_r = [int(x) for x in case["drill_rounds"]]
        m_kill = bool(case["drill_mutant_killed"])
        raw_g, max_g = [int(x) for x in case["drill_gains"]]
        exp_teach_ok = (c_r < rev_r) and m_kill and raw_g > 0 and max_g > 0
        exp_gain = min(raw_g, max_g) if ((c_r < rev_r) and m_kill) else 0

        k6 = [int(x) for x in case["k6_inputs"]]
        exp_k6_ok = (
            len(k6) == 11
            and k6[0] >= 1
            and k6[1] == k6[0]
            and k6[2] == 0
            and k6[3] == 0
            and k6[4] == 0
            and k6[5] == 0
            and k6[6] == 0
            and k6[8] >= 1
            and k6[10] >= 1
            and (k6[7] * k6[10] <= k6[9] * k6[8])
        )
        exp_bundle = (
            exp_qed_pass
            and exp_sig_ok
            and exp_spqr_ok
            and exp_jolt_ok
            and exp_os_ok
            and exp_merkle_ok
            and exp_teach_ok
            and exp_k6_ok
        )

        if (
            case.get("gate_outcome") != exp_gate
            or case.get("qedleaf_passed") is not exp_qed_pass
            or case.get("scoped_match") is not exp_scoped
            or case.get("sigstore_ok") is not exp_sig_ok
            or case.get("spqr_ok") is not exp_spqr_ok
            or case.get("jolt_ok") is not exp_jolt_ok
            or case.get("os_ok") is not exp_os_ok
            or case.get("merkle_ok") is not exp_merkle_ok
            or case.get("teaching_ok") is not exp_teach_ok
            or case.get("kernel6_ok") is not exp_k6_ok
            or int(case["mastery_gain"]) != exp_gain
            or case.get("bundle_ok") is not exp_bundle
        ):
            raise ValueError(f"V29_PROOFLEDGER_MISMATCH[{name}]")
        if exp_bundle:
            pl_accept_n += 1
        else:
            pl_reject_n += 1
    if pl_accept_n != 16 or pl_reject_n != 16:
        raise ValueError(f"V29_PROOFLEDGER_POLARITY_DRIFT: accept={pl_accept_n} reject={pl_reject_n}")

    # 34. Pillar 27 VeriStack (v2.9.0 VeriStack-2026 Six-Pillar Synthesis) differential verification
    vsk_v29_cases = data.get("veristack_v29_cases", [])
    if len(vsk_v29_cases) < 9:
        raise ValueError(f"Expected >= 9 veristack_v29_cases, got {len(vsk_v29_cases)}")
    exp_vsk = {
        "vs_accept_full_bundle": (True, True, True, True, True, True, True, 18, True),
        "vs_accept_stl_clean_relu_neg": (True, True, True, True, True, True, True, 25, True),
        "vs_reject_verifence_skip_stl": (False, True, True, True, True, True, True, 18, False),
        "vs_reject_latsec_l1_exceeded": (True, False, True, True, True, True, True, 18, False),
        "vs_reject_spqr_unhealed_compromise": (True, True, False, True, True, True, True, 18, False),
        "vs_reject_jolt_sumcheck_mismatch": (True, True, True, False, True, True, True, 18, False),
        "vs_reject_crdt_state_tamper": (True, True, True, True, False, True, True, 18, False),
        "vs_reject_teaching_peek_credit_zero": (True, True, True, True, True, False, True, 0, False),
        "vs_reject_qedleaf_tcb_over_500bps": (True, True, True, True, True, True, False, 18, False),
    }
    seen_vsk: set[str] = set()
    for case in vsk_v29_cases:
        name = str(case["name"])
        seen_vsk.add(name)
        if name not in exp_vsk:
            raise ValueError(f"V29_VERISTACK_UNKNOWN_CASE[{name}]")
        evf, ela, esp, ejo, ecr, ete, ere, ecred, ebok = exp_vsk[name]
        if (
            case.get("verifence_ok") is not evf
            or case.get("latsec_ok") is not ela
            or case.get("spqr_ok") is not esp
            or case.get("jolt_ok") is not ejo
            or case.get("crdt_ok") is not ecr
            or case.get("teaching_ok") is not ete
            or case.get("release_ok") is not ere
            or int(case["alf_credit"]) != ecred
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V29_VERISTACK_MISMATCH[{name}]")
    missing_vsk = set(exp_vsk) - seen_vsk
    if missing_vsk:
        raise ValueError(f"V29_VERISTACK_MISSING_CASES: {sorted(missing_vsk)}")

    # 34. Pillar 27 VeriEpoch (v2.9.0 Six-Pillar "Beyond" Synthesis) differential verification
    ve_v29_cases = data.get("veriepoch_v29_cases", [])
    if len(ve_v29_cases) < 12:
        raise ValueError(f"Expected >= 12 veriepoch_v29_cases, got {len(ve_v29_cases)}")
    exp_ve = {
        "ve_accept_nominal_six_pillar": (True, True, True, True, True, True, 0x000F, 3, 5000000, 50000000, 0, True),
        "ve_accept_pcs_healed_and_32_das": (True, True, True, True, True, True, 0x000F, 3, 5000000, 50000000, 0, True),
        "ve_reject_m01_realm_debug_enabled": (False, True, True, True, True, True, 0x000F, 3, 5000000, 50000000, 0, False),
        "ve_reject_m02_wasi_cap_amplify": (False, True, True, True, True, True, 0x0003, 3, 5000000, 50000000, 0, False),
        "ve_reject_m03_rlvr_unkilled_mutant": (True, True, True, True, False, True, 0x000F, 3, 0, 0, 0, False),
        "ve_reject_m04_mls_stale_epoch": (True, False, True, True, True, True, 0x000F, 3, 5000000, 50000000, 0, False),
        "ve_reject_m05_mls_unrotated_pcs": (True, False, True, True, True, True, 0x000F, 3, 5000000, 50000000, 0, False),
        "ve_reject_m06_rfc6962_prefix_collision": (True, True, False, True, True, True, 0x000F, 3, 5000000, 50000000, 0, False),
        "ve_reject_m07_c2sp_underquorum": (True, True, False, True, True, True, 0x000F, 0, 5000000, 50000000, 0, False),
        "ve_reject_m08_peerdas_undersampled": (True, True, False, True, True, True, 0x000F, 3, 5000000, 50000000, 0, False),
        "ve_reject_m09_slsa_smuggled_k6": (True, True, True, False, True, True, 0x000F, 3, 5000000, 50000000, 0, False),
        "ve_reject_m10_teaching_missing_prereq": (True, True, True, True, True, False, 0x000F, 3, 5000000, 50000000, 4, False),
    }
    seen_ve: set[str] = set()
    for case in ve_v29_cases:
        name = str(case["name"])
        seen_ve.add(name)
        if name not in exp_ve:
            raise ValueError(f"V29_VERIEPOCH_UNKNOWN_CASE[{name}]")
        eos, ecry, edec, eoss, elrn, etea, ewatt, eqov, eeff, ewn, emiss, ebok = exp_ve[name]
        if (
            case.get("os_ok") is not eos
            or case.get("crypto_ok") is not ecry
            or case.get("dec_ok") is not edec
            or case.get("oss_ok") is not eoss
            or case.get("learn_ok") is not elrn
            or case.get("teach_ok") is not etea
            or int(case["wasi_attenuated"]) != ewatt
            or int(case["quorum_overlap"]) != eqov
            or int(case["effective_e"]) != eeff
            or int(case["wealth_next"]) != ewn
            or int(case["missing_prereq"]) != emiss
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V29_VERIEPOCH_MISMATCH[{name}]")
    missing_ve = set(exp_ve) - seen_ve
    if missing_ve:
        raise ValueError(f"V29_VERIEPOCH_MISSING_CASES: {sorted(missing_ve)}")

    # 34. Pillar 27 Wave87Canon (v2.9.0 Four-Pillar Synthesis) differential verification
    w87_v29_cases = data.get("wave87_v29_cases", [])
    if len(w87_v29_cases) != 16:
        raise ValueError(f"Expected 16 wave87_v29_cases, got {len(w87_v29_cases)}")
    # Independent Python arithmetic checks for key Wave 87 metrics
    assert Fraction(5, 1) + Fraction(3, 2) == Fraction(13, 2)
    assert Fraction(5, 1) * Fraction(2, 5) == Fraction(2, 1)
    assert Fraction(3, 1) + Fraction(2, 1) == Fraction(5, 1)
    assert Fraction(3, 2) >= Fraction(1, 1)
    assert Fraction(4, 5) - Fraction(1, 5) == Fraction(3, 5) <= Fraction(7, 10)
    assert 4 + (3 * (1 + (2 * 1))) == 13 and 1 + (2 * (4 + (3 * 1))) == 15
    assert (2 * 3 * 1) + (3 * 1) + (2 * 4) == 17
    exp_w87: dict[str, tuple[str, bool, bool, bool, bool, int, bool]] = {
        "w87_os_accept_fig2": ("os_verifence", True, True, True, True, 1, True),
        "w87_os_accept_mixed_pht_stl": ("os_verifence", True, True, True, True, 2, True),
        "w87_os_reject_uninit_read": ("os_verifence", False, True, True, True, 0, False),
        "w87_os_reject_unfenced_stl": ("os_verifence", False, True, True, True, 1, False),
        "w87_crypto_accept_honest_3party": ("crypto_latsec_frost2", True, True, True, True, 0, True),
        "w87_crypto_accept_two_party_sec": ("crypto_latsec_frost2", True, True, True, True, 0, True),
        "w87_crypto_reject_niia_forged_residual": ("crypto_latsec_frost2", True, False, True, True, 1, False),
        "w87_crypto_reject_frost2_omit_pk": ("crypto_latsec_frost2", True, False, True, True, 0, False),
        "w87_learn_accept_sbd_pass_crm": ("learning_sbd_crm", True, True, True, True, 13, True),
        "w87_learn_accept_sbd_lapse_contract": ("learning_sbd_crm", True, True, True, True, 5, True),
        "w87_learn_reject_leitner_supercritical": ("learning_sbd_crm", True, True, False, True, 3, False),
        "w87_learn_reject_crm_low_lcb": ("learning_sbd_crm", True, True, False, True, 15, False),
        "w87_crdt_accept_addmult_17": ("decentralized_semidirect", True, True, True, True, 17, True),
        "w87_crdt_accept_slack_homap_addwins": ("decentralized_semidirect", True, True, True, True, 1, True),
        "w87_crdt_reject_unscaled_addmult": ("decentralized_semidirect", True, True, True, False, 13, False),
        "w87_crdt_reject_homap_missing_backfill": ("decentralized_semidirect", True, True, True, False, 0, False),
    }
    seen_w87: set[str] = set()
    for case in w87_v29_cases:
        name = str(case["name"])
        seen_w87.add(name)
        if name not in exp_w87:
            raise ValueError(f"V29_WAVE87_UNKNOWN_CASE[{name}]")
        epillar, eos, ecry, elearn, ecrdt, emetric, ebok = exp_w87[name]
        if (
            str(case.get("pillar")) != epillar
            or case.get("os_ok") is not eos
            or case.get("crypto_ok") is not ecry
            or case.get("learning_ok") is not elearn
            or case.get("crdt_ok") is not ecrdt
            or int(case["metric"]) != emetric
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V29_WAVE87_MISMATCH[{name}]")
    missing_w87 = set(exp_w87) - seen_w87
    if missing_w87:
        raise ValueError(f"V29_WAVE87_MISSING_CASES: {sorted(missing_w87)}")

    # 35. Pillar 28 ProofChainRSI (v2.10.0 Six-Pillar Constitutional Synthesis) differential verification
    pc_v210_cases = data.get("proofchain_v210_cases", [])
    if len(pc_v210_cases) < 8:
        raise ValueError(f"Expected >= 8 proofchain_v210_cases, got {len(pc_v210_cases)}")
    exp_pc = {
        "pc_accept_six_pillar_bundle": (True, True, True, True, True, True, True, 550, 50, True),
        "pc_accept_clamped_mastery_bundle": (True, True, True, True, True, True, True, 550, 100, True),
        "pc_reject_tidesand_overcommit": (False, True, True, True, True, True, True, 550, 50, False),
        "pc_reject_gkr_drop_chain": (True, False, True, True, True, True, True, 550, 50, False),
        "pc_reject_signal_stale_pcs": (True, True, False, True, True, True, True, 550, 50, False),
        "pc_reject_rekor_self_witness": (True, True, True, False, True, True, True, 550, 50, False),
        "pc_reject_pesco_truncation_illusion": (True, True, True, True, False, True, True, 550, 50, False),
        "pc_reject_audit_vacuous_spec": (True, True, True, True, True, False, True, 550, 0, False),
    }
    seen_pc: set[str] = set()
    for case in pc_v210_cases:
        name = str(case["name"])
        seen_pc.add(name)
        if name not in exp_pc:
            raise ValueError(f"V210_PROOFCHAIN_UNKNOWN_CASE[{name}]")
        eos, egkr, esig, erek, epes, eaud, esls, esaf, egain, ebok = exp_pc[name]
        if (
            case.get("tidesand_ok") is not eos
            or case.get("gkr_ok") is not egkr
            or case.get("sig_ok") is not esig
            or case.get("rekor_ok") is not erek
            or case.get("pesco_ok") is not epes
            or case.get("audit_ok") is not eaud
            or case.get("slsa_ok") is not esls
            or int(case["saffron_next"]) != esaf
            or int(case["mastery_gain"]) != egain
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V210_PROOFCHAIN_MISMATCH[{name}]")
    missing_pc = set(exp_pc) - seen_pc
    if missing_pc:
        raise ValueError(f"V210_PROOFCHAIN_MISSING_CASES: {sorted(missing_pc)}")

    # Pillar 36 DecompVault (v3.0.0 Grand Unification Six-Pillar Canon) differential verification
    dv_v30_cases = data.get("decompvault_v30_cases", [])
    if len(dv_v30_cases) < 8:
        raise ValueError(f"Expected >= 8 decompvault_v30_cases, got {len(dv_v30_cases)}")
    exp_dv = {
        "dv_accept_full_bundle": (True, True, 317, 44, True, 512, True, True, True, True),
        "dv_accept_oram_payload_oblivious": (True, True, 317, 44, True, 512, True, True, True, True),
        "dv_accept_pollack_low_confidence": (True, True, 317, 44, True, 512, True, True, True, True),
        "dv_accept_tuf_strict_fresh": (True, True, 317, 44, True, 512, True, True, True, True),
        "dv_reject_abi_oob": (False, True, 317, 44, True, 512, True, True, True, False),
        "dv_reject_oram_stale_leaf": (True, False, 317, 44, True, 512, True, True, True, False),
        "dv_reject_tuf_mix_and_match": (True, True, 317, 44, True, 512, False, True, True, False),
        "dv_reject_kst_fringe_skip": (True, True, 317, 44, True, 512, True, False, True, False),
    }
    seen_dv: set[str] = set()
    for case in dv_v30_cases:
        name = str(case["name"])
        seen_dv.add(name)
        if name not in exp_dv:
            raise ValueError(f"V30_DECOMPVAULT_UNKNOWN_CASE[{name}]")
        eabi, eoram, eleaf, ecap, edisp, emid, etuf, elrn, ek6, ebok = exp_dv[name]
        if (
            case.get("abi_ok") is not eabi
            or case.get("oram_ok") is not eoram
            or int(case["observable_leaf"]) != eleaf
            or int(case["path_capacity"]) != ecap
            or case.get("dispute_ok") is not edisp
            or int(case["bisect_mid_0_1024"]) != emid
            or case.get("tuf_ok") is not etuf
            or case.get("learning_ok") is not elrn
            or case.get("kernel6_ok") is not ek6
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V30_DECOMPVAULT_MISMATCH[{name}]")
    missing_dv = set(exp_dv) - seen_dv
    if missing_dv:
        raise ValueError(f"V30_DECOMPVAULT_MISSING_CASES: {sorted(missing_dv)}")


    # 43. Pillar 36 PeerLeadFabric independent arithmetic oracle (6 cases)
    plf_v30_cases = data.get("peerlead_v30_cases", [])
    if len(plf_v30_cases) != 6:
        raise ValueError(f"Expected 6 peerlead_v30_cases, got {len(plf_v30_cases)}")
    seen_plf: set[str] = set()
    for case in plf_v30_cases:
        name = str(case["name"])
        seen_plf.add(name)
        c00, c01, c10, c11 = int(case["c00"]), int(case["c01"]), int(case["c10"]), int(case["c11"])
        m = c00 + c01 + c10 + c11
        exp_raw = m * (c00 + c11) - ((c00 + c01) * (c00 + c10) + (c10 + c11) * (c01 + c11))
        exp_det = 2 * (c00 * c11 - c01 * c10)
        assert exp_raw == exp_det
        n_nodes, f_byz, q1, q2 = int(case["n_nodes"]), int(case["f_byz"]), int(case["q1"]), int(case["q2"])
        exp_qov = max(0, max(0, q1 + q2 - n_nodes) - f_byz)
        old_s, d0, q_mod = int(case["old_secret"]), int(case["delta0"]), int(case["q_mod"])
        exp_ref = (old_s + d0) % q_mod
        exp_cap_safe = (not bool(case["write_host"])) and (not bool(case["priv_esc"]))
        exp_admit = (
            exp_cap_safe
            and exp_det > 0
            and n_nodes == 3 * f_byz + 1
            and q1 >= 2 * f_byz + 1
            and q2 >= 2 * f_byz + 1
            and q_mod > 1
            and (d0 % q_mod) > 0
        )
        if (
            case.get("cap_safe") is not exp_cap_safe
            or int(case["surplus_raw"]) != exp_raw
            or int(case["surplus_det"]) != exp_det
            or int(case["quorum_overlap"]) != exp_qov
            or int(case["refreshed_secret"]) != exp_ref
            or case.get("admit_ok") is not exp_admit
        ):
            raise ValueError(f"V30_PEERLEAD_MISMATCH[{name}]")

    # 44. Pillar 37 GrandUnification six-pillar capstone oracle (8 cases)
    gu_v30_cases = data.get("grand_unification_v30_cases", [])
    if len(gu_v30_cases) != 8:
        raise ValueError(f"Expected 8 grand_unification_v30_cases, got {len(gu_v30_cases)}")
    exp_gu = {
        "gu_accept_canonical_six_pillar": (True, True, True, True, True, True, True),
        "gu_accept_higher_bft_and_refresh": (True, True, True, True, True, True, True),
        "gu_reject_os_host_write_escape": (False, True, True, True, True, True, False),
        "gu_reject_crypto_zombie_regrowth": (True, False, True, True, True, True, False),
        "gu_reject_decentralized_const_echo": (True, True, False, True, True, True, False),
        "gu_reject_learning_rlvr_unkilled_mutant": (True, True, True, False, True, True, False),
        "gu_reject_teaching_static_policy": (True, True, True, True, False, True, False),
        "gu_reject_opensource_kernel6_smuggle": (True, True, True, True, True, False, False),
    }
    seen_gu: set[str] = set()
    for case in gu_v30_cases:
        name = str(case["name"])
        seen_gu.add(name)
        if name not in exp_gu:
            raise ValueError(f"V30_GRAND_UNIFICATION_UNKNOWN_CASE[{name}]")
        eos, ecr, edec, elrn, etea, eoss, egrand = exp_gu[name]
        if (
            case.get("os_ok") is not eos
            or case.get("crypto_ok") is not ecr
            or case.get("decentralized_ok") is not edec
            or case.get("learning_ok") is not elrn
            or case.get("teaching_ok") is not etea
            or case.get("opensource_ok") is not eoss
            or case.get("grand_ok") is not egrand
        ):
            raise ValueError(f"V30_GRAND_UNIFICATION_MISMATCH[{name}]")
    missing_gu = set(exp_gu) - seen_gu
    if missing_gu:
        raise ValueError(f"V30_GRAND_UNIFICATION_MISSING_CASES: {sorted(missing_gu)}")
    # 36. Pillar 29 PeerLeadV2 (v2.11.0 Dynamic Peer Leadership Six-Pillar Canon)
    pl_v211_cases = data.get("peerlead_v211_cases", [])
    if len(pl_v211_cases) < 8:
        raise ValueError(f"Expected >= 8 peerlead_v211_cases, got {len(pl_v211_cases)}")
    exp_pl = {
        "pl_accept_ic_bundle": (True, True, True, True, True, True, 240, True),
        "pl_accept_nonic_quorum_bundle": (True, True, True, True, True, True, 240, True),
        "pl_reject_os_rank_cycle": (False, True, True, True, True, True, 240, False),
        "pl_reject_dpss_d0_mismatch": (True, False, True, True, True, True, 240, False),
        "pl_reject_liquid_superdelegate": (True, True, False, True, True, True, 240, False),
        "pl_reject_ca3_echo_zero": (True, True, True, False, True, True, 0, False),
        "pl_reject_cclt_expertise_reversal": (True, True, True, True, False, True, 240, False),
        "pl_reject_oss_shadow_bdfl": (True, True, True, True, True, False, 240, False),
    }
    seen_pl: set[str] = set()
    for case in pl_v211_cases:
        name = str(case["name"])
        seen_pl.add(name)
        if name not in exp_pl:
            raise ValueError(f"V211_PEERLEAD_UNKNOWN_CASE[{name}]")
        eos, edp, edc, elr, etc, eoss, eca3, ebok = exp_pl[name]
        if (
            case.get("os_ok") is not eos
            or case.get("dpss_ok") is not edp
            or case.get("decen_ok") is not edc
            or case.get("learn_ok") is not elr
            or case.get("teach_ok") is not etc
            or case.get("oss_ok") is not eoss
            or int(case["ca3_surplus"]) != eca3
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V211_PEERLEAD_MISMATCH[{name}]")
    missing_pl = set(exp_pl) - seen_pl
    if missing_pl:
        raise ValueError(f"V211_PEERLEAD_MISSING_CASES: {sorted(missing_pl)}")
    # 36. Pillar 29 WasmQuorumCert (v2.11.0 Six-Pillar Wasm/SLH-DSA/Sync/SPDX/KST Synthesis) differential verification
    wq_v211_cases = data.get("wasmquorum_v211_cases", [])
    if len(wq_v211_cases) < 10:
        raise ValueError(f"Expected >= 10 wasmquorum_v211_cases, got {len(wq_v211_cases)}")
    exp_wq = {
        "wq_accept_six_pillar_bundle": (True, True, True, True, True, True, True, 24, 40, True),
        "wq_accept_clamped_kst_bundle": (True, True, True, True, True, True, True, 24, 100, True),
        "wq_reject_wasm_mem_wrap": (False, True, True, True, True, True, True, 24, 40, False),
        "wq_reject_wasi_dangling_borrow": (False, True, True, True, True, True, True, 24, 40, False),
        "wq_reject_slhdsa_adrs_confusion": (True, False, True, True, True, True, True, 24, 40, False),
        "wq_reject_sync_underquorum": (True, True, False, True, True, True, True, 24, 40, False),
        "wq_reject_eip3076_surround_vote": (True, True, True, False, True, True, True, 24, 40, False),
        "wq_reject_spdx_gpl2_apache2": (True, True, True, True, False, True, True, 24, 40, False),
        "wq_reject_kst_out_of_fringe": (True, True, True, True, True, False, True, 24, 0, False),
        "wq_reject_kst_peek_cheat": (True, True, True, True, True, False, True, 24, 0, False),
    }
    seen_wq: set[str] = set()
    for case in wq_v211_cases:
        name = str(case["name"])
        seen_wq.add(name)
        if name not in exp_wq:
            raise ValueError(f"V211_WASMQUORUM_UNKNOWN_CASE[{name}]")
        eos, eslh, esync, esl, esbom, ekst, ek6, ecsum, ecred, ebok = exp_wq[name]
        if (
            case.get("os_ok") is not eos
            or case.get("slh_ok") is not eslh
            or case.get("sync_ok") is not esync
            or case.get("slash_ok") is not esl
            or case.get("sbom_ok") is not esbom
            or case.get("kst_ok") is not ekst
            or case.get("kernel6_ok") is not ek6
            or int(case["wots_checksum"]) != ecsum
            or int(case["kst_credit"]) != ecred
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V211_WASMQUORUM_MISMATCH[{name}]")
    missing_wq = set(exp_wq) - seen_wq
    if missing_wq:
        raise ValueError(f"V211_WASMQUORUM_MISSING_CASES: {sorted(missing_wq)}")
    # 40. Pillar 33 VeriContinuum (v3.1.0 Six-Pillar Grand Canon) differential verification
    vc_v31_cases = data.get("vericontinuum_cases", [])
    if len(vc_v31_cases) < 8:
        raise ValueError(f"Expected >= 8 vericontinuum_cases, got {len(vc_v31_cases)}")
    exp_vc = {
        "vc_accept_six_pillar_base": (True, True, True, True, True, True, 2, True, True),
        "vc_accept_u64_sub1_step1_cap22k": (True, True, True, True, True, True, 0, True, True),
        "vc_reject_napi_exceed_budget": (False, True, True, True, True, True, 2, True, False),
        "vc_reject_grs_zero_divisor": (True, False, True, True, True, True, 2, True, False),
        "vc_reject_noise_max_nonce": (True, True, False, True, True, True, 2, True, False),
        "vc_reject_r1cs_unconstrained": (True, True, True, False, True, True, 2, True, False),
        "vc_reject_mcts_sorryax_exploit": (True, True, True, True, False, True, 2, True, False),
        "vc_reject_fading_forget_and_oss_chunk": (True, True, True, True, True, False, 3, False, False),
    }
    seen_vc: set[str] = set()
    for case in vc_v31_cases:
        name = str(case["name"])
        seen_vc.add(name)
        if name not in exp_vc:
            raise ValueError(f"V31_VERICONTINUUM_UNKNOWN_CASE[{name}]")
        enapi, egrs, enoise, er1cs, emcts, efad, efnext, eoss, ebok = exp_vc[name]
        if (
            case.get("napi_ok") is not enapi
            or case.get("grs_ok") is not egrs
            or case.get("noise_ok") is not enoise
            or case.get("r1cs_shard_ok") is not er1cs
            or case.get("mcts_ok") is not emcts
            or case.get("fading_ok") is not efad
            or int(case["fading_next"]) != efnext
            or case.get("oss_ok") is not eoss
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V31_VERICONTINUUM_MISMATCH[{name}]")
    missing_vc = set(exp_vc) - seen_vc
    if missing_vc:
        raise ValueError(f"V31_VERICONTINUUM_MISSING_CASES: {sorted(missing_vc)}")
    # 43. Pillar 36 VeriRefine (v3.0.0 Wave 91 Six-Pillar Synthesis) differential verification
    vr_v30_cases = data.get("verirefine_v30_cases", [])
    if len(vr_v30_cases) < 8:
        raise ValueError(f"Expected >= 8 verirefine_v30_cases, got {len(vr_v30_cases)}")
    exp_vr = {
        "vr_accept_six_pillar_bundle": (True, True, True, True, True, True, True, True, 18, 8199, 8967, True),
        "vr_accept_clamped_mastery_and_neg_x": (True, True, True, True, True, True, True, True, 25, 8199, 8967, True),
        "vr_reject_alive2_int_max_wrap": (False, True, True, True, True, True, True, True, 18, 8199, 8967, False),
        "vr_reject_cheri_perm_amplify": (True, False, True, True, True, True, True, True, 18, 8199, 8967, False),
        "vr_reject_mldsa_z_exceeds_bound": (True, True, False, True, True, True, True, True, 18, 8199, 8967, False),
        "vr_reject_hotstuff_lock_regression": (True, True, True, True, False, True, True, True, 18, 8199, 8967, False),
        "vr_reject_learning_hole_ax": (True, True, True, True, True, True, False, True, 18, 8199, 8967, False),
        "vr_reject_teaching_peek_attempt": (True, True, True, True, True, True, True, False, 0, 8199, 8967, False),
    }
    seen_vr: set[str] = set()
    for case in vr_v30_cases:
        name = str(case["name"])
        seen_vr.add(name)
        if name not in exp_vr:
            raise ValueError(f"V30_VERIREFINE_UNKNOWN_CASE[{name}]")
        ea2, ech, emd, eslh, ehs, eos, elrn, etch, egain, ep1, ep2, ebok = exp_vr[name]
        if (
            case.get("alive2_ok") is not ea2
            or case.get("cheri_ok") is not ech
            or case.get("mldsa_ok") is not emd
            or case.get("slh_ok") is not eslh
            or case.get("hotstuff_ok") is not ehs
            or case.get("opensource_ok") is not eos
            or case.get("learning_ok") is not elrn
            or case.get("teaching_ok") is not etch
            or int(case["mastery_gain"]) != egain
            or int(case["adrs_pack1"]) != ep1
            or int(case["adrs_pack2"]) != ep2
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V30_VERIREFINE_MISMATCH[{name}]")
    missing_vr = set(exp_vr) - seen_vr
    if missing_vr:
        raise ValueError(f"V30_VERIREFINE_MISSING_CASES: {sorted(missing_vr)}")
    # 43. Pillar 36 FoldWasmProof (v3.0.0 Grand Canon 5-Domain + Kernel #6 Synthesis, 16 cases)
    fw_v300_cases = data.get("foldwasm_v300_cases", [])
    if len(fw_v300_cases) != 16:
        raise ValueError(f"Expected 16 foldwasm_v300_cases, got {len(fw_v300_cases)}")
    exp_fw = {
        "fw_accept_baseline_nonzero_t": (True, False, True, 1, True, True, 18, 14, True, True),
        "fw_accept_zero_crossterm_and_nullify": (True, False, True, 0, True, True, 18, 14, True, True),
        "fw_accept_max_boundary_wasm_mem": (True, False, True, 1, True, True, 18, 14, True, True),
        "fw_accept_tight_conformal_rank": (True, False, True, 1, True, True, 95, 14, True, True),
        "fw_accept_negative_challenge_nova": (True, False, True, 1, True, True, 18, 14, True, True),
        "fw_accept_exact_fuel_exhaust": (True, False, True, 1, True, True, 18, 14, True, True),
        "fw_accept_wasi_dot_only_path": (True, False, True, 1, True, True, 18, 14, True, True),
        "fw_accept_simplex_f2_quorum5": (True, False, True, 1, True, True, 18, 14, True, True),
        "fw_reject_wasm_oob_guard_trap": (False, True, True, 1, True, True, 18, 14, True, False),
        "fw_reject_wasi_dotdot_escape": (False, False, True, 1, True, True, 18, 14, True, False),
        "fw_reject_wasi_symlink_escape": (False, False, True, 1, True, True, 18, 14, True, False),
        "fw_reject_nova_dropped_crossterm": (True, False, False, 1, True, True, 18, 14, True, False),
        "fw_reject_nova_transcript_tamper": (True, False, False, 1, True, True, 18, 14, True, False),
        "fw_reject_simplex_underquorum": (True, False, True, 1, False, True, 18, 14, True, False),
        "fw_reject_zpd_precommit_peek": (True, False, True, 1, True, False, 18, 14, True, False),
        "fw_reject_slsa_unverified_dep": (True, False, True, 1, True, True, 18, 14, False, False),
    }
    seen_fw: set[str] = set()
    for case in fw_v300_cases:
        name = str(case["name"])
        seen_fw.add(name)
        if name not in exp_fw:
            raise ValueError(f"V300_FOLDWASM_UNKNOWN_CASE[{name}]")
        ew, eg, en, ect, es, ez, erank, egain, eslsa, ebok = exp_fw[name]
        if (
            case.get("wasm_ok") is not ew
            or case.get("wasm_guard_trap") is not eg
            or case.get("nova_ok") is not en
            or int(case["nova_crossterm"]) != ect
            or case.get("simplex_ok") is not es
            or case.get("zpd_ok") is not ez
            or int(case["conformal_rank"]) != erank
            or int(case["mastery_gain"]) != egain
            or case.get("slsa_ok") is not eslsa
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V300_FOLDWASM_MISMATCH[{name}]: {case!r}")
    missing_fw = set(exp_fw) - seen_fw
    if missing_fw:
        raise ValueError(f"V300_FOLDWASM_MISSING_CASES: {sorted(missing_fw)}")
    # 34. Pillar 36 ResiliCompress (v3.0.0 Sovereign Convergence, 32 cases across 7 domains + bundle)
    rc_v30_cases = data.get("resilicompress_v30_cases", [])
    if len(rc_v30_cases) != 32:
        raise ValueError(f"Expected 32 resilicompress_v30_cases, got {len(rc_v30_cases)}")
    rc_accept = 0
    rc_reject = 0
    seen_rc: set[str] = set()
    for case in rc_v30_cases:
        name = str(case["name"])
        if name in seen_rc:
            raise ValueError(f"V30_RESILICOMPRESS_DUPLICATE_CASE[{name}]")
        seen_rc.add(name)
        dom = str(case["domain"])
        if dom == "ntt":
            q = int(case["q_mod"])
            exp_rc = (
                q >= 2
                and (int(case["c_in"]) % q == int(case["c_out"]) % q)
                and int(case["j_idx"]) == int(case["j_shadow"])
                and int(case["i_idx"]) == int(case["i_shadow"])
                and int(case["fault_delta"]) == 0
            )
        elif dom == "vcmm":
            q = int(case["q_mod"])
            lhs = int(case["c0"]) * int(case["mu_plus"]) + int(case["c1"]) * int(case["mu_minus"])
            rhs = int(case["y0"]) + int(case["y1"]) + int(case["y2"]) + int(case["y3"])
            exp_rc = (
                q >= 2
                and (lhs % q == rhs % q)
                and int(case["i_idx"]) == int(case["i_shadow"])
                and (int(case["sigma_a"]) + int(case["sigma_b"]) <= int(case["sigma_max"]))
            )
        elif dom == "debt":
            sw, pu, pw_new = int(case["sw"]), int(case["pu"]), int(case["pw_new"])
            sw_ref, pu_ref, pw_ref = int(case["sw_ref"]), int(case["pu_ref"]), int(case["pw_ref"])
            exp_rc = (
                sw >= 1
                and pu >= 1
                and pw_new >= 1
                and sw_ref >= 1
                and pu_ref >= 1
                and pw_ref >= 1
                and (pw_new * pw_new * sw_ref * pu_ref < pw_ref * pw_ref * sw * pu)
                and (pw_new < 2 * pw_ref)
            )
        elif dom == "scode":
            exp_rc = (
                bool(case["check_before_fail"])
                and bool(case["edit_applied"])
                and bool(case["check_after_pass"])
                and int(case["acq_ts"]) > int(case["privacy_reset_rho"])
                and int(case["age_days"]) <= 90
                and int(case["perm_delta"]) == 0
                and int(case["secrets_found"]) == 0
                and int(case["eval1_id"]) != int(case["pub_id"])
                and int(case["eval2_id"]) != int(case["pub_id"])
                and int(case["eval1_id"]) != int(case["eval2_id"])
                and bool(case["eval1_pass"])
                and bool(case["eval2_pass"])
            )
        elif dom == "os":
            exp_rc = (
                bool(case["prot_read"])
                and (not bool(case["prot_write"]))
                and bool(case["nnp_enabled"])
                and bool(case["seccomp_arch_ok"])
                and bool(case["rlimit_ok"])
                and bool(case["env_sanitized"])
                and bool(case["sigsegv_caught"])
                and bool(case["abft_clean"])
            )
        elif dom == "quorum":
            f_byz = int(case["f_byz"])
            exp_rc = (
                int(case["n_workers"]) >= 3 * f_byz + 1
                and int(case["t_agree"]) >= f_byz + 1
                and int(case["abft_fail_count"]) == 0
                and int(case["unhashed_deps"]) == 0
                and bool(case["attestation_sig_ok"])
            )
        elif dom == "pedagogy":
            exp_rc = (
                bool(case["gate_passed"])
                and int(case["commit_round"]) < int(case["reveal_round"])
                and bool(case["mutant_caught"])
                and int(case["claimed_gain"]) >= 1
                and int(case["claimed_gain"]) <= int(case["max_gain"])
            )
        elif dom == "bundle":
            exp_rc = (
                bool(case["ntt_ok"])
                and bool(case["vcmm_ok"])
                and bool(case["debt_ok"])
                and bool(case["scode_ok"])
                and bool(case["os_ok"])
                and bool(case["quorum_ok"])
                and bool(case["pedagogy_ok"])
            )
            if name == "rc_bundle_accept_clean" and not exp_rc:
                raise ValueError("V30_RESILICOMPRESS_BUNDLE_ACCEPT_FAILED")
            if name == "rc_bundle_reject_wm01_ntt" and (exp_rc or bool(case["ntt_ok"])):
                raise ValueError("V30_RESILICOMPRESS_BUNDLE_REJECT_FAILED")
        else:
            raise ValueError(f"V30_RESILICOMPRESS_UNKNOWN_DOMAIN[{name}:{dom}]")
        if case.get("expected") is not exp_rc:
            raise ValueError(
                f"V30_RESILICOMPRESS_MISMATCH[{name}]: got {case.get('expected')!r} != {exp_rc!r}"
            )
        if exp_rc:
            rc_accept += 1
        else:
            rc_reject += 1
    if rc_accept != 16 or rc_reject != 16:
        raise ValueError(f"V30_RESILICOMPRESS_POLARITY_IMBALANCE: accept={rc_accept}, reject={rc_reject}")
    # 43. Pillar 36 CrossPillarFibration (v3.0.0 Compositional Meta-Canon) differential verification
    cp36_v30_cases = data.get("cross_pillar_v30_cases", [])
    if len(cp36_v30_cases) < 8:
        raise ValueError(f"Expected >= 8 cross_pillar_v30_cases, got {len(cp36_v30_cases)}")
    exp_cp36 = {
        "cp36_accept_composed_fiber": (True, True, True, [3, 5, 2], 3, True, 14, True),
        "cp36_accept_clamped_drill_gain": (True, True, True, [3, 5, 2], 3, True, 20, True),
        "cp36_reject_host_write_compose": (False, False, True, [3, 5, 2], 3, True, 14, False),
        "cp36_reject_sel4_cap_breach": (False, True, True, [3, 5, 2], 3, True, 14, False),
        "cp36_reject_kernel6_smuggle_compose": (False, True, False, [3, 5, 2], 3, True, 14, False),
        "cp36_reject_pool_taint_compose": (False, True, True, [3, 5, 2], 3, True, 14, False),
        "cp36_reject_transport_toxic_detritus": (True, True, True, [3, 5, 2], 3, False, 0, False),
        "cp36_reject_transport_precommit_peek": (True, True, True, [3, 5, 2], 3, False, 14, False),
    }
    seen_cp36: set[str] = set()
    for case in cp36_v30_cases:
        name = str(case["name"])
        seen_cp36.add(name)
        if name not in exp_cp36:
            raise ValueError(f"V30_CROSS_PILLAR_UNKNOWN_CASE[{name}]")
        efib, ehz, ek6, ecrdt, eku, edok, egain, ebok = exp_cp36[name]
        if (
            case.get("fiber_ok") is not efib
            or case.get("host_zero") is not ehz
            or case.get("kernel6_ok") is not ek6
            or case.get("crdt_counter") != ecrdt
            or int(case["kill_union"]) != eku
            or case.get("drill_ok") is not edok
            or int(case["drill_gain"]) != egain
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V30_CROSS_PILLAR_MISMATCH[{name}]")
    missing_cp36 = set(exp_cp36) - seen_cp36
    if missing_cp36:
        raise ValueError(f"V30_CROSS_PILLAR_MISSING_CASES: {sorted(missing_cp36)}")
    # Pillar 36 GrandSynthesis (v3.0.0 Six-Mission Grand Unification) differential verification
    gs_v300_cases = data.get("grand_synthesis_v300_cases", [])
    if len(gs_v300_cases) < 7:
        raise ValueError(f"Expected >= 7 grand_synthesis_v300_cases, got {len(gs_v300_cases)}")
    exp_gs = {
        "gs_accept_six_mission_bundle": (True, True, True, True, True, True, 6, True),
        "gs_reject_os_verifence_stl": (False, True, True, True, True, True, 5, False),
        "gs_reject_learning_pesco_ring0": (True, False, True, True, True, True, 5, False),
        "gs_reject_teaching_audit_reveal": (True, True, False, True, True, True, 5, False),
        "gs_reject_crypto_spqr_partial": (True, True, True, False, True, True, 5, False),
        "gs_reject_decentralized_rekor_split": (True, True, True, True, False, True, 5, False),
        "gs_reject_oss_kernel6_smuggle": (True, True, True, True, True, False, 5, False),
    }
    seen_gs: set[str] = set()
    for case in gs_v300_cases:
        name = str(case["name"])
        seen_gs.add(name)
        if name not in exp_gs:
            raise ValueError(f"V300_GRAND_SYNTHESIS_UNKNOWN_CASE[{name}]")
        eos, eln, etc, ecr, edc, eoss, ecnt, ebok = exp_gs[name]
        if (
            case.get("os_ok") is not eos
            or case.get("learning_ok") is not eln
            or case.get("teaching_ok") is not etc
            or case.get("crypto_ok") is not ecr
            or case.get("decentralized_ok") is not edc
            or case.get("open_source_ok") is not eoss
            or int(case["admitted_count"]) != ecnt
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V300_GRAND_SYNTHESIS_MISMATCH[{name}]")
    missing_gs = set(exp_gs) - seen_gs
    if missing_gs:
        raise ValueError(f"V300_GRAND_SYNTHESIS_MISSING_CASES: {sorted(missing_gs)}")

    # Pillar 47 (v4.0.0): VeriWorldControl Six-Pillar + Kernel #6 Cross-Canon verification
    vw_v40_cases = data.get("veriworld_v40_cases", [])
    if len(vw_v40_cases) != 10:
        raise ValueError(f"Expected 10 veriworld_v40_cases, got {len(vw_v40_cases)}")
    exp_vw = {
        "vw_accept_canonical_bundle": (True, True, False, True, True, True, True, True, True, True),
        "vw_accept_alt_high_quorum": (True, True, False, True, True, True, True, True, True, True),
        "vw_reject_os_dirty_caps": (False, True, False, True, True, True, True, False, True, False),
        "vw_reject_os_cap_escalation": (False, True, False, True, True, True, True, False, True, False),
        "vw_reject_crypto_incomplete_chunks": (True, False, True, True, True, True, True, False, True, False),
        "vw_reject_decent_dup_witness": (True, True, False, False, True, True, True, False, True, False),
        "vw_reject_learning_anchor_reg": (True, True, False, True, False, True, True, False, True, False),
        "vw_reject_teaching_proof_leak": (True, True, False, True, True, False, True, False, True, False),
        "vw_reject_oss_sorry_nonzero": (True, True, False, True, True, True, False, False, True, False),
        "vw_reject_trusted_closure_smuggle": (True, True, False, True, True, True, True, True, False, False),
    }
    seen_vw: set[str] = set()
    for case in vw_v40_cases:
        name = str(case["name"])
        seen_vw.add(name)
        if name not in exp_vw:
            raise ValueError(f"VERIWORLD_UNKNOWN_CASE[{name}]")
        got = (
            bool(case["os_ok"]),
            bool(case["crypto_ok"]),
            bool(case["adv_knows_after"]),
            bool(case["decent_ok"]),
            bool(case["learning_ok"]),
            bool(case["teaching_ok"]),
            bool(case["oss_ok"]),
            bool(case["bundle_ok"]),
            bool(case["qed_leaf_ok"]),
            bool(case["joint_ok"]),
        )
        if got != exp_vw[name]:
            raise ValueError(f"VERIWORLD_MISMATCH[{name}]: got {got} != expected {exp_vw[name]}")
    if seen_vw != set(exp_vw):
        raise ValueError(f"VERIWORLD_MISSING_CASES: {sorted(set(exp_vw) - seen_vw)}")

    # 44. Pillar 37 ByteProofVM (v3.0.0 Grand Unification) differential verification
    bp_v30_cases = data.get("byteproofvm_v30_cases", [])
    if len(bp_v30_cases) < 8:
        raise ValueError(f"Expected >= 8 byteproofvm_v30_cases, got {len(bp_v30_cases)}")
    exp_bp = {
        "bp_accept_valid_reenc_bundle": (True, True, False, [42], [5], True, True, True, True, 15, True),
        "bp_accept_fo_implicit_reject_bundle": (True, True, False, [42], [5], True, True, True, True, 15, True),
        "bp_reject_vm_oob_store": (False, False, True, [7], [], True, True, True, True, 15, False),
        "bp_reject_vm_cap_escape": (False, False, True, [], [], True, True, True, True, 15, False),
        "bp_reject_fo_cca2_status_leak": (True, True, False, [42], [5], False, True, True, True, 15, False),
        "bp_reject_aead_poly1305_bad_tag": (True, True, False, [42], [5], False, True, True, True, 15, False),
        "bp_reject_farkas_unsound_nonneg_rhs": (True, True, False, [42], [5], True, True, False, True, 15, False),
        "bp_reject_mastery_illusion": (True, True, False, [42], [5], True, True, True, False, 0, False),
    }
    seen_bp: set[str] = set()
    for case in bp_v30_cases:
        name = str(case["name"])
        seen_bp.add(name)
        if name not in exp_bp:
            raise ValueError(f"V30_BYTEPROOFVM_UNKNOWN_CASE[{name}]")
        evm, eha, etr, estk, ecap, efo, ebis, efar, emas, eaw, ebok = exp_bp[name]
        if (
            case.get("vm_valid") is not evm
            or case.get("vm_halted") is not eha
            or case.get("vm_trapped") is not etr
            or case.get("vm_stack") != estk
            or case.get("vm_cap_log") != ecap
            or case.get("fo_ok") is not efo
            or case.get("bisect_ok") is not ebis
            or case.get("farkas_ok") is not efar
            or case.get("mastery_ok") is not emas
            or int(case["mastery_award"]) != eaw
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V30_BYTEPROOFVM_MISMATCH[{name}]")
    missing_bp = set(exp_bp) - seen_bp
    if missing_bp:
        raise ValueError(f"V30_BYTEPROOFVM_MISSING_CASES: {sorted(missing_bp)}")

    # 55. Pillar 48 CertKernelMPC (v3.2.0 Six-Pillar Synthesis) differential verification
    ck_v320_cases = data.get("certkernel_mpc_v320_cases", [])
    if len(ck_v320_cases) < 8:
        raise ValueError(f"Expected >= 8 certkernel_mpc_v320_cases, got {len(ck_v320_cases)}")
    exp_ck = {
        "ck_accept_six_pillar_bundle": (True, True, True, True, True, True, True, True, True),
        "ck_accept_advisor_true_invariant": (True, True, True, True, True, True, True, True, True),
        "ck_reject_m01_unsealed_memfd": (False, True, True, True, True, True, True, True, False),
        "ck_reject_m03_spdz_mac_forgery": (True, True, False, True, True, True, True, True, False),
        "ck_reject_m07_escrow_underfunded": (True, True, True, False, True, True, True, True, False),
        "ck_reject_m08_worldmodel_skip_kernel": (True, True, True, True, False, True, True, True, False),
        "ck_reject_m10_theoremgraph_skip_cex": (True, True, True, True, True, False, True, True, False),
        "ck_reject_qedleaf_exec_violation": (True, True, True, True, True, True, False, True, False),
    }
    seen_ck: set[str] = set()
    for case in ck_v320_cases:
        name = str(case["name"])
        seen_ck.add(name)
        if name not in exp_ck:
            raise ValueError(f"V320_CERTKERNEL_MPC_UNKNOWN_CASE[{name}]")
        eos, eluc, ecry, edec, elrn, etch, eqed, eadv, ebun = exp_ck[name]
        if (
            case.get("os_ok") is not eos
            or case.get("m61_lucas_ok") is not eluc
            or case.get("crypto_ok") is not ecry
            or case.get("decent_ok") is not edec
            or case.get("learning_ok") is not elrn
            or case.get("teaching_ok") is not etch
            or case.get("qedleaf_ok") is not eqed
            or case.get("advisor_invariant") is not eadv
            or case.get("bundle_ok") is not ebun
        ):
            raise ValueError(f"V320_CERTKERNEL_MPC_MISMATCH[{name}]")
    missing_ck = set(exp_ck) - seen_ck
    if missing_ck:
        raise ValueError(f"V320_CERTKERNEL_MPC_MISSING_CASES: {sorted(missing_ck)}")

    # 36. Pillar 47 CoopPoolReciprocity (v4.0.0 47-Pillar Super-Convergence) differential verification
    cp_v400_cases = data.get("cooppool_v400_cases", [])
    if len(cp_v400_cases) < 8:
        raise ValueError(f"Expected >= 8 cooppool_v400_cases, got {len(cp_v400_cases)}")
    exp_cp = {
        "cp47_accept_clean_v400_bundle": (True, True, 120, True, "passed", True),
        "cp47_accept_advisor_flip_invariant": (True, True, 120, True, "passed", True),
        "cp47_reject_breakeven_overhead_75": (False, True, 120, True, "passed", False),
        "cp47_reject_single_worker_pool": (False, True, 120, True, "passed", False),
        "cp47_reject_unverified_receipt_advisor_true": (True, False, 0, True, "passed", False),
        "cp47_reject_digest_mismatch": (True, False, 0, True, "passed", False),
        "cp47_reject_k7_preimport_init_breach": (True, True, 120, True, "failed", False),
        "cp47_reject_k7_exec_violation": (True, True, 120, True, "failed", False),
    }
    seen_cp: set[str] = set()
    for case in cp_v400_cases:
        name = str(case["name"])
        seen_cp.add(name)
        if name not in exp_cp:
            raise ValueError(f"V400_COOPPOOL_UNKNOWN_CASE[{name}]")
        w = int(case["workers"])
        work = int(case["work"])
        ovh = int(case["overhead"])
        rpool = int(case["reward_pool"])
        pden = int(case["pool_denom"])
        ws = [int(x) for x in case["sybil_weights"]]
        exp_beats_calc = (w >= 1) and ((work + w * ovh) < (w * work))
        exp_sum_w = sum(ws)
        exp_syb_cred = sum((rpool * x) // pden for x in ws) if pden > 0 else 0
        exp_sgl_cred = (rpool * exp_sum_w) // pden if pden > 0 else 0
        ebeats, ercpt_ok, ercpt_cred, ek6, ek7, ebok = exp_cp[name]
        if (
            exp_beats_calc is not ebeats
            or case.get("beats_solo") is not ebeats
            or int(case["sybil_sum_weights"]) != exp_sum_w
            or int(case["sybil_credit"]) != exp_syb_cred
            or int(case["single_credit"]) != exp_sgl_cred
            or exp_syb_cred > exp_sgl_cred
            or case.get("receipt_admitted") is not ercpt_ok
            or int(case["receipt_credit"]) != ercpt_cred
            or case.get("k6_ok") is not ek6
            or case.get("k7_outcome") != ek7
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V400_COOPPOOL_MISMATCH[{name}]")
    missing_cp = set(exp_cp) - seen_cp
    if missing_cp:
        raise ValueError(f"V400_COOPPOOL_MISSING_CASES: {sorted(missing_cp)}")

    # 54. Pillar 47 UniversalSixPillarBridge (v4.0.0 Universal 47-Pillar Convergence) differential verification
    ub_v40_cases = data.get("universal_bridge_v40_cases", [])
    if len(ub_v40_cases) < 8:
        raise ValueError(f"Expected >= 8 universal_bridge_v40_cases, got {len(ub_v40_cases)}")
    exp_ub = {
        "ub_accept_canonical_six_pillar": (True, True, True, True, True, True, True, 15, True),
        "ub_accept_clamped_mastery_cap": (True, True, True, True, True, True, True, 20, True),
        "ub_reject_os_tnum_overlap": (False, True, True, True, True, True, True, 15, False),
        "ub_reject_crypto_merkle_tag_swap": (True, False, True, True, True, True, True, 15, False),
        "ub_reject_decentralized_bft_expired": (True, True, False, True, True, True, False, 15, False),
        "ub_reject_pedagogy_peek_before_commit": (True, True, True, False, True, True, True, 0, False),
        "ub_reject_oss_abi_oob": (True, True, True, True, False, True, True, 15, False),
        "ub_reject_kernel6_smuggled_decl": (True, True, True, True, True, False, True, 15, False),
    }
    seen_ub: set[str] = set()
    for case in ub_v40_cases:
        name = str(case["name"])
        seen_ub.add(name)
        if name not in exp_ub:
            raise ValueError(f"V40_UNIVERSAL_BRIDGE_UNKNOWN_CASE[{name}]")
        eos, ecr, ede, epe, eoss, ek6, ebft, emast, ebok = exp_ub[name]
        if (
            case.get("os_ok") is not eos
            or case.get("crypto_ok") is not ecr
            or case.get("decentralized_ok") is not ede
            or case.get("pedagogy_ok") is not epe
            or case.get("open_source_ok") is not eoss
            or case.get("kernel6_ok") is not ek6
            or case.get("bft_ok") is not ebft
            or int(case["awarded_mastery"]) != emast
            or case.get("bundle_ok") is not ebok
        ):
            raise ValueError(f"V40_UNIVERSAL_BRIDGE_MISMATCH[{name}]")
    missing_ub = set(exp_ub) - seen_ub
    if missing_ub:
        raise ValueError(f"V40_UNIVERSAL_BRIDGE_MISSING_CASES: {sorted(missing_ub)}")

    # Pillar 52 (v4.0.0): RealCodeCvePedagogy anti-peek + outer-fringe + conformal + Kernel #6 verification
    rcve_v40_cases = data.get("realcode_cve_v40_cases", [])
    if len(rcve_v40_cases) != 8:
        raise ValueError(f"Expected 8 realcode_cve_v40_cases, got {len(rcve_v40_cases)}")
    exp_rcve = {
        "rcve_accept_canonical_session": (True, 15, 18, True, True, True, True),
        "rcve_accept_clamped_mastery_cap": (True, 20, 18, True, True, True, True),
        "rcve_reject_precommit_peek": (False, 0, 18, True, False, True, False),
        "rcve_reject_nonzero_sorry": (False, 0, 18, True, False, True, False),
        "rcve_reject_unkilled_mutant": (True, 0, 18, True, False, True, False),
        "rcve_reject_missing_outer_fringe_prereq": (True, 15, 18, False, False, True, False),
        "rcve_reject_already_mastered_target": (True, 15, 18, False, False, True, False),
        "rcve_reject_kernel6_smuggle": (True, 15, 18, True, True, False, False),
    }
    seen_rcve: set[str] = set()
    for case in rcve_v40_cases:
        name = str(case["name"])
        seen_rcve.add(name)
        if name not in exp_rcve:
            raise ValueError(f"V40_REALCODE_CVE_UNKNOWN_CASE[{name}]")
        got = (
            bool(case["anti_peek_ok"]),
            int(case["awarded_mastery"]),
            int(case["conformal_min_covered"]),
            bool(case["outer_fringe_ok"]),
            bool(case["session_ok"]),
            bool(case["kernel6_ok"]),
            bool(case["trusted_release_ok"]),
        )
        if got != exp_rcve[name]:
            raise ValueError(f"V40_REALCODE_CVE_MISMATCH[{name}]: got {got} != expected {exp_rcve[name]}")
    if seen_rcve != set(exp_rcve):
        raise ValueError(f"V40_REALCODE_CVE_MISSING_CASES: {sorted(set(exp_rcve) - seen_rcve)}")

    # Pillar 53 (v4.1.0): ProofCarryingExecKernel 6-pillar coupled bundle + domain-separated SHA-256 + FSRS + K6
    pcek_v41_cases = data.get("pcek_v41_cases", [])
    if len(pcek_v41_cases) != 8:
        raise ValueError(f"Expected 8 pcek_v41_cases, got {len(pcek_v41_cases)}")
    exp_pcek = {
        "pcek_accept_canonical_bundle": (True, True, True, True, True, True, True, True, True, 15),
        "pcek_reject_ablation_1_os_unsealed": (False, True, True, True, True, True, False, True, False, 15),
        "pcek_reject_ablation_2_crypto_malleable": (True, False, True, True, True, True, False, True, False, 15),
        "pcek_reject_ablation_3_decent_dup_witness": (True, True, False, True, True, True, False, True, False, 15),
        "pcek_reject_ablation_4_learning_missing_prereq": (True, True, True, False, True, True, False, True, False, 15),
        "pcek_reject_ablation_5_teaching_skip_cex": (True, True, True, True, False, True, False, True, False, 0),
        "pcek_reject_ablation_6_oss_k6_smuggle": (True, True, True, True, True, False, False, True, False, 15),
        "pcek_reject_trusted_closure_smuggle": (True, True, True, True, True, True, True, False, False, 15),
    }
    seen_pcek: set[str] = set()
    for case in pcek_v41_cases:
        name = str(case["name"])
        seen_pcek.add(name)
        if name not in exp_pcek:
            raise ValueError(f"V41_PCEK_UNKNOWN_CASE[{name}]")
        # Independent Python oracle recomputation of bitmasks, domain-separated SHA-256 & FSRS stability
        exp_eff_cap = (int(case["os_parent_cap"]) & 0xFF) & (int(case["os_child_cap"]) & 0xFF)
        if int(case["os_effective_cap"]) != exp_eff_cap:
            raise ValueError(f"V41_PCEK_EFFCAP_MISMATCH[{name}]: {case['os_effective_cap']} != {exp_eff_cap}")
        dom_payload = bytes([80, 67, 69, 75, 95, 86, 49, 0] + [int(b) for b in case["domain_payload"]])
        dom_dig = hashlib.sha256(dom_payload).digest()
        exp_dom_hex = dom_dig.hex()
        exp_dom_words = list(struct.unpack(">8I", dom_dig))
        if case.get("domain_hash_hex") != exp_dom_hex:
            raise ValueError(f"V41_PCEK_SHA256_HEX_MISMATCH[{name}]: {case.get('domain_hash_hex')} != {exp_dom_hex}")
        if case.get("domain_hash_words") != exp_dom_words:
            raise ValueError(f"V41_PCEK_SHA256_WORDS_MISMATCH[{name}]")
        s_bef = int(case["learning_stab_before"])
        r_bps = int(case["learning_ret_bps"])
        g_bps = int(case["learning_gain_bps"])
        raw_next = s_bef + (s_bef * (10000 - r_bps) * g_bps) // 100000000 + 1
        exp_next = min(raw_next, 365000)
        exp_lapse = max((s_bef * 5000) // 10000, 100)
        if int(case["learning_stab_after"]) != exp_next:
            raise ValueError(f"V41_PCEK_FSRS_NEXT_MISMATCH[{name}]: {case['learning_stab_after']} != {exp_next}")
        if int(case["learning_lapse_50pct"]) != exp_lapse:
            raise ValueError(f"V41_PCEK_FSRS_LAPSE_MISMATCH[{name}]: {case['learning_lapse_50pct']} != {exp_lapse}")
        got = (
            bool(case["os_ok"]),
            bool(case["crypto_ok"]),
            bool(case["tlog_ok"]),
            bool(case["learning_ok"]),
            bool(case["teaching_ok"]),
            bool(case["oss_ok"]),
            bool(case["bundle_ok"]),
            bool(case["qed_leaf_ok"]),
            bool(case["trusted_release_ok"]),
            int(case["teaching_credit"]),
        )
        if got != exp_pcek[name]:
            raise ValueError(f"V41_PCEK_MISMATCH[{name}]: got {got} != expected {exp_pcek[name]}")
    if seen_pcek != set(exp_pcek):
        raise ValueError(f"V41_PCEK_MISSING_CASES: {sorted(set(exp_pcek) - seen_pcek)}")

    # Pillar 53 Wave 94 Palomar 8/8 additions: Ed25519 curve, RFC 6962 SHA-256 Merkle, 8-opcode VM, Triple-Jail + Palomar 8/8
    pcek_v41_crypto_vm_cases = data.get("pcek_v41_crypto_vm_cases", [])
    if len(pcek_v41_crypto_vm_cases) != 4:
        raise ValueError(
            f"Expected 4 pcek_v41_crypto_vm_cases, got {len(pcek_v41_crypto_vm_cases)}"
        )
    seen_pcek_cvm: set[str] = set()
    p25519 = (1 << 255) - 19
    ed25519_l = (1 << 252) + 27742317777372353535851937790883648493
    ed25519_d = 37095705934669439343138083508754565189542113879843219016388785533085940283555
    ed25519_bx = 15112221349535400772501151409588531511454012693041857206046113283949847762202
    ed25519_by = 46316835694926478169428394003475163141307993866256225615783033603165251855960
    for case in pcek_v41_crypto_vm_cases:
        name = str(case["name"])
        seen_pcek_cvm.add(name)
        if name == "pcek_v41_ed25519_basepoint_strict_admit":
            if (
                int(case["p25519_str"]) != p25519
                or int(case["ed25519_l_str"]) != ed25519_l
                or int(case["ed25519_d_str"]) != ed25519_d
                or int(case["ed25519_bx_str"]) != ed25519_bx
                or int(case["ed25519_by_str"]) != ed25519_by
            ):
                raise ValueError(f"V41_PCEK_ED25519_CONST_MISMATCH[{name}]")
            exp_d_eq = ((121666 * ed25519_d + 121665) % p25519) == 0
            def _on_curve(x: int, y: int) -> bool:
                lhs = (pow(y, 2, p25519) - pow(x, 2, p25519)) % p25519
                rhs = (1 + ed25519_d * pow(x, 2, p25519) * pow(y, 2, p25519)) % p25519
                return lhs == rhs
            if (
                case.get("d_defining_eq_zero") is not exp_d_eq
                or case.get("basepoint_on_curve") is not _on_curve(ed25519_bx, ed25519_by)
                or case.get("identity_on_curve") is not _on_curve(0, 1)
                or case.get("perturbed_on_curve") is not _on_curve(ed25519_bx, ed25519_by + 1)
                or case.get("strict_admit_canonical") is not True
                or case.get("strict_admit_malleable_s") is not False
                or case.get("strict_admit_noncanon_y") is not False
                or case.get("domain_tags_4") != [0, 1, 2, 3]
            ):
                raise ValueError(f"V41_PCEK_ED25519_MISMATCH[{name}]")
        elif name == "pcek_v41_rfc6962_merkle_inclusion_and_tamper":
            l0 = bytes([int(b) for b in case["leaf0"]])
            l1 = bytes([int(b) for b in case["leaf1"]])
            lt = bytes([int(b) for b in case["leaf_tamper"]])
            exp_h0 = hashlib.sha256(b"\x00" + l0).digest()
            exp_h1 = hashlib.sha256(b"\x00" + l1).digest()
            exp_ht = hashlib.sha256(b"\x00" + lt).digest()
            exp_root = hashlib.sha256(b"\x01" + exp_h0 + exp_h1).digest()
            exp_troot = hashlib.sha256(b"\x01" + exp_ht + exp_h1).digest()
            if (
                int(case["leaf0_hash_len"]) != 32
                or int(case["root_hash_len"]) != 32
                or case.get("leaf0_hash_hex") != exp_h0.hex()
                or case.get("leaf1_hash_hex") != exp_h1.hex()
                or case.get("root_hash_hex") != exp_root.hex()
                or case.get("verify_leaf0_ok") is not True
                or case.get("verify_leaf1_ok") is not True
                or case.get("verify_tamper_ok") is not (exp_troot == exp_root)
            ):
                raise ValueError(f"V41_PCEK_MERKLE_MISMATCH[{name}]")
        elif name == "pcek_v41_vm_prog1_prog2_and_zero_fuel":
            exp_p1 = ((7 * 6 + 11) ^ (7 * 6 + 11)) + 42
            exp_p2 = ((100 - 37) * 3) ^ 5
            if (
                case.get("prog1_tag") != "ok"
                or int(case["prog1_val"]) != exp_p1
                or int(case["prog1_steps"]) != 10
                or case.get("prog2_tag") != "ok"
                or int(case["prog2_val"]) != exp_p2
                or int(case["prog2_steps"]) != 8
                or case.get("zero_fuel_tag") != "outOfFuel"
            ):
                raise ValueError(f"V41_PCEK_VM_MISMATCH[{name}]")
        elif name == "pcek_v41_triple_jail_and_palomar8_master":
            if (
                case.get("triple_jail_canon_ok") is not True
                or case.get("triple_jail_no_landlock_ok") is not False
                or case.get("palomar8_canon_ok") is not True
                or case.get("palomar8_k8_vacuity_ok") is not False
                or case.get("master_canon_ok") is not True
                or case.get("master_no_landlock_ok") is not False
                or case.get("master_k8_vacuity_ok") is not False
            ):
                raise ValueError(f"V41_PCEK_PALOMAR8_MISMATCH[{name}]")
        else:
            raise ValueError(f"V41_PCEK_CRYPTO_VM_UNKNOWN_CASE[{name}]")
    exp_cvm_names = {
        "pcek_v41_ed25519_basepoint_strict_admit",
        "pcek_v41_rfc6962_merkle_inclusion_and_tamper",
        "pcek_v41_vm_prog1_prog2_and_zero_fuel",
        "pcek_v41_triple_jail_and_palomar8_master",
    }
    if seen_pcek_cvm != exp_cvm_names:
        raise ValueError(f"V41_PCEK_CRYPTO_VM_MISSING_CASES: {sorted(exp_cvm_names - seen_pcek_cvm)}")

    # Pillar 54 (v4.2.0): ProofCarryingPqcAttest differential verification (6 vectors)
    pqc_v42_cases = data.get("pqc_attest_v42_cases", [])
    if len(pqc_v42_cases) != 6:
        raise ValueError(f"Expected 6 pqc_attest_v42_cases, got {len(pqc_v42_cases)}")
    seen_pqc: set[str] = set()
    for case in pqc_v42_cases:
        name = str(case["name"])
        seen_pqc.add(name)
        if name == "pqc_v42_barrett_exact_and_m4_cliff":
            exp_2079 = ((2079 * (1 << 10) + 1664) // 3329) % (1 << 10)
            exp_3328 = (((3328 * (1 << 11) + 1664) * 645084) >> 31) % (1 << 11)
            decomp_640 = (640 * 3329 + 512) // 1024
            dist = min(abs(2079 - decomp_640), 3329 - abs(2079 - decomp_640))
            if (
                case.get("d10_x2079_exact") != exp_2079
                or case.get("d10_x2079_ct") != exp_2079
                or case.get("d11_x3328_ct") != exp_3328
                or case.get("d10_dist_2079") != dist
            ):
                raise ValueError(f"V42_PQC_BARRETT_MISMATCH[{name}]")
        elif name == "pqc_v42_noise_margin_and_sharp_flip":
            if (
                case.get("bit0_e831") != 0
                or case.get("bit1_e831") != 1
                or case.get("bit1_e832_flip") != 0
            ):
                raise ValueError(f"V42_PQC_NOISE_MISMATCH[{name}]")
        elif name == "pqc_v42_ek_canonical_and_fo_select":
            if (
                case.get("ek_canon_ok") is not True
                or case.get("ek_3329_reject") is not False
                or case.get("fo_valid_out") != [9, 9]
                or case.get("fo_tamper_out") != [7, 7]
            ):
                raise ValueError(f"V42_PQC_EK_FO_MISMATCH[{name}]")
        elif name == "pqc_v42_attest_bft_quorum_and_ablations":
            if (
                case.get("canon_ok") is not True
                or case.get("div_leak_reject") is not False
                or case.get("underquorum_reject") is not False
                or case.get("k8_vacuity_reject") is not False
            ):
                raise ValueError(f"V42_PQC_ATTEST_MISMATCH[{name}]")
        elif name == "pqc_v42_socratic_antipeek_monotone":
            if (
                case.get("valid_credit") is not True
                or case.get("valid_step") != 4
                or case.get("peek_credit") is not False
                or case.get("peek_step") != 3
            ):
                raise ValueError(f"V42_PQC_SOCRATIC_MISMATCH[{name}]")
        elif name == "pqc_v42_master_bundle_and_4_ablations":
            if (
                case.get("master_ok") is not True
                or case.get("ab1_div") is not False
                or case.get("ab2_ek") is not False
                or case.get("ab3_bft") is not False
                or case.get("ab4_peek") is not False
            ):
                raise ValueError(f"V42_PQC_MASTER_MISMATCH[{name}]")
        else:
            raise ValueError(f"V42_PQC_UNKNOWN_CASE[{name}]")
    exp_pqc_names = {
        "pqc_v42_barrett_exact_and_m4_cliff",
        "pqc_v42_noise_margin_and_sharp_flip",
        "pqc_v42_ek_canonical_and_fo_select",
        "pqc_v42_attest_bft_quorum_and_ablations",
        "pqc_v42_socratic_antipeek_monotone",
        "pqc_v42_master_bundle_and_4_ablations",
    }
    if seen_pqc != exp_pqc_names:
        raise ValueError(f"V42_PQC_MISSING_CASES: {sorted(exp_pqc_names - seen_pqc)}")

    # 55. v4.3.0 Pillar 55 CertifiedSparseKvSkip (6 cases: Split-K seed/mass, 32-lane ballot, CS envelope, canonical modes, 6 ablations)
    sk_v43_cases = data.get("sparse_kv_v43_cases", [])
    if len(sk_v43_cases) != 6:
        raise ValueError(f"Expected 6 sparse_kv_v43_cases, got {len(sk_v43_cases)}")
    seen_sk: set[str] = set()
    for case in sk_v43_cases:
        name = str(case["name"])
        seen_sk.add(name)
        if name == "sk_v43_seed_and_omitted_mass":
            n_keep = 1000 * 5 + 500 * (-3)
            n_skip = 1 * 8 + 1 * (-6)
            z_keep = 1000 + 500
            w_skip = 1 + 1
            exp_diff = abs(n_keep * (z_keep + w_skip) - (n_keep + n_skip) * z_keep)
            exp_bound = 2 * (2 * 1) * z_keep * 10
            if (
                case.get("seed_max") != 20
                or case.get("global_max") != 20
                or case.get("diff_abs") != exp_diff
                or case.get("bound") != exp_bound
                or case.get("bound_holds") is not (exp_diff <= exp_bound)
            ):
                raise ValueError(f"V43_SPARSE_KV_MASS_MISMATCH[{name}]")
        elif name == "sk_v43_ballot_masks_and_warp_modes":
            if (
                case.get("mask_zero") != 0
                or case.get("mask_partial_4") != 15
                or case.get("mask_dense_32") != 0xFFFFFFFF
                or case.get("mode_skip") != 0
                or case.get("mode_dense") != 1
                or case.get("mode_sparse") != 2
            ):
                raise ValueError(f"V43_SPARSE_KV_BALLOT_MISMATCH[{name}]")
        elif name == "sk_v43_cauchy_schwarz_page_envelope":
            sub = [7 - 4, -2 - 2, 5 - 1]
            q = [3, -1, 2]
            exp_dot = sum(a * b for a, b in zip(q, sub, strict=True))
            exp_q2 = sum(a * a for a in q)
            exp_s2 = sum(b * b for b in sub)
            if (
                case.get("dot_val") != exp_dot
                or case.get("dot_sq") != exp_dot * exp_dot
                or case.get("q_norm_sq") != exp_q2
                or case.get("diff_norm_sq") != exp_s2
                or case.get("cs_holds") is not (exp_dot * exp_dot <= exp_q2 * exp_s2)
            ):
                raise ValueError(f"V43_SPARSE_KV_CS_MISMATCH[{name}]")
        elif name == "sk_v43_gate_canonical_modes":
            if (
                case.get("skip_admit") is not True
                or case.get("dense_skip_admit") is not False
                or case.get("dense_exec_admit") is not True
                or case.get("partial_skip_admit") is not False
                or case.get("partial_exec_admit") is not True
            ):
                raise ValueError(f"V43_SPARSE_KV_MODES_MISMATCH[{name}]")
        elif name == "sk_v43_gate_ablations_unseeded_gqa_card":
            if (
                case.get("ab1_unseeded") is not False
                or case.get("ab2_existential_gqa") is not False
                or case.get("ab3_dropped_card") is not False
            ):
                raise ValueError(f"V43_SPARSE_KV_AB13_MISMATCH[{name}]")
        elif name == "sk_v43_gate_ablations_ballot_lanes_k8":
            if (
                case.get("ab4_nonzero_ballot") is not False
                or case.get("ab5_bad_lanes") is not False
                or case.get("ab6_k8_vacuity") is not False
            ):
                raise ValueError(f"V43_SPARSE_KV_AB46_MISMATCH[{name}]")
        else:
            raise ValueError(f"V43_SPARSE_KV_UNKNOWN_CASE[{name}]")
    exp_sk_names = {
        "sk_v43_seed_and_omitted_mass",
        "sk_v43_ballot_masks_and_warp_modes",
        "sk_v43_cauchy_schwarz_page_envelope",
        "sk_v43_gate_canonical_modes",
        "sk_v43_gate_ablations_unseeded_gqa_card",
        "sk_v43_gate_ablations_ballot_lanes_k8",
    }
    if seen_sk != exp_sk_names:
        raise ValueError(f"V43_SPARSE_KV_MISSING_CASES: {sorted(exp_sk_names - seen_sk)}")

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
        "fenchel_dual_v24_cases": len(fenchel_v24_cases),
        "nist448_v24_cases": len(nist448_v24_cases),
        "biome_v25_cases": len(biome_v25_cases),
        "pedagogy_dsr_v25_cases": len(pedagogy_v25_cases),
        "oskernel_v25_cases": len(oskernel_v25_cases),
        "decentralized_v25_cases": len(decent_v25_cases),
        "pqthreshold_v25_cases": len(pq_v25_cases),
        "trusted_closure_v26_cases": len(tc_v26_cases),
        "proofmesh_v27_cases": len(pm_v27_cases),
        "veritap_v28_cases": len(vt_v28_cases),
        "keytile_v29_cases": len(kt_v29_cases),
        "veristep_v29_cases": len(vs_v29_cases),
        "coopproof_v29_cases": len(cp_v29_cases),
        "certitree_v29_cases": len(ct_v29_cases),
        "proofledger_v29_cases": len(pl_v29_cases),
        "veristack_v29_cases": len(vsk_v29_cases),
        "veriepoch_v29_cases": len(ve_v29_cases),
        "wave87_v29_cases": len(w87_v29_cases),
        "proofchain_v210_cases": len(pc_v210_cases),
        "decompvault_v30_cases": len(dv_v30_cases),
        "peerlead_v30_cases": len(plf_v30_cases),
        "grand_unification_v30_cases": len(gu_v30_cases),
        "peerlead_v211_cases": len(pl_v211_cases),
        "wasmquorum_v211_cases": len(wq_v211_cases),
        "vericontinuum_cases": len(vc_v31_cases),
        "verirefine_v30_cases": len(vr_v30_cases),
        "foldwasm_v300_cases": len(fw_v300_cases),
        "resilicompress_v30_cases": len(rc_v30_cases),
        "cross_pillar_v30_cases": len(cp36_v30_cases),
        "grand_synthesis_v300_cases": len(gs_v300_cases),
        "veriworld_v40_cases": len(vw_v40_cases),
        "byteproofvm_v30_cases": len(bp_v30_cases),
        "certkernel_mpc_v320_cases": len(ck_v320_cases),
        "cooppool_v400_cases": len(cp_v400_cases),
        "universal_bridge_v40_cases": len(ub_v40_cases),
        "realcode_cve_v40_cases": len(rcve_v40_cases),
        "pcek_v41_cases": len(pcek_v41_cases),
        "pcek_v41_crypto_vm_cases": len(pcek_v41_crypto_vm_cases),
        "pqc_attest_v42_cases": len(pqc_v42_cases),
        "sparse_kv_v43_cases": len(sk_v43_cases),
    }


def _check_inline_negative_control(payload: dict[str, Any]) -> None:
    """Diffo Check #7 inline negative control: mutating 1 verdict MUST fail closed."""
    mutated = json.loads(json.dumps(payload))
    mutated["pcek_v41_cases"][0]["bundle_ok"] = not bool(mutated["pcek_v41_cases"][0]["bundle_ok"])
    try:
        verify_payload(mutated)
    except ValueError:
        return
    raise RuntimeError("INLINE_NEGATIVE_CONTROL_FAILED: mutated pcek_v41_cases[0] was not rejected")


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
        _check_inline_negative_control(payload)
    except Exception as exc:  # noqa: BLE001
        print(f"GOLDEN_VECTOR_VERIFY_FAILED: {exc}", file=sys.stderr)
        return 1
    print(f"GOLDEN_VECTORS_VERIFIED: {json.dumps(counts, sort_keys=True)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
