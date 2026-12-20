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


def verify_payload(data: dict[str, Any]) -> dict[str, int]:
    """Verify all 5 pillars in golden_vectors.json; raise ValueError on any discrepancy."""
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

    return {
        "ratq_cases": len(ratq_cases),
        "linalg_cases": len(linalg_cases),
        "certcomb_checks": len(expected_cert),
        "protocol_cases": len(protocol_cases),
        "sha256_vectors": len(sha_vectors),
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
