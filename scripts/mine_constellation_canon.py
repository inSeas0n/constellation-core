#!/usr/bin/env python3
"""62+-Repo Allowlisted Binder-Modulo Proof Canon Miner & SQLite Proof Graph (arXiv:2611.29603).

Strictly enforces:
  - W2 / Law C4: admits ONLY `status == "SHIPPED_ZENODO"` from
    `constellation_freeze_ledger.json`, enforces `--min-shipped-repos 62` fail-closed
    (auto-supporting 62 or 63+ shipped repos), derives non-shipped/embargoed repo
    names dynamically from the ledger, rejects any embargoed leak fail-closed,
    and excludes all `FREEZE_IMMUTABLE` repos.
  - W5: `--max-wall-sec`, `--stop-file` (fail-closed exit `rc = 3`),
    deterministic `ledger_lineage_sha256` stamped into JSON + Parquet + SQLite metadata,
    and deterministic out-of-repo `owned_proof_graph.sqlite` (refusing in-repo paths
    unless `--allow-in-repo-tmp` in tests).
  - Law C1: binder-modulo alpha-normalized signature hashing (arXiv:2611.29603)
    merging alpha/binder-equivalent theorems while keeping `<` vs `<=` distinct.
  - Law C6: transitive taint propagation (`Mathlib`/`sorry`/`native_decide`/`axiom`)
    enforcing `clean_taint_leaks == 0` fail-closed (`PROOF_TAINT_LEAK_DETECTED`).
  - W6: 0 machine-local absolute paths, 0 embargo mentions,
    SQLite == PyArrow == DuckDB exact row-count & content-hash parity across all
    4 hypergraph splits, `< 5 ms` median FTS5 query latency, and canonical
    HuggingFace dataset card under `out/hf_staging/constellation-proof-hypergraph/`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import sqlite3
import statistics
import sys
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import duckdb
import pyarrow as pa
import pyarrow.parquet as pq

CONSTELLATION_CORE_VERSION = "2.3.0"
DEFAULT_MIN_SHIPPED_REPOS = 62
FTS5_LATENCY_GATE_MS = 5.0
REPO_ROOT_DIR = Path(__file__).resolve().parent.parent

DEFAULT_REPOS_ROOT = Path(
    os.environ.get("CONSTELLATION_REPOS_ROOT", str(REPO_ROOT_DIR.parent))
)
DEFAULT_LEDGER = Path(
    os.environ.get(
        "CONSTELLATION_FREEZE_LEDGER",
        str(DEFAULT_REPOS_ROOT / "Research" / "decision_workbench" / "constellation_freeze_ledger.json"),
    )
)


def default_sqlite_out() -> Path:
    """Return canonical out-of-repo path for owned_proof_graph.sqlite."""
    local_app = os.environ.get("LOCALAPPDATA")
    if local_app:
        return Path(local_app) / "connectome" / "proof_graph" / "owned_proof_graph.sqlite"
    return Path.home() / ".local" / "share" / "connectome" / "proof_graph" / "owned_proof_graph.sqlite"

SELF_PUBLIC_REPOS: frozenset[str] = frozenset({"constellation-core"})

PUBLIC_OR_INFRA_STATUSES: frozenset[str] = frozenset(
    {
        "SHIPPED_ZENODO",
        "INFRA_OR_WORKSPACE",
    }
)

EXCLUDED_DIR_PARTS: frozenset[str] = frozenset(
    {
        ".lake",
        ".git",
        "neg",
        "Neg",
        "BugInjection",
        "third_party",
        "scratch",
    }
)

EXCLUDED_FILENAMES: frozenset[str] = frozenset(
    {
        "VerifyAxioms.lean",
        "EmitGoldenVectors.lean",
    }
)

BOILERPLATE_NAMES: frozenset[str] = frozenset(
    {
        "main",
        "mk",
        "rec",
        "toString",
        "beq",
        "decEq",
        "sizeOf",
        "repr",
        "hash",
    }
)

CANON_PILLAR_RULES: tuple[tuple[str, tuple[str, ...]], ...] = (
    (
        "ConstellationCore.RatQ",
        (
            "ratq",
            "ofint",
            "eqv_",
            "beqv",
            "le_refl",
            "le_trans",
            "add_le_add",
            "mul_le_mul",
            "mul_nonneg",
            "sq_nonneg",
            "am_gm",
            "zero_le_iff",
            "lt_of_lt_of_le",
            "lt_of_le_of_lt",
            "imul4",
            "int_mul",
            "int_sub_sq",
            "absint",
            "reduce_eqv",
            "half_nonneg",
            "half_add_half",
            "clip_le_hi",
            "le_clip_of_le",
            "clip_eqv",
            "divpos_nonneg",
            "divpos_le",
            "le_divpos",
            "isqrtnat",
            "isqrtaux",
            "isqrtloop",
            "sublineargrowth",
            "hconst_sublinear",
            "hsqrtint",
            "hlog2int",
            "add_zero_eqv",
            "zero_add_eqv",
            "add_assoc_eqv",
            "add_eqv_congr",
            "add_eqv_add",
            "le_congr",
            "mul_one_eqv",
            "one_mul_eqv",
            "mul_assoc_eqv",
            "mul_add_eqv",
            "add_mul_eqv",
            "mul_eqv_congr",
            "mul_eqv_mul",
            "le_of_eqv_left",
            "le_of_eqv_right",
            "mul_pos",
            "mul_zero_eqv",
            "zero_mul_eqv",
            "lt_congr",
            "mul_lt_mul_of_pos_right",
            "mul_lt_mul_of_pos_left",
            "mul_le_mul_of_pos_right",
            "mul_le_mul_of_pos_left",
            "mul_lt_mul_of_pos",
            "le_of_mul_le_mul_of_pos_right",
            "le_of_mul_le_mul_of_pos_left",
            "lt_of_mul_lt_mul_of_pos_right",
            "lt_of_mul_lt_mul_of_pos_left",
            "half_le_half",
            "half_add_self_eqv",
            "evalue_convex_avg",
            "cbf_discrete_margin",
            "reducerat",
            "equiv_trans",
            "ratq_le_of_eqv_right",
            "not_le_of_lt",
            "lt_of_not_le",
        ),
    ),
    (
        "ConstellationCore.FinSum",
        (
            "finsum",
            "sumrange",
            "listsum",
            "listle",
            "finsum_congr",
            "finsum_add",
            "finsum_sub",
            "finsum_scale",
            "finsum_nonneg",
            "finsum_le_of_pointwise",
            "finsum_le_mul_card",
            "sumrange_succ",
            "sumrange_congr",
            "sumrange_add",
            "sumrange_scale",
            "sumrange_nonneg",
            "sumrange_le_of_pointwise",
            "listsum_append",
            "listsum_scale",
            "listsum_nonneg",
            "listsum_le_of_listle",
            "listsum_le_mul_len",
        ),
    ),
    (
        "ConstellationCore.LinAlg",
        (
            "sumfin",
            "sumfinratq",
            "sumint",
            "vecadd",
            "vecscale",
            "dotint",
            "normsq",
            "matmul",
            "cauchy_schwarz",
            "lagrange",
            "gram",
            "det3",
            "polyscale",
            "crossenergy",
        ),
    ),
    (
        "ConstellationCore.PairwiseWitness",
        (
            "checknatpairrow",
            "checkonenatpair",
            "checkallnatpairs",
            "checkwitnesscert",
            "witness_pairs_nat_ok",
            "witness_valid_and_pairs",
            "witness_pairwise_lift",
            "witness_chordal_bound",
            "witness_pairwise_dot_bound",
            "dotshiftedint",
            "dotoffint_shift",
            "dotlistint_shift",
            "checkshiftedlinearlt",
            "checkshiftedsqlt",
            "natpairbound",
            "shifteddot",
            "natshift_add",
            "natsq_le_of_le",
            "natsq_lt_of_lt",
            "checkpairnat",
            "nat_pair_sound",
            "nat_shift_proj_sound",
            "witness_all_nonzero",
            "checkallpositivenorm",
            "witnesscountok",
            "witness_count",
            "checkallvalid",
            "checkallvalid_mono",
            "witness_valid_all",
            "witness_cert_valid_and_pairs",
            "shiftedproj",
            "checkshiftedprojbound",
            "checkallshiftedprojpairs",
            "mkvec",
            "normsq_nil",
            "normsq_cons",
            "normsq_append",
            "normsq_nonneg",
            "normsq_eq_zero_iff",
            "normsq_pos_of_nonzero_mem",
            "shiftedprojnormsq",
        ),
    ),
    (
        "ConstellationCore.BugCert",
        (
            "buggy_not_safe",
            "disproof",
            "nonvacuous",
            "not_forall_of_counterexample",
            "clean_ne_buggy",
            "clauseresult",
            "clausepassed",
            "allclausespass",
            "firstfailcode",
            "slotsummary",
            "allslotspass",
            "obsstate",
            "obsinit",
            "obsstep",
            "obsreachable",
            "obssys",
            "noviolation",
            "parityrow",
            "allparitymatch",
            "countparitymatches",
            "parity_witness_refutes",
            "antigoodhartdualtcb",
            "goldenvectors",
            "canonicalgoldencases",
            "golden_vector",
            "_fails_",
        ),
    ),
    (
        "ConstellationCore.RatInterval",
        (
            "qinterval",
            "ratinterval",
            "outwardinterval",
            "intervalenclosure",
            "widenpad",
            "widen_contains",
            "checkcontains",
            "checksubset",
            "hull_contains",
            "hull_subset",
            "contains_of_subset",
            "singleton_contains",
            "add_contains",
            "sub_contains",
            "neg_contains",
            "width_nonneg",
            "ivneg",
            "ivadd",
            "ivsub",
            "ivmul",
            "ivcontains",
        ),
    ),
    (
        "ConstellationCore.CertComb",
        (
            "checkall",
            "checkallzip",
            "checkcoset",
            "checkcut",
            "checkexploration",
            "containsnat",
            "witnessall",
            "witness_all",
            "checkmargin",
            "check_margin",
            "valid_sound",
            "bool_and_",
            "bool_or_cases",
            "bool_eq_false_of_not_true",
        ),
    ),
    (
        "ConstellationCore.Protocol",
        (
            "reachable",
            "invpreserved",
            "epoch",
            "quorum",
            "countfin",
            "exists_of_countfin",
            "nonce",
            "gibbs",
            "chisq",
            "padelog",
            "loglower",
            "kl_",
            "witnesssched",
            "async",
            "transition",
            "rollback",
            "invariant",
        ),
    ),
    (
        "ConstellationCore.CryptoPrim",
        (
            "sha256",
            "padsha256",
            "rotr32",
            "compressblock",
            "limbval",
            "limbadd",
            "nooverflow",
            "addnooverflow",
            "digest256",
            "digesteq",
            "takewords",
            "foldrounds",
            "expandloop",
            "checkround",
            "gf2p8",
        ),
    ),
    (
        "ConstellationCore.WireJson",
        (
            "writebe16",
            "readbe16",
            "writebe32",
            "readbe32",
            "writebe64",
            "readbe64",
            "wireslicebe32",
            "hexdigit",
            "islowerhex",
            "alllowerhex",
            "bytetohex",
            "u32tohex",
            "word32tohex",
            "hexnibble",
            "digesttohex",
            "bytestohex",
            "digest256tohex",
            "sha256hex",
            "rendergoldenvectorsjson",
            "jbool",
            "booljson",
            "jstr",
            "jsonstr",
            "jsonstrchars",
            "unescapejson",
            "stripouterquotes",
            "decodejsonstr",
            "jnatlist",
            "natlistjson",
            "escapejson",
            "norawcrlf",
            "buildgoldenjson",
            "buildjson",
            "jrow",
            "renderjsonarray",
            "rendergoldenjson",
            "rendergoldenarray",
            "rendergoldenarraychars",
            "rendergoldenjsonchars",
            "allgoldenvectorscount",
            "goldenvectorsnonempty",
            "goldenvector",
            "mkrow",
            "jsonintlist",
            "renderjson",
            "renderrowchars",
            "checkjsonsafebytes",
            "jsonescape",
            "jsonescapechars",
            "buildgoldenrowschars",
            "jrat",
            "jratchars",
            "jratlist",
            "jratlistchars",
            "jratlistinnerchars",
            "jratnorm",
            "jratpair",
            "jratpairchars",
            "decdigit",
            "isdecdigitchar",
            "alldecdigits",
            "nattodecchars",
            "inttodecchars",
            "evaldecchars",
            "evalintchars",
        ),
    ),
    (
        "ConstellationCore.ByteSec",
        (
            "sliceinbounds",
            "nocrfl",
            "nocrlf",
            "noctl",
            "dotdot",
            "traversal",
            "pathnorm",
            "confined",
            "clte",
            "framebound",
            "header",
            "smuggl",
            "crlf",
            "nullbyte",
            "authority",
            "redirect",
            "asciilower",
            "isasciiupper",
            "asciibyteeq",
            "asciibyteseq",
        ),
    ),
    (
        "ConstellationCore.AbstractEqSat",
        (
            "evalsign",
            "evalterm",
            "sign_join",
            "sign_add",
            "sign_mul",
            "sign_sq",
            "sign_abs",
            "sign_ofint",
            "sign_isnonneg",
            "checklestep",
            "checklechain",
            "weighted_young",
            "schur_2x2",
            "intabs_triangle",
            "ctxsound",
        ),
    ),
    (
        "ConstellationCore.MemLayout",
        (
            "ispow2",
            "alignpad",
            "ggmlpad",
            "mulfits",
            "shape4d",
            "blockdivisible",
            "blockrowbytes",
            "spansdisjoint",
            "adjacent_aligned_spans",
            "mmapsubrange",
            "nat_mul_le_of_le_div",
            "nat_mul_le_self_of_pos_factor",
        ),
    ),
    (
        "ConstellationCore.Consensus",
        (
            "election_safety",
            "voterecord",
            "votesfor",
            "log_matching",
            "logvalid",
            "loguptodate",
            "logentryat",
            "revle",
            "revlt",
            "compaction",
            "leaseactive",
            "lease_expired",
            "lease_revoked",
            "keyinrange",
            "rangesubsumes",
            "range_empty",
        ),
    ),
    (
        "ConstellationCore.CapFlow",
        (
            "taintjoin",
            "taintle",
            "readerinter",
            "readersubset",
            "capjoin",
            "caple",
            "modecap",
            "branchpc",
            "catchpc",
            "policyallows",
            "filtertrustedevents",
            "strictpctraceinv",
            "maskofnat",
        ),
    ),
    (
        "ConstellationCore.PinnedRegistry",
        (
            "entryhygieneok",
            "checkentrypin",
            "entriesdisjointkey",
            "registrynoshadowing",
            "registryallpinned",
            "registryvalid",
            "lookupscoped",
            "dispatchpinned",
            "digesteq_iff",
        ),
    ),
    (
        "ConstellationCore.GaloisControl",
        (
            "galoisalpha",
            "galoisgamma",
            "galoisclosure",
            "galois_adjunction",
            "coveredsurface",
            "residualsurface",
            "surface_partition",
            "ratlistprod",
            "eprocessvalue",
            "checkvillethreshold",
            "ville_threshold",
            "ppvden",
            "ppvnum",
            "masklebool",
        ),
    ),
)

_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)"
)
_IMPORT_MATHLIB_RE = re.compile(r"^\s*import\s+Mathlib\b", re.MULTILINE)
_TAINT_BODY_RE = re.compile(r"\b(?:sorry|sorryAx|native_decide|Lean\.ofReduceBool)\b")
_IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")
_MACHINE_PATH_RE = re.compile(r"(?:c:[/\\]{1,2}(?:antigravity|users)|/home/|/users/)", re.IGNORECASE)


def build_forbidden_mention_re(forbidden_names: frozenset[str]) -> re.Pattern[str] | None:
    """Compile a case-insensitive word-boundary regex for dynamically derived forbidden names."""
    cleaned = sorted({n.strip() for n in forbidden_names if n and n.strip()})
    if not cleaned:
        return None
    pattern = r"\b(?:" + "|".join(re.escape(name) for name in cleaned) + r")\b"
    return re.compile(pattern, re.IGNORECASE)


def derive_forbidden_mention_names(
    ledger_path: Path,
    extra_forbidden: frozenset[str] | None = None,
) -> frozenset[str]:
    """Derive forbidden non-public repo names dynamically from ledger statuses != SHIPPED_ZENODO."""
    names: set[str] = {n.strip().lower() for n in (extra_forbidden or ()) if n and n.strip()}
    if ledger_path.is_file():
        raw = json.loads(ledger_path.read_text(encoding="utf-8"))
        for explicit in raw.get("forbidden_embargo_repos", ()):
            if str(explicit).strip():
                names.add(str(explicit).strip().lower())
        for entry in raw.get("repos", ()):
            name = str(entry.get("name", "")).strip().lower()
            status = str(entry.get("status", "")).strip()
            if not name or name in SELF_PUBLIC_REPOS:
                continue
            if (
                status not in PUBLIC_OR_INFRA_STATUSES
                or "EMBARGO" in status.upper()
                or bool(entry.get("embargoed"))
                or bool(entry.get("coordinated_disclosure"))
            ):
                names.add(name)
    return frozenset(names)

_LEAN_KEYWORDS: frozenset[str] = frozenset(
    {
        "Nat",
        "Int",
        "Bool",
        "Prop",
        "Type",
        "Sort",
        "List",
        "Array",
        "Option",
        "Fin",
        "UInt8",
        "UInt32",
        "UInt64",
        "BitVec",
        "String",
        "Char",
        "True",
        "False",
        "true",
        "false",
        "fun",
        "let",
        "in",
        "if",
        "then",
        "else",
        "match",
        "with",
        "forall",
        "exists",
        "by",
        "where",
        "and",
        "or",
        "not",
        "RatQ",
        "Digest256",
        "Word32",
    }
)


class EmbargoLeakError(RuntimeError):
    """Raised fail-closed when an embargoed repository enters the allowlist."""


class ProofTaintLeakError(RuntimeError):
    """Raised fail-closed when a tainted declaration leaks into canon mappings."""


class LawC4GateError(RuntimeError):
    """Raised fail-closed when SHIPPED_ZENODO count falls below the Law C4 floor."""


class InRepoSqlitePathError(RuntimeError):
    """Raised fail-closed when --sqlite-out points inside the git repository."""


def validate_sqlite_out_path(
    sqlite_out: Path,
    repo_root: Path = REPO_ROOT_DIR,
    allow_in_repo_tmp: bool = False,
) -> Path:
    """Enforce strictly out-of-repo SQLite emission unless --allow-in-repo-tmp is set."""
    resolved_out = sqlite_out.resolve()
    resolved_root = repo_root.resolve()
    if (resolved_out == resolved_root or resolved_out.is_relative_to(resolved_root)) and not allow_in_repo_tmp:
        raise InRepoSqlitePathError(
            f"IN_REPO_SQLITE_REJECTED: refusing to emit SQLite binary inside {resolved_root.name}; "
            "use an out-of-repo path (e.g. %LOCALAPPDATA%\\connectome\\proof_graph\\owned_proof_graph.sqlite) "
            "or pass --allow-in-repo-tmp in unit tests."
        )
    return resolved_out


@dataclass(frozen=True)
class DeclRecord:
    decl_id: str
    repo: str
    rel_path: str
    kind: str
    name: str
    short_name: str
    char_len: int
    raw_sig: str
    canon_sig: str
    canon_sig_hash: str
    imports_mathlib: bool
    direct_taint: bool
    taint_reason: str
    body_text: str


def strip_lean_comments(text: str) -> str:
    """Strip nested Lean block comments `/- ... -/` and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
                continue
            out.append(ch)
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth == 0 and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if (
            depth == 0
            and ch == "'"
            and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'"))
        ):
            if i + 3 < n and text[i + 1] == "\\" and text[i + 3] == "'":
                out.append(text[i : i + 4])
                i += 4
                continue
            if i + 2 < n and text[i + 1] not in ("'", "\n", "\\") and text[i + 2] == "'":
                out.append(text[i : i + 3])
                i += 3
                continue
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(ch)
        elif ch == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def _split_top_level(expr: str, op: str) -> tuple[str, str] | None:
    """Split `expr` on the first top-level occurrence of `op` outside brackets."""
    depth = 0
    oplen = len(op)
    i = 0
    n = len(expr)
    while i <= n - oplen:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and expr[i : i + oplen] == op:
            # Avoid matching `<=` or `>=` or `!=` or `:=` when op is `=`, `<`, `>`.
            prev_ch = expr[i - 1] if i > 0 else " "
            next_ch = expr[i + oplen] if i + oplen < n else " "
            if op == "=" and (prev_ch in "<>:!≠≤≥" or next_ch in "=>"):
                i += 1
                continue
            if op in ("<", ">") and (next_ch in "=<>" or prev_ch in "-<>"):
                i += 1
                continue
            lhs = expr[:i].strip()
            rhs = expr[i + oplen :].strip()
            if lhs and rhs:
                return lhs, rhs
        i += 1
    return None


def _normalize_operators(s: str) -> str:
    s = re.sub(r"\s+", " ", s).strip()
    replacements = (
        ("<->", " ↔ "),
        ("->", " → "),
        ("<=", " ≤ "),
        (">=", " ≥ "),
        ("!=", " ≠ "),
        ("/\\", " ∧ "),
        ("\\/", " ∨ "),
    )
    for old, new in replacements:
        s = s.replace(old, new)
    s = re.sub(r"\bforall\b", "∀", s)
    s = re.sub(r"\bexists\b", "∃", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def _canonicalize_expr(expr: str) -> str:
    """Canonicalize directional & commutative heads without conflating `<` vs `≤`."""
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        # Verify outer parens actually match each other
        depth = 0
        matched = True
        for idx, ch in enumerate(expr):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(expr) - 1:
                    matched = False
                    break
        if matched:
            expr = expr[1:-1].strip()
        else:
            break

    # Directional normalization: `a ≥ b` -> `b ≤ a`, `a > b` -> `b < a`
    for op, flipped in ((" ≥ ", " ≤ "), (" > ", " < ")):
        split = _split_top_level(expr, op)
        if split is not None:
            lhs, rhs = split
            return f"{_canonicalize_expr(rhs)}{flipped}{_canonicalize_expr(lhs)}"

    # Keep `≤` and `<` strictly distinct (HN4 non-collision!)
    for op in (" ≤ ", " < "):
        split = _split_top_level(expr, op)
        if split is not None:
            lhs, rhs = split
            return f"{_canonicalize_expr(lhs)}{op}{_canonicalize_expr(rhs)}"

    # Commutative / symmetric heads: `↔`, `=`, `+`, `*`
    for op in (" ↔ ", " = ", " + ", " * "):
        split = _split_top_level(expr, op)
        if split is not None:
            lhs_c = _canonicalize_expr(split[0])
            rhs_c = _canonicalize_expr(split[1])
            a, b = sorted((lhs_c, rhs_c))
            return f"{a}{op}{b}"

    return expr


def _parse_binders_and_ret(sig_text: str) -> tuple[list[tuple[str, list[str], str]], str]:
    """Parse leading `(x y : T)`, `{a : T}`, `[inst : C]` binders and return type."""
    s = sig_text.strip()
    binders: list[tuple[str, list[str], str]] = []
    i = 0
    n = len(s)
    pairs = {"(": ")", "{": "}", "[": "]"}

    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if i >= n:
            break
        ch = s[i]
        if ch in pairs:
            close = pairs[ch]
            depth = 0
            start = i
            while i < n:
                if s[i] == ch:
                    depth += 1
                elif s[i] == close:
                    depth -= 1
                    if depth == 0:
                        i += 1
                        break
                i += 1
            inner = s[start + 1 : i - 1].strip()
            colon_split = _split_top_level(inner, ":")
            if colon_split is not None:
                names_part, type_part = colon_split
                names = [tok for tok in names_part.split() if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok)]
                binders.append((ch, names, _normalize_operators(type_part)))
            else:
                binders.append((ch, [], _normalize_operators(inner)))
            continue
        if ch == ":":
            ret = s[i + 1 :].strip()
            return binders, _normalize_operators(ret)
        break
    return binders, _normalize_operators(s[i:])


def canonicalize_signature(sig_text: str) -> tuple[str, str]:
    """Compute binder-modulo alpha-normalized signature & SHA-256 hash (arXiv:2611.29603)."""
    cleaned = _normalize_operators(sig_text)
    binders, ret_type = _parse_binders_and_ret(cleaned)

    # Collect bound variables in binder order and determine first-occurrence order in ret_type.
    bound_vars: list[tuple[str, str, str]] = []  # (bracket, var_name, raw_type)
    bound_set: set[str] = set()
    for brk, names, ty in binders:
        if not names:
            bound_vars.append((brk, "_", ty))
        else:
            for nm in names:
                bound_vars.append((brk, nm, ty))
                if nm != "_":
                    bound_set.add(nm)

    # First occurrence ordering of bound variables inside ret_type
    occurrence_order: list[str] = []
    seen_occ: set[str] = set()
    for m in _IDENT_RE.finditer(ret_type):
        tok = m.group(0)
        if tok in bound_set and tok not in seen_occ:
            seen_occ.add(tok)
            occurrence_order.append(tok)
    for _, nm, _ in bound_vars:
        if nm != "_" and nm not in seen_occ:
            seen_occ.add(nm)
            occurrence_order.append(nm)

    # Assign de Bruijn-style canonical names v0, v1, ...
    var_map: dict[str, str] = {nm: f"v{idx}" for idx, nm in enumerate(occurrence_order)}

    def _subst(text: str) -> str:
        return _IDENT_RE.sub(lambda m: var_map.get(m.group(0), m.group(0)), text)

    norm_ret = _canonicalize_expr(_subst(ret_type))

    # Separate independent non-dependent binders (whose type mentions no vK) and sort them
    # lexicographically by canonicalized type; keep dependent binders in occurrence order.
    close_map = {"(": ")", "{": "}", "[": "]"}
    indep_types: list[str] = []
    dep_binders: list[str] = []
    for brk, nm, ty in bound_vars:
        norm_ty = _canonicalize_expr(_subst(ty))
        cname = var_map.get(nm, "_")
        close = close_map.get(brk, ")")
        if nm != "_" and not re.search(r"\bv\d+\b", norm_ty):
            indep_types.append(f"{brk}{norm_ty}{close}")
        else:
            dep_binders.append(f"{brk}{cname}:{norm_ty}{close}")

    indep_types.sort()
    canon_sig = " ".join(indep_types + dep_binders) + " : " + norm_ret
    canon_sig = re.sub(r"\s+", " ", canon_sig).strip()
    digest = hashlib.sha256(canon_sig.encode("utf-8")).hexdigest()
    return canon_sig, digest


def load_allowlisted_repos(
    ledger_path: Path,
    forbidden_repos: frozenset[str] | None = None,
    min_shipped_repos: int = 0,
) -> tuple[list[dict[str, Any]], str, dict[str, int]]:
    """Read freeze ledger, enforce strict SHIPPED_ZENODO allowlist, Law C4 floor & embargo wall."""
    raw = json.loads(ledger_path.read_text(encoding="utf-8"))
    repos = raw.get("repos", [])
    admitted: list[dict[str, Any]] = []
    status_counts: dict[str, int] = defaultdict(int)

    explicit_forbidden: set[str] = {
        n.strip().lower() for n in (forbidden_repos or ()) if n and n.strip()
    }
    for explicit in raw.get("forbidden_embargo_repos", ()):
        if str(explicit).strip():
            explicit_forbidden.add(str(explicit).strip().lower())

    non_shipped_names: set[str] = set()
    for entry in repos:
        name = str(entry.get("name", "")).strip()
        status = str(entry.get("status", "")).strip()
        if status != "SHIPPED_ZENODO" and name:
            non_shipped_names.add(name.lower())

    for entry in repos:
        name = str(entry.get("name", "")).strip()
        status = str(entry.get("status", "")).strip()
        status_counts[status] += 1
        if status == "SHIPPED_ZENODO":
            low = name.lower()
            is_flagged = bool(entry.get("embargoed")) or bool(entry.get("coordinated_disclosure"))
            if is_flagged or low in explicit_forbidden or low in non_shipped_names:
                raise EmbargoLeakError(
                    f"EMBARGO_LEAK_REJECTED: forbidden repo {name!r} appeared with status=SHIPPED_ZENODO"
                )
            admitted.append(entry)

    if len(admitted) < min_shipped_repos:
        raise LawC4GateError(
            f"LAW_C4_PREFLIGHT_ABORT: SHIPPED_ZENODO={len(admitted)} < required min_shipped_repos={min_shipped_repos}"
        )

    admitted.sort(key=lambda r: str(r["name"]).lower())
    lineage_payload = json.dumps(
        [[str(r["name"]), str(r.get("head_sha") or "")] for r in admitted],
        separators=(",", ":"),
    ).encode("utf-8")
    lineage_sha = hashlib.sha256(lineage_payload).hexdigest()
    return admitted, lineage_sha, dict(status_counts)


def _should_skip_path(rel_parts: tuple[str, ...], filename: str) -> bool:
    if filename in EXCLUDED_FILENAMES:
        return True
    return any(part in EXCLUDED_DIR_PARTS for part in rel_parts[:-1])


def _extract_decl_header_and_body(lines: list[str], start_idx: int, end_idx: int) -> tuple[str, str]:
    block = "\n".join(lines[start_idx:end_idx])
    # Find top-level `:=` or `where` splitting signature from proof/definition body.
    depth = 0
    split_pos: int | None = None
    i = 0
    n = len(block)
    while i < n:
        ch = block[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if block[i : i + 2] == ":=":
                split_pos = i
                break
            if block[i : i + 5] == "where" and (i == 0 or not block[i - 1].isalnum()) and (
                i + 5 == n or not block[i + 5].isalnum()
            ):
                split_pos = i
                break
        i += 1
    if split_pos is None:
        header = block
        body = ""
    else:
        header = block[:split_pos]
        body = block[split_pos:]
    # Strip leading attributes / modifiers / kind / declaration name from header
    m = _DECL_START_RE.match(header.lstrip())
    sig_only = header.lstrip()[m.end() :].strip() if m else header.strip()
    return sig_only, body


def scan_repo_lean_files(
    repo_name: str, repo_dir: Path
) -> tuple[list[DeclRecord], list[tuple[str, str, str]], int]:
    """Extract declarations and intra-repo dependency edges from clean .lean files."""
    if not repo_dir.is_dir():
        return [], [], 0

    decls: list[DeclRecord] = []
    file_count = 0
    lean_files: list[Path] = []
    for root_str, dirnames, filenames in os.walk(repo_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in EXCLUDED_DIR_PARTS)
        for fname in sorted(filenames):
            if not fname.endswith(".lean"):
                continue
            fpath = Path(root_str) / fname
            rel = fpath.relative_to(repo_dir)
            if _should_skip_path(rel.parts, fname):
                continue
            lean_files.append(fpath)

    for fpath in lean_files:
        file_count += 1
        rel_posix = f"{repo_name}/{fpath.relative_to(repo_dir).as_posix()}"
        try:
            raw_text = fpath.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        cleaned = strip_lean_comments(raw_text)
        imports_mathlib = bool(_IMPORT_MATHLIB_RE.search(cleaned))
        lines = cleaned.splitlines()
        decl_starts: list[tuple[int, str, str]] = []
        for idx, line in enumerate(lines):
            # Track top-level or lightly indented declarations (<= 2 spaces inside namespace)
            if len(line) - len(line.lstrip(" ")) > 2:
                continue
            m = _DECL_START_RE.match(line.lstrip())
            if m:
                kind, name = m.group(1), m.group(2)
                short_name = name.rsplit(".", 1)[-1]
                if short_name in BOILERPLATE_NAMES:
                    continue
                decl_starts.append((idx, kind, name))

        for pos, (start_idx, kind, name) in enumerate(decl_starts):
            end_idx = decl_starts[pos + 1][0] if pos + 1 < len(decl_starts) else len(lines)
            sig_only, body = _extract_decl_header_and_body(lines, start_idx, end_idx)
            block_text = "\n".join(lines[start_idx:end_idx]).strip()
            canon_sig, canon_hash = canonicalize_signature(sig_only)
            reasons: list[str] = []
            if imports_mathlib:
                reasons.append("imports_mathlib")
            if kind == "axiom":
                reasons.append("custom_axiom")
            if _TAINT_BODY_RE.search(body) or _TAINT_BODY_RE.search(sig_only):
                reasons.append("taint_token")
            direct_taint = bool(reasons)
            decl_id = f"{repo_name}::{rel_posix}::{name}@{start_idx + 1}"
            decls.append(
                DeclRecord(
                    decl_id=decl_id,
                    repo=repo_name,
                    rel_path=rel_posix,
                    kind=kind,
                    name=name,
                    short_name=name.rsplit(".", 1)[-1],
                    char_len=len(block_text),
                    raw_sig=sig_only[:512],
                    canon_sig=canon_sig[:512],
                    canon_sig_hash=canon_hash,
                    imports_mathlib=imports_mathlib,
                    direct_taint=direct_taint,
                    taint_reason=",".join(reasons),
                    body_text=body,
                )
            )

    # Build lightweight intra-repo symbol dependency edges (bounded to declared repo symbols)
    by_short: dict[str, list[str]] = defaultdict(list)
    for d in decls:
        if len(d.short_name) >= 4 and d.short_name not in _LEAN_KEYWORDS:
            by_short[d.short_name].append(d.decl_id)

    edges: list[tuple[str, str, str]] = []
    for d in decls:
        if not d.body_text:
            continue
        refs = set(_IDENT_RE.findall(d.body_text))
        refs.discard(d.short_name)
        for tok in sorted(refs):
            targets = by_short.get(tok)
            if not targets or len(targets) > 4:
                continue
            for tgt in targets:
                if tgt != d.decl_id:
                    edges.append((d.decl_id, tgt, "body_ref"))
    return decls, edges, file_count


def propagate_taint(
    direct_taint_ids: set[str], edges: list[tuple[str, str, str]]
) -> set[str]:
    """Transitive fixed-point taint propagation along dependency edges (src uses dst)."""
    # If `src` depends on tainted `dst`, then `src` becomes tainted!
    reverse_adj: dict[str, list[str]] = defaultdict(list)
    for src, dst, _ in edges:
        reverse_adj[dst].append(src)

    tainted: set[str] = set(direct_taint_ids)
    queue: list[str] = list(direct_taint_ids)
    while queue:
        curr = queue.pop()
        for dependent in reverse_adj.get(curr, ()):
            if dependent not in tainted:
                tainted.add(dependent)
                queue.append(dependent)
    return tainted


def classify_canon_pillar(short_name: str, canon_sig: str) -> str | None:
    """Assign a clean cross-repo declaration class to one of the 17 ConstellationCore pillars.

    Uses longest-matching-needle resolution (breaking ties by CANON_PILLAR_RULES order)
    so specific needles (e.g., `sha256hex`, `digest256tohex`, `rendergoldenvectorsjson`,
    `obsreachable`, `sign_ofint`) are never shadowed by shorter prefixes in earlier pillars.
    """
    low_name = short_name.lower()
    low_sig = canon_sig.lower()
    best_pillar: str | None = None
    best_len = 0
    for pillar, needles in CANON_PILLAR_RULES:
        for needle in needles:
            if needle in low_name and len(needle) > best_len:
                best_len = len(needle)
                best_pillar = pillar
    if best_pillar is not None:
        return best_pillar
    if "qinterval" in low_sig or "ratinterval" in low_sig:
        return "ConstellationCore.RatInterval"
    if "ratq" in low_sig:
        return "ConstellationCore.RatQ"
    if "fin " in low_sig and ("sumfin" in low_sig or "dotint" in low_sig):
        return "ConstellationCore.LinAlg"
    if "dotstate" in low_sig or "sliceinbounds" in low_sig or "pathnormalizedsafe" in low_sig:
        return "ConstellationCore.ByteSec"
    return None


def verify_canon_taint_free(
    canon_mappings: list[dict[str, Any]],
    tainted_ids: set[str],
    class_members: dict[str, list[str]],
) -> int:
    """Fail closed with PROOF_TAINT_LEAK_DETECTED if any canon mapping touches a tainted decl."""
    leaks = 0
    for mapping in canon_mappings:
        cls_hash = str(mapping["canon_sig_hash"])
        member_ids = class_members.get(cls_hash, [])
        tainted_members = [mid for mid in member_ids if mid in tainted_ids]
        if tainted_members and bool(mapping.get("exported_to_canon", True)):
            leaks += len(tainted_members)
    if leaks > 0:
        raise ProofTaintLeakError(
            f"PROOF_TAINT_LEAK_DETECTED: {leaks} tainted declaration(s) reached canon export"
        )
    return leaks


def _assert_clean_text(
    text: str,
    label: str,
    forbidden_names: frozenset[str] | None = None,
) -> None:
    if _MACHINE_PATH_RE.search(text):
        raise ValueError(f"HYGIENE_LEAK[{label}]: machine-local path detected")
    mention_re = build_forbidden_mention_re(forbidden_names or frozenset())
    if mention_re is not None and mention_re.search(text):
        raise ValueError(f"EMBARGO_TEXT_LEAK[{label}]: non-shipped repo mention detected")


def _write_parquet_with_meta(
    table: pa.Table, out_path: Path, lineage_sha: str
) -> None:
    meta = dict(table.schema.metadata or {})
    meta[b"ledger_lineage_sha256"] = lineage_sha.encode("utf-8")
    meta[b"constellation_core_version"] = CONSTELLATION_CORE_VERSION.encode("utf-8")
    table = table.replace_schema_metadata(meta)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    pq.write_table(table, out_path, compression="snappy")


def _canon_cell(val: Any) -> str:
    """Serialize any bool/int/float/str value identically across PyArrow, DuckDB, and SQLite."""
    if isinstance(val, bool):
        return "1" if val else "0"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, float):
        v = 0.0 if val == 0.0 else val
        return f"{v:.6f}"
    if val is None:
        return ""
    return str(val)


def _hash_canonical_rows(rows: list[tuple[Any, ...]]) -> str:
    """Compute order-independent deterministic SHA-256 across canonicalized row tuples."""
    encoded_rows = sorted("\x1f".join(_canon_cell(c) for c in row) for row in rows)
    h = hashlib.sha256()
    h.update(f"constellation-split-rows-v1:{len(encoded_rows)}\x00".encode())
    for line in encoded_rows:
        h.update(line.encode("utf-8"))
        h.update(b"\x1e")
    return h.hexdigest()


def verify_pyarrow_duckdb_parity(parquet_paths: dict[str, Path]) -> dict[str, int]:
    """Assert PyArrow == DuckDB row count and column schema parity on all 4 splits."""
    counts: dict[str, int] = {}
    con = duckdb.connect(":memory:")
    try:
        for split_name, path in parquet_paths.items():
            pa_tbl = pq.read_table(path)
            pa_rows = pa_tbl.num_rows
            pa_cols = list(pa_tbl.column_names)
            posix_str = path.as_posix().replace("'", "''")
            row_fetch = con.execute(f"SELECT COUNT(*) FROM read_parquet('{posix_str}')").fetchone()
            duck_rows = int(row_fetch[0]) if row_fetch is not None else -1
            duck_cols = [
                row[0]
                for row in con.execute(
                    f"DESCRIBE SELECT * FROM read_parquet('{posix_str}')"
                ).fetchall()
            ]
            if pa_rows != duck_rows or pa_cols != duck_cols:
                raise ValueError(
                    f"PARQUET_PARITY_MISMATCH[{split_name}]: "
                    f"pyarrow=({pa_rows}, {pa_cols}) != duckdb=({duck_rows}, {duck_cols})"
                )
            counts[split_name] = pa_rows
    finally:
        con.close()
    return counts


FTS5_BENCHMARK_QUERIES: tuple[str, ...] = (
    "ByteSec",
    "sliceInBounds",
    "noCrLfInject",
    "pathNormalizedSafe",
    "clTeExclusive",
    "frameBoundOk",
    "confinedUnderRoot",
    "RatQ",
    "le_trans",
    "am_gm",
    "LinAlg",
    "cauchy_schwarz",
    "CertComb",
    "checkAll",
    "Protocol",
    "quorum",
    "CryptoPrim",
    "sha256",
    "limbVal2",
    "header",
)


def build_owned_proof_graph_sqlite(
    sqlite_out: Path,
    *,
    all_decls: list[DeclRecord],
    tainted_ids: set[str],
    all_edges: list[tuple[str, str, str]],
    equiv_rows: list[dict[str, Any]],
    canon_mapping_rows: list[dict[str, Any]],
    meta_kv: dict[str, str],
) -> None:
    """Atomically write deterministic journal_mode=DELETE owned_proof_graph.sqlite + FTS5."""
    sqlite_out.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = sqlite_out.with_name(f"{sqlite_out.name}.tmp.{os.getpid()}")
    if tmp_path.exists():
        tmp_path.unlink()

    con = sqlite3.connect(str(tmp_path))
    try:
        con.execute("PRAGMA journal_mode = DELETE")
        con.execute("PRAGMA synchronous = NORMAL")
        con.execute("PRAGMA mmap_size = 0")
        con.execute("PRAGMA temp_store = MEMORY")
        con.executescript(
            """
            CREATE TABLE meta (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );
            CREATE TABLE nodes (
                decl_id TEXT PRIMARY KEY,
                repo TEXT NOT NULL,
                rel_path TEXT NOT NULL,
                kind TEXT NOT NULL,
                name TEXT NOT NULL,
                short_name TEXT NOT NULL,
                char_len INTEGER NOT NULL,
                canon_sig TEXT NOT NULL,
                canon_sig_hash TEXT NOT NULL,
                imports_mathlib INTEGER NOT NULL,
                direct_taint INTEGER NOT NULL,
                is_tainted INTEGER NOT NULL,
                taint_reason TEXT NOT NULL,
                pillar TEXT NOT NULL
            );
            CREATE TABLE edges (
                src_id TEXT NOT NULL,
                dst_id TEXT NOT NULL,
                edge_kind TEXT NOT NULL
            );
            CREATE TABLE equiv_classes (
                canon_sig_hash TEXT PRIMARY KEY,
                representative_name TEXT NOT NULL,
                canon_sig TEXT NOT NULL,
                repo_count INTEGER NOT NULL,
                instance_count INTEGER NOT NULL,
                clean_instance_count INTEGER NOT NULL,
                tainted_instance_count INTEGER NOT NULL,
                avg_char_len REAL NOT NULL,
                babble_mdl_delta_chars REAL NOT NULL,
                mdl_weighted_score REAL NOT NULL,
                target_pillar TEXT NOT NULL,
                repos_csv TEXT NOT NULL
            );
            CREATE TABLE canon_mappings (
                canon_sig_hash TEXT PRIMARY KEY,
                representative_name TEXT NOT NULL,
                target_pillar TEXT NOT NULL,
                clean_repo_count INTEGER NOT NULL,
                clean_instance_count INTEGER NOT NULL,
                babble_mdl_delta_chars REAL NOT NULL,
                exported_to_canon INTEGER NOT NULL
            );
            CREATE VIRTUAL TABLE nodes_fts USING fts5(
                decl_name,
                repo,
                pillar,
                sig_hash,
                tokenize='unicode61'
            );
            """
        )

        sorted_meta = sorted(meta_kv.items())
        con.executemany("INSERT INTO meta (key, value) VALUES (?, ?)", sorted_meta)

        sorted_decls = sorted(all_decls, key=lambda d: d.decl_id)
        node_rows: list[tuple[Any, ...]] = []
        fts_rows: list[tuple[str, str, str, str]] = []
        for d in sorted_decls:
            pillar = classify_canon_pillar(d.short_name, d.canon_sig) or "catalog_only"
            node_rows.append(
                (
                    d.decl_id,
                    d.repo,
                    d.rel_path,
                    d.kind,
                    d.name,
                    d.short_name,
                    d.char_len,
                    d.canon_sig,
                    d.canon_sig_hash,
                    1 if d.imports_mathlib else 0,
                    1 if d.direct_taint else 0,
                    1 if d.decl_id in tainted_ids else 0,
                    d.taint_reason,
                    pillar,
                )
            )
            fts_rows.append((d.name, d.repo, pillar, d.canon_sig_hash))

        con.executemany(
            """
            INSERT INTO nodes (
                decl_id, repo, rel_path, kind, name, short_name, char_len,
                canon_sig, canon_sig_hash, imports_mathlib, direct_taint,
                is_tainted, taint_reason, pillar
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            node_rows,
        )
        con.executemany(
            "INSERT INTO nodes_fts (decl_name, repo, pillar, sig_hash) VALUES (?, ?, ?, ?)",
            fts_rows,
        )

        sorted_edges = sorted(all_edges)
        con.executemany(
            "INSERT INTO edges (src_id, dst_id, edge_kind) VALUES (?, ?, ?)",
            sorted_edges,
        )

        con.executemany(
            """
            INSERT INTO equiv_classes (
                canon_sig_hash, representative_name, canon_sig, repo_count,
                instance_count, clean_instance_count, tainted_instance_count,
                avg_char_len, babble_mdl_delta_chars, mdl_weighted_score,
                target_pillar, repos_csv
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    r["canon_sig_hash"],
                    r["representative_name"],
                    r["canon_sig"],
                    int(r["repo_count"]),
                    int(r["instance_count"]),
                    int(r["clean_instance_count"]),
                    int(r["tainted_instance_count"]),
                    float(r["avg_char_len"]),
                    float(r["babble_mdl_delta_chars"]),
                    float(r["mdl_weighted_score"]),
                    r["target_pillar"],
                    r["repos_csv"],
                )
                for r in equiv_rows
            ],
        )

        con.executemany(
            """
            INSERT INTO canon_mappings (
                canon_sig_hash, representative_name, target_pillar,
                clean_repo_count, clean_instance_count,
                babble_mdl_delta_chars, exported_to_canon
            ) VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            [
                (
                    r["canon_sig_hash"],
                    r["representative_name"],
                    r["target_pillar"],
                    int(r["clean_repo_count"]),
                    int(r["clean_instance_count"]),
                    float(r["babble_mdl_delta_chars"]),
                    1 if r["exported_to_canon"] else 0,
                )
                for r in canon_mapping_rows
            ],
        )

        con.executescript(
            """
            CREATE INDEX idx_nodes_repo ON nodes(repo);
            CREATE INDEX idx_nodes_sig_hash ON nodes(canon_sig_hash);
            CREATE INDEX idx_nodes_pillar ON nodes(pillar);
            CREATE INDEX idx_edges_src ON edges(src_id);
            CREATE INDEX idx_edges_dst ON edges(dst_id);
            INSERT INTO nodes_fts(nodes_fts) VALUES('optimize');
            """
        )
        con.execute("PRAGMA optimize(0x10002)")
        con.commit()
    except Exception:
        con.close()
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    else:
        con.close()

    os.replace(tmp_path, sqlite_out)
    for suffix in ("-wal", "-shm", "-journal"):
        sidecar = Path(f"{sqlite_out}{suffix}")
        if sidecar.exists():
            sidecar.unlink()


def verify_sqlite_parquet_duckdb_parity(
    sqlite_path: Path,
    parquet_paths: dict[str, Path],
    *,
    forbidden_names: frozenset[str] | None = None,
    fts_latency_gate_ms: float = FTS5_LATENCY_GATE_MS,
) -> dict[str, Any]:
    """Verify integrity_check==ok, exact SQLite==Parquet==DuckDB row/hash parity, 0 leaks & <5ms FTS5."""
    uri = f"file:{sqlite_path.resolve().as_posix()}?mode=ro&immutable=1"
    scon = sqlite3.connect(uri, uri=True)
    dcon = duckdb.connect(":memory:")
    mention_re = build_forbidden_mention_re(forbidden_names or frozenset())

    split_specs: tuple[tuple[str, str, tuple[str, ...]], ...] = (
        (
            "declarations",
            "nodes",
            (
                "decl_id",
                "repo",
                "rel_path",
                "kind",
                "name",
                "short_name",
                "char_len",
                "canon_sig",
                "canon_sig_hash",
                "imports_mathlib",
                "direct_taint",
                "is_tainted",
                "taint_reason",
            ),
        ),
        (
            "equivalence_classes",
            "equiv_classes",
            (
                "canon_sig_hash",
                "representative_name",
                "canon_sig",
                "repo_count",
                "instance_count",
                "clean_instance_count",
                "tainted_instance_count",
                "avg_char_len",
                "babble_mdl_delta_chars",
                "mdl_weighted_score",
                "target_pillar",
                "repos_csv",
            ),
        ),
        (
            "dependency_edges",
            "edges",
            ("src_id", "dst_id", "edge_kind"),
        ),
        (
            "canon_mappings",
            "canon_mappings",
            (
                "canon_sig_hash",
                "representative_name",
                "target_pillar",
                "clean_repo_count",
                "clean_instance_count",
                "babble_mdl_delta_chars",
                "exported_to_canon",
            ),
        ),
    )

    try:
        scon.execute("PRAGMA mmap_size = 0")
        ic_rows = [str(r[0]) for r in scon.execute("PRAGMA integrity_check").fetchall()]
        if ic_rows != ["ok"]:
            raise ValueError(f"SQLITE_INTEGRITY_FAILED: {ic_rows}")
        jm_row = scon.execute("PRAGMA journal_mode").fetchone()
        journal_mode = str(jm_row[0]).lower() if jm_row else ""
        if journal_mode != "delete":
            raise ValueError(f"SQLITE_JOURNAL_MODE_UNEXPECTED: {journal_mode!r} != 'delete'")

        table_rows: dict[str, int] = {}
        content_hashes: dict[str, str] = {}

        for split_name, sqlite_tbl, sqlite_cols in split_specs:
            pq_path = parquet_paths[split_name]
            pa_tbl = pq.read_table(pq_path)
            pa_dict = pa_tbl.to_pydict()
            pa_col_lists = [pa_dict[c] for c in pa_tbl.column_names]
            pa_rows_list = list(zip(*pa_col_lists, strict=True)) if pa_tbl.num_rows > 0 else []

            posix_str = pq_path.as_posix().replace("'", "''")
            duck_rows_list = dcon.execute(f"SELECT * FROM read_parquet('{posix_str}')").fetchall()

            sql_cols_csv = ", ".join(sqlite_cols)
            sqlite_rows_list = scon.execute(f"SELECT {sql_cols_csv} FROM {sqlite_tbl}").fetchall()

            if not (len(pa_rows_list) == len(duck_rows_list) == len(sqlite_rows_list)):
                raise ValueError(
                    f"TRIPLE_PARITY_ROW_MISMATCH[{split_name}]: "
                    f"pyarrow={len(pa_rows_list)} duckdb={len(duck_rows_list)} sqlite={len(sqlite_rows_list)}"
                )

            pa_hash = _hash_canonical_rows(pa_rows_list)
            duck_hash = _hash_canonical_rows(duck_rows_list)
            sqlite_hash = _hash_canonical_rows(sqlite_rows_list)
            if not (pa_hash == duck_hash == sqlite_hash):
                raise ValueError(
                    f"TRIPLE_PARITY_HASH_MISMATCH[{split_name}]: "
                    f"pyarrow={pa_hash[:16]} duckdb={duck_hash[:16]} sqlite={sqlite_hash[:16]}"
                )

            table_rows[sqlite_tbl] = len(sqlite_rows_list)
            content_hashes[split_name] = sqlite_hash

        # Verify nodes_fts row count matches nodes exactly
        fts_cnt_row = scon.execute("SELECT COUNT(*) FROM nodes_fts").fetchone()
        fts_cnt = int(fts_cnt_row[0]) if fts_cnt_row else -1
        if fts_cnt != table_rows["nodes"]:
            raise ValueError(f"SQLITE_FTS_ROW_MISMATCH: nodes_fts={fts_cnt} != nodes={table_rows['nodes']}")
        table_rows["nodes_fts"] = fts_cnt

        # Hygiene scan across all SQLite text columns (0 machine paths, 0 embargo tokens)
        for tbl_name, col_sql in (
            ("meta", "key, value"),
            ("nodes", "decl_id, repo, rel_path, name, canon_sig, taint_reason, pillar"),
            ("edges", "src_id, dst_id, edge_kind"),
            ("equiv_classes", "representative_name, canon_sig, target_pillar, repos_csv"),
            ("canon_mappings", "representative_name, target_pillar"),
        ):
            for row in scon.execute(f"SELECT {col_sql} FROM {tbl_name}"):
                for val in row:
                    if not val:
                        continue
                    sval = str(val)
                    if _MACHINE_PATH_RE.search(sval):
                        raise ValueError(f"SQLITE_MACHINE_PATH_LEAK[{tbl_name}]: {sval[:120]}")
                    if mention_re is not None and mention_re.search(sval):
                        raise ValueError(f"SQLITE_EMBARGO_LEAK[{tbl_name}]: {sval[:120]}")

        # Benchmark 20 warm FTS5 lemma queries
        for q in FTS5_BENCHMARK_QUERIES:
            scon.execute(
                "SELECT decl_name, repo, pillar, sig_hash FROM nodes_fts WHERE nodes_fts MATCH ? LIMIT 25",
                (q,),
            ).fetchall()

        timings_ms: list[float] = []
        total_hits = 0
        for q in FTS5_BENCHMARK_QUERIES:
            t_start = time.perf_counter()
            res = scon.execute(
                "SELECT decl_name, repo, pillar, sig_hash FROM nodes_fts WHERE nodes_fts MATCH ? LIMIT 25",
                (q,),
            ).fetchall()
            timings_ms.append((time.perf_counter() - t_start) * 1000.0)
            total_hits += len(res)

        median_ms = statistics.median(timings_ms)
        max_ms = max(timings_ms)
        if median_ms >= fts_latency_gate_ms:
            raise ValueError(
                f"SQLITE_FTS5_LATENCY_GATE_FAILED: median={median_ms:.3f}ms >= {fts_latency_gate_ms:.1f}ms"
            )

        return {
            "integrity_check": "ok",
            "journal_mode": journal_mode,
            "table_rows": table_rows,
            "split_content_sha256": content_hashes,
            "fts5_queries": len(FTS5_BENCHMARK_QUERIES),
            "fts5_total_hits": total_hits,
            "fts5_median_ms": round(median_ms, 4),
            "fts5_max_ms": round(max_ms, 4),
            "fts5_latency_gate_ms": fts_latency_gate_ms,
            "fts5_latency_gate_passed": median_ms < fts_latency_gate_ms,
        }
    finally:
        scon.close()
        dcon.close()


def render_hf_dataset_card(summary: dict[str, Any]) -> str:
    """Render embargo-free, path-free HuggingFace dataset card with canonical attribution."""
    lineage = summary["ledger_lineage_sha256"]
    admitted_n = int(summary["shipped_repos_admitted"])
    total_rows = sum(int(v) for v in summary["parquet_rows"].values())
    size_cat = "100K<n<1M" if total_rows >= 100_000 else ("10K<n<100K" if total_rows >= 10_000 else "n<1K")
    return f"""---
license: mit
pretty_name: Constellation Proof Hypergraph ({admitted_n}-Repo Pure-Init Lean 4 Canon)
task_categories:
  - other
language:
  - en
tags:
  - lean4
  - formal-verification
  - theorem-proving
  - proof-hypergraph
  - pure-init
  - binder-modulo-hashing
  - bytesec
size_categories:
  - {size_cat}
configs:
  - config_name: declarations
    data_files: data/declarations.parquet
  - config_name: equivalence_classes
    data_files: data/equivalence_classes.parquet
  - config_name: dependency_edges
    data_files: data/dependency_edges.parquet
  - config_name: canon_mappings
    data_files: data/canon_mappings.parquet
---

# Constellation Proof Hypergraph (`ConstellationCore` v{CONSTELLATION_CORE_VERSION} · `{admitted_n}` Repos)

Binder-modulo alpha-normalized Lean 4 proof hypergraph (`arXiv:2611.29603`) and `babble`-MDL {summary['pillar_count']}-pillar shared-proof canon catalog (`RatQ`, `RatInterval`, `LinAlg`, `FinSum`, `CertComb`, `Protocol`, `CryptoPrim`, `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`, `WireJson`, `PairwiseWitness`, `BugCert`, `CapFlow`, `PinnedRegistry`, `GaloisControl`) mined strictly from the **{admitted_n} publicly archived `SHIPPED_ZENODO` repositories** (`{summary['lean_repos_scanned']}` Lean-bearing repositories, `{summary['lean_files_scanned']}` clean `.lean` files, `{summary['total_declarations']:,}` declarations, `{summary['clean_declarations']:,}` Pure-Init clean declarations, `{summary['shared_equivalence_classes']}` cross-repo equivalence classes with `m >= 2`).

- **Interactive Browser Explorer (Zero-GPU Space):** [huggingface.co/spaces/jdendres93/constellation-lab](https://huggingface.co/spaces/jdendres93/constellation-lab)
- **Companion HF Datasets:** [constellation-lean4-certificates](https://huggingface.co/datasets/jdendres93/constellation-lean4-certificates) · [real-code-bug-injection-bench](https://huggingface.co/datasets/jdendres93/real-code-bug-injection-bench) · [certified-geometric-packings (`CC0-1.0`)](https://huggingface.co/datasets/jdendres93/certified-geometric-packings)

## Dataset Splits (`4` Pure Parquet Tables)

| Split | File | Rows | Description |
| :--- | :--- | ---: | :--- |
| `declarations` | `data/declarations.parquet` | {summary['parquet_rows']['declarations']} | Clean & taint-audited Lean 4 declarations with binder-modulo `canon_sig_hash` |
| `equivalence_classes` | `data/equivalence_classes.parquet` | {summary['parquet_rows']['equivalence_classes']} | Cross-repo (`m >= 2`) binder-modulo equivalence classes ranked by `babble`-MDL |
| `dependency_edges` | `data/dependency_edges.parquet` | {summary['parquet_rows']['dependency_edges']} | Intra-repo declaration symbol-reference dependency edges |
| `canon_mappings` | `data/canon_mappings.parquet` | {summary['parquet_rows']['canon_mappings']} | Taint-free (`clean_taint_leaks == 0`) mappings into the {summary['pillar_count']} `ConstellationCore` pillars (incl. `FinSum`, `ByteSec`, `AbstractEqSat`, `MemLayout`, `Consensus`, `WireJson`, `PairwiseWitness`, `BugCert`, `RatInterval`, `CapFlow`, `PinnedRegistry` & `GaloisControl`) |

## Provenance & Integrity

- **Lineage Lock (`ledger_lineage_sha256`):** `{lineage}`
- **Taint Audit:** `clean_taint_leaks == {summary['clean_taint_leaks']}` (`Mathlib`, `sorry`, `native_decide`, and custom `axiom` seeds transitively excluded from `canon_mappings`).
- **Triple-Engine Parity:** Verified bit-exact across PyArrow Parquet, DuckDB `read_parquet`, and portable out-of-repo SQLite + FTS5 (`mine_constellation_canon.py --sqlite-out`).
- **Allowlist Policy:** Admits strictly publicly archived `SHIPPED_ZENODO` repositories (`>= 62` Law C4 floor); zero frozen-immutable, zero Kaggle holdout, and zero embargoed repositories are indexed.
- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance:** Research tooling, formalization scripts, and documentation are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed.
- **License:** MIT (`SPDX-License-Identifier: MIT`).

## Citation

```bibtex
@misc{{endres2026constellationcore,
  author       = {{Endres, Jordan D.}},
  title        = {{ConstellationCore: {admitted_n}-Repo {summary['pillar_count']}-Pillar Pure-Init Lean 4.37.0 Shared Proof Canon, Offline Amalgamation and Binder-Modulo Proof Hypergraph}},
  year         = {{2026}},
  version      = {{{CONSTELLATION_CORE_VERSION}}},
  doi          = {{10.5281/zenodo.25448872}},
  url          = {{https://github.com/inSeas0n/constellation-core}}
}}
```

## Affiliation Disclaimer

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
"""


def resolve_repo_dir(repos_root: Path, repo_name: str) -> Path:
    """Resolve an allowlisted repo under repos_root or organized subdirs (codecert/, frontiers/)."""
    for candidate in (
        repos_root / repo_name,
        repos_root / "codecert" / repo_name,
        repos_root / "frontiers" / repo_name,
    ):
        if candidate.is_dir():
            return candidate
    return repos_root / repo_name


def run_miner(
    ledger_path: Path,
    repos_root: Path,
    catalog_out: Path,
    staging_dir: Path,
    max_wall_sec: float = 120.0,
    stop_file: Path | None = None,
    extra_edges: list[tuple[str, str, str]] | None = None,
    forbidden_repos: frozenset[str] | None = None,
    min_shipped_repos: int = DEFAULT_MIN_SHIPPED_REPOS,
    sqlite_out: Path | None = None,
    allow_in_repo_tmp: bool = False,
    repo_root: Path = REPO_ROOT_DIR,
    mirror_staging_dir: Path | None = None,
) -> tuple[int, dict[str, Any]]:
    """Run the full allowlisted 62+-repo miner & optional SQLite builder; return (rc, summary)."""
    t0 = time.monotonic()
    validated_sqlite: Path | None = None
    if sqlite_out is not None:
        validated_sqlite = validate_sqlite_out_path(
            sqlite_out, repo_root=repo_root, allow_in_repo_tmp=allow_in_repo_tmp
        )

    admitted, lineage_sha, status_counts = load_allowlisted_repos(
        ledger_path,
        forbidden_repos=forbidden_repos,
        min_shipped_repos=min_shipped_repos,
    )
    forbidden_mentions = derive_forbidden_mention_names(
        ledger_path, extra_forbidden=forbidden_repos
    )

    all_decls: list[DeclRecord] = []
    all_edges: list[tuple[str, str, str]] = []
    lean_repos_scanned = 0
    total_files_scanned = 0

    for entry in admitted:
        if stop_file is not None and stop_file.exists():
            return 3, {"stopped": True, "reason": "stop_file", "ledger_lineage_sha256": lineage_sha}
        if (time.monotonic() - t0) > max_wall_sec:
            return 3, {"stopped": True, "reason": "max_wall_sec", "ledger_lineage_sha256": lineage_sha}
        repo_name = str(entry["name"])
        repo_dir = (
            repo_root
            if repo_name == "constellation-core"
            and (repo_root / "lean" / "ConstellationCore").is_dir()
            else resolve_repo_dir(repos_root, repo_name)
        )
        decls, edges, fcount = scan_repo_lean_files(repo_name, repo_dir)
        if fcount > 0:
            lean_repos_scanned += 1
        total_files_scanned += fcount
        all_decls.extend(decls)
        all_edges.extend(edges)

    if extra_edges:
        all_edges.extend(extra_edges)

    # Transitive taint propagation (Law C6)
    direct_taint_ids = {d.decl_id for d in all_decls if d.direct_taint}
    tainted_ids = propagate_taint(direct_taint_ids, all_edges)

    # Group by binder-modulo canonical signature hash (`arXiv:2611.29603`)
    by_hash: dict[str, list[DeclRecord]] = defaultdict(list)
    for d in all_decls:
        by_hash[d.canon_sig_hash].append(d)

    equiv_rows: list[dict[str, Any]] = []
    canon_mapping_rows: list[dict[str, Any]] = []
    clean_class_members: dict[str, list[str]] = {}

    l_imp = 24.0
    for sig_hash, members in by_hash.items():
        # Skip empty-return declarations (e.g. `structure Foo where` with no signature body)
        rep_sig = members[0].canon_sig
        if rep_sig.endswith(":") or rep_sig == ":":
            continue
        distinct_repos = sorted({m.repo for m in members})
        m_repos = len(distinct_repos)
        if m_repos < 2:
            continue
        # Only count clean members for canon promotion; record taint status transparently
        clean_members = [d for d in members if d.decl_id not in tainted_ids]
        tainted_count = len(members) - len(clean_members)
        avg_len = sum(d.char_len for d in members) / len(members)
        delta_l = m_repos * avg_len - (avg_len + m_repos * l_imp)
        mdl_score = max(0.0, delta_l) * math.log1p(m_repos)

        # Representative name: most frequent short_name (tie-broken lexicographically)
        name_freq: dict[str, int] = defaultdict(int)
        for d in members:
            name_freq[d.short_name] += 1
        rep_name = sorted(name_freq.items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
        rep_sig = members[0].canon_sig
        pillar = classify_canon_pillar(rep_name, rep_sig)

        equiv_rows.append(
            {
                "canon_sig_hash": sig_hash,
                "representative_name": rep_name,
                "canon_sig": rep_sig,
                "repo_count": m_repos,
                "instance_count": len(members),
                "clean_instance_count": len(clean_members),
                "tainted_instance_count": tainted_count,
                "avg_char_len": round(avg_len, 2),
                "babble_mdl_delta_chars": round(delta_l, 2),
                "mdl_weighted_score": round(mdl_score, 2),
                "target_pillar": pillar or "catalog_only",
                "repos_csv": ",".join(distinct_repos),
            }
        )

        # Export to canon_mappings ONLY when assigned to one of the 17 pillars and has clean members
        if pillar is not None and len(clean_members) > 0:
            clean_distinct_repos = sorted({d.repo for d in clean_members})
            if len(clean_distinct_repos) >= 2:
                clean_class_members[sig_hash] = [d.decl_id for d in clean_members]
                canon_mapping_rows.append(
                    {
                        "canon_sig_hash": sig_hash,
                        "representative_name": rep_name,
                        "target_pillar": pillar,
                        "clean_repo_count": len(clean_distinct_repos),
                        "clean_instance_count": len(clean_members),
                        "babble_mdl_delta_chars": round(delta_l, 2),
                        "exported_to_canon": True,
                    }
                )

    equiv_rows.sort(
        key=lambda r: (-float(r["mdl_weighted_score"]), -int(r["repo_count"]), str(r["canon_sig_hash"]))
    )
    canon_mapping_rows.sort(
        key=lambda r: (str(r["target_pillar"]), -float(r["babble_mdl_delta_chars"]), str(r["canon_sig_hash"]))
    )

    # Hard Law C6 fail-closed taint check
    clean_taint_leaks = verify_canon_taint_free(
        canon_mapping_rows, tainted_ids, clean_class_members
    )

    # Build PyArrow tables for all 4 splits
    decl_table = pa.Table.from_pydict(
        {
            "decl_id": [d.decl_id for d in all_decls],
            "repo": [d.repo for d in all_decls],
            "rel_path": [d.rel_path for d in all_decls],
            "kind": [d.kind for d in all_decls],
            "name": [d.name for d in all_decls],
            "short_name": [d.short_name for d in all_decls],
            "char_len": [d.char_len for d in all_decls],
            "canon_sig": [d.canon_sig for d in all_decls],
            "canon_sig_hash": [d.canon_sig_hash for d in all_decls],
            "imports_mathlib": [d.imports_mathlib for d in all_decls],
            "direct_taint": [d.direct_taint for d in all_decls],
            "is_tainted": [d.decl_id in tainted_ids for d in all_decls],
            "taint_reason": [d.taint_reason for d in all_decls],
        },
        schema=pa.schema(
            [
                ("decl_id", pa.string()),
                ("repo", pa.string()),
                ("rel_path", pa.string()),
                ("kind", pa.string()),
                ("name", pa.string()),
                ("short_name", pa.string()),
                ("char_len", pa.int64()),
                ("canon_sig", pa.string()),
                ("canon_sig_hash", pa.string()),
                ("imports_mathlib", pa.bool_()),
                ("direct_taint", pa.bool_()),
                ("is_tainted", pa.bool_()),
                ("taint_reason", pa.string()),
            ]
        ),
    )

    equiv_table = pa.Table.from_pydict(
        {
            "canon_sig_hash": [r["canon_sig_hash"] for r in equiv_rows],
            "representative_name": [r["representative_name"] for r in equiv_rows],
            "canon_sig": [r["canon_sig"] for r in equiv_rows],
            "repo_count": [r["repo_count"] for r in equiv_rows],
            "instance_count": [r["instance_count"] for r in equiv_rows],
            "clean_instance_count": [r["clean_instance_count"] for r in equiv_rows],
            "tainted_instance_count": [r["tainted_instance_count"] for r in equiv_rows],
            "avg_char_len": [r["avg_char_len"] for r in equiv_rows],
            "babble_mdl_delta_chars": [r["babble_mdl_delta_chars"] for r in equiv_rows],
            "mdl_weighted_score": [r["mdl_weighted_score"] for r in equiv_rows],
            "target_pillar": [r["target_pillar"] for r in equiv_rows],
            "repos_csv": [r["repos_csv"] for r in equiv_rows],
        },
        schema=pa.schema(
            [
                ("canon_sig_hash", pa.string()),
                ("representative_name", pa.string()),
                ("canon_sig", pa.string()),
                ("repo_count", pa.int64()),
                ("instance_count", pa.int64()),
                ("clean_instance_count", pa.int64()),
                ("tainted_instance_count", pa.int64()),
                ("avg_char_len", pa.float64()),
                ("babble_mdl_delta_chars", pa.float64()),
                ("mdl_weighted_score", pa.float64()),
                ("target_pillar", pa.string()),
                ("repos_csv", pa.string()),
            ]
        ),
    )

    edge_table = pa.Table.from_pydict(
        {
            "src_decl_id": [e[0] for e in all_edges],
            "dst_decl_id": [e[1] for e in all_edges],
            "edge_kind": [e[2] for e in all_edges],
        },
        schema=pa.schema(
            [
                ("src_decl_id", pa.string()),
                ("dst_decl_id", pa.string()),
                ("edge_kind", pa.string()),
            ]
        ),
    )

    canon_table = pa.Table.from_pydict(
        {
            "canon_sig_hash": [r["canon_sig_hash"] for r in canon_mapping_rows],
            "representative_name": [r["representative_name"] for r in canon_mapping_rows],
            "target_pillar": [r["target_pillar"] for r in canon_mapping_rows],
            "clean_repo_count": [r["clean_repo_count"] for r in canon_mapping_rows],
            "clean_instance_count": [r["clean_instance_count"] for r in canon_mapping_rows],
            "babble_mdl_delta_chars": [r["babble_mdl_delta_chars"] for r in canon_mapping_rows],
            "exported_to_canon": [r["exported_to_canon"] for r in canon_mapping_rows],
        },
        schema=pa.schema(
            [
                ("canon_sig_hash", pa.string()),
                ("representative_name", pa.string()),
                ("target_pillar", pa.string()),
                ("clean_repo_count", pa.int64()),
                ("clean_instance_count", pa.int64()),
                ("babble_mdl_delta_chars", pa.float64()),
                ("exported_to_canon", pa.bool_()),
            ]
        ),
    )

    data_dir = staging_dir / "data"
    parquet_paths = {
        "declarations": data_dir / "declarations.parquet",
        "equivalence_classes": data_dir / "equivalence_classes.parquet",
        "dependency_edges": data_dir / "dependency_edges.parquet",
        "canon_mappings": data_dir / "canon_mappings.parquet",
    }
    _write_parquet_with_meta(decl_table, parquet_paths["declarations"], lineage_sha)
    _write_parquet_with_meta(equiv_table, parquet_paths["equivalence_classes"], lineage_sha)
    _write_parquet_with_meta(edge_table, parquet_paths["dependency_edges"], lineage_sha)
    _write_parquet_with_meta(canon_table, parquet_paths["canon_mappings"], lineage_sha)

    parquet_rows = verify_pyarrow_duckdb_parity(parquet_paths)

    sqlite_parity_live: dict[str, Any] | None = None
    sqlite_summary_deterministic: dict[str, Any] | None = None
    if validated_sqlite is not None:
        meta_kv = {
            "schema_version": "constellation_core.owned_proof_graph.v1",
            "constellation_core_version": CONSTELLATION_CORE_VERSION,
            "ledger_lineage_sha256": lineage_sha,
            "allowlist_status": "SHIPPED_ZENODO",
            "shipped_repos_admitted": str(len(admitted)),
            "lean_repos_scanned": str(lean_repos_scanned),
            "lean_files_scanned": str(total_files_scanned),
            "total_declarations": str(len(all_decls)),
            "clean_declarations": str(len(all_decls) - len(tainted_ids)),
            "tainted_declarations": str(len(tainted_ids)),
            "clean_taint_leaks": str(clean_taint_leaks),
            "shared_equivalence_classes": str(len(equiv_rows)),
            "canon_mappings_exported": str(len(canon_mapping_rows)),
            "pillar_count": str(len(CANON_PILLAR_RULES)),
        }
        build_owned_proof_graph_sqlite(
            validated_sqlite,
            all_decls=all_decls,
            tainted_ids=tainted_ids,
            all_edges=all_edges,
            equiv_rows=equiv_rows,
            canon_mapping_rows=canon_mapping_rows,
            meta_kv=meta_kv,
        )
        sqlite_parity_live = verify_sqlite_parquet_duckdb_parity(
            validated_sqlite,
            parquet_paths,
            forbidden_names=forbidden_mentions,
        )
        # Keep tracked catalog 100% deterministic across runs (omit volatile timings_ms)
        sqlite_summary_deterministic = {
            "out_of_repo_policy": "LOCALAPPDATA/connectome/proof_graph/owned_proof_graph.sqlite",
            "integrity_check": sqlite_parity_live["integrity_check"],
            "journal_mode": sqlite_parity_live["journal_mode"],
            "triple_engine_parity_verified": True,
            "table_rows": sqlite_parity_live["table_rows"],
            "split_content_sha256": sqlite_parity_live["split_content_sha256"],
            "fts5_queries": sqlite_parity_live["fts5_queries"],
            "fts5_latency_gate_ms": sqlite_parity_live["fts5_latency_gate_ms"],
            "fts5_latency_gate_passed": sqlite_parity_live["fts5_latency_gate_passed"],
        }

    pillar_summary: dict[str, dict[str, Any]] = {}
    for pillar, _ in CANON_PILLAR_RULES:
        rows_p = [r for r in canon_mapping_rows if r["target_pillar"] == pillar]
        pillar_summary[pillar] = {
            "mapped_classes": len(rows_p),
            "positive_mdl_chars": round(
                sum(max(0.0, float(r["babble_mdl_delta_chars"])) for r in rows_p), 2
            ),
        }

    summary: dict[str, Any] = {
        "schema": "constellation_core.canon_catalog.v1",
        "version": CONSTELLATION_CORE_VERSION,
        "ledger_lineage_sha256": lineage_sha,
        "allowlist_status": "SHIPPED_ZENODO",
        "law_c4_min_shipped_repos": min_shipped_repos,
        "shipped_repos_admitted": len(admitted),
        "ledger_status_counts": status_counts,
        "lean_repos_scanned": lean_repos_scanned,
        "lean_files_scanned": total_files_scanned,
        "total_declarations": len(all_decls),
        "clean_declarations": len(all_decls) - len(tainted_ids),
        "tainted_declarations": len(tainted_ids),
        "clean_taint_leaks": clean_taint_leaks,
        "pillar_count": len(CANON_PILLAR_RULES),
        "shared_equivalence_classes": len(equiv_rows),
        "positive_mdl_classes": sum(1 for r in equiv_rows if float(r["babble_mdl_delta_chars"]) > 0),
        "total_positive_mdl_chars": round(
            sum(max(0.0, float(r["babble_mdl_delta_chars"])) for r in equiv_rows), 2
        ),
        "canon_mappings_exported": len(canon_mapping_rows),
        "pillar_summary": pillar_summary,
        "parquet_rows": parquet_rows,
        "top_equivalence_classes": equiv_rows[:25],
    }
    if sqlite_summary_deterministic is not None:
        summary["sqlite_proof_graph"] = sqlite_summary_deterministic

    catalog_json = json.dumps(summary, indent=2) + "\n"
    _assert_clean_text(
        catalog_json, "constellation_canon_catalog.json", forbidden_names=forbidden_mentions
    )
    catalog_out.parent.mkdir(parents=True, exist_ok=True)
    catalog_out.write_text(catalog_json, encoding="utf-8", newline="\n")

    card_md = render_hf_dataset_card(summary)
    _assert_clean_text(card_md, "hf_dataset_card", forbidden_names=forbidden_mentions)
    (staging_dir / "README.md").write_text(card_md, encoding="utf-8", newline="\n")

    if mirror_staging_dir is not None and mirror_staging_dir.resolve() != staging_dir.resolve():
        mirror_data = mirror_staging_dir / "data"
        mirror_data.mkdir(parents=True, exist_ok=True)
        for p in parquet_paths.values():
            shutil.copy2(p, mirror_data / p.name)
        (mirror_staging_dir / "README.md").write_text(card_md, encoding="utf-8", newline="\n")

    if sqlite_parity_live is not None:
        summary = dict(summary)
        summary["sqlite_live_metrics"] = {
            "fts5_median_ms": sqlite_parity_live["fts5_median_ms"],
            "fts5_max_ms": sqlite_parity_live["fts5_max_ms"],
            "fts5_total_hits": sqlite_parity_live["fts5_total_hits"],
        }

    return 0, summary


def main(argv: list[str] | None = None) -> int:
    repo_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, default=DEFAULT_LEDGER)
    parser.add_argument("--repos-root", type=Path, default=DEFAULT_REPOS_ROOT)
    parser.add_argument(
        "--catalog-out",
        type=Path,
        default=repo_root / "artifacts" / "constellation_canon_catalog.json",
    )
    parser.add_argument(
        "--staging-dir",
        type=Path,
        default=repo_root / "out" / "hf_staging" / "constellation-proof-hypergraph",
    )
    parser.add_argument(
        "--mirror-staging-dir",
        type=Path,
        default=None,
        help="Optional secondary staging directory to mirror the 4 Parquet splits & README.md.",
    )
    parser.add_argument(
        "--min-shipped-repos",
        type=int,
        default=DEFAULT_MIN_SHIPPED_REPOS,
        help="Law C4 minimum SHIPPED_ZENODO repository floor (default: 62).",
    )
    parser.add_argument(
        "--sqlite-out",
        type=Path,
        default=default_sqlite_out(),
        help="Out-of-repo path for deterministic owned_proof_graph.sqlite.",
    )
    parser.add_argument(
        "--no-sqlite",
        action="store_true",
        help="Skip owned_proof_graph.sqlite generation.",
    )
    parser.add_argument(
        "--allow-in-repo-tmp",
        action="store_true",
        help="Unit-test-only override permitting --sqlite-out inside the repo root.",
    )
    parser.add_argument("--max-wall-sec", type=float, default=120.0)
    parser.add_argument("--stop-file", type=Path, default=None)
    args = parser.parse_args(argv)

    try:
        rc, summary = run_miner(
            ledger_path=args.ledger,
            repos_root=args.repos_root,
            catalog_out=args.catalog_out,
            staging_dir=args.staging_dir,
            max_wall_sec=args.max_wall_sec,
            stop_file=args.stop_file,
            min_shipped_repos=args.min_shipped_repos,
            sqlite_out=None if args.no_sqlite else args.sqlite_out,
            allow_in_repo_tmp=args.allow_in_repo_tmp,
            repo_root=repo_root,
            mirror_staging_dir=args.mirror_staging_dir,
        )
    except (EmbargoLeakError, ProofTaintLeakError, LawC4GateError, InRepoSqlitePathError) as exc:
        print(f"MINER_FAIL_CLOSED: {exc}", file=sys.stderr)
        return 2
    except Exception as exc:  # noqa: BLE001
        print(f"MINER_ERROR: {exc}", file=sys.stderr)
        return 1

    if rc == 3:
        print(f"MINER_STOPPED_CLEANLY: {json.dumps(summary, sort_keys=True)}")
        return 3

    sqlite_extra = ""
    if "sqlite_live_metrics" in summary:
        m = summary["sqlite_live_metrics"]
        sqlite_extra = f" fts5_median_ms={m['fts5_median_ms']} fts5_hits={m['fts5_total_hits']}"

    print(
        f"MINER_OK: v={summary['version']} pillars={summary['pillar_count']} "
        f"repos={summary['lean_repos_scanned']}/{summary['shipped_repos_admitted']} "
        f"files={summary['lean_files_scanned']} decls={summary['total_declarations']} "
        f"equiv={summary['shared_equivalence_classes']} canon={summary['canon_mappings_exported']} "
        f"taint_leaks={summary['clean_taint_leaks']} lineage={summary['ledger_lineage_sha256'][:16]}"
        f"{sqlite_extra}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
