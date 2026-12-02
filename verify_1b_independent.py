"""Independent zero-float exact rational/integer evaluator for teorth problem 1b.

Derived directly from the teorth/optimizationproblems 1b specification:
    C_1b = inf_{f,g} sup_{x in [-2, 2]} int_{-1}^1 f(t) g(x + t) dt
for measurable f, g : [-1, 1] -> [0, 1] with f + g = 1 on [-1, 1] and
int_{-1}^1 f(t) dt = 1 (extended by 0 outside [-1, 1]).

For an N-bin step-function certificate (N >= 2 even) with integer weights
q_0, ..., q_{N-1} in [0, D] and sum(q) = (N // 2) * D, the overlap H(x) is
continuous and piecewise affine on grid intervals [s*w, (s+1)*w] (w = 2/N),
so its supremum over [-2, 2] is attained at an integer shift s in
{-(N-1), ..., N-1}, corresponding to convolution index m = (N-1) - s:
    H(s * w) = ((q * r)_m) / ((N // 2) * D^2),  where r_k = D - q_{N-1-k}.

Mathematical core uses ONLY exact integer arithmetic:
  - Dynamic multi-prime 30-bit vectorized NumPy Stockham radix-2 integer NTT
  - Vectorized Garner mixed-radix CRT + lexicographic argmax
  - Direct O(N) Python arbitrary-precision int verification at deciding knot,
    neighbor knots, and center knot (s = 0).

Zero code, helpers, or imports are shared with hunt_2026/.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import struct
import sys
import time
from typing import Any, Sequence

import numpy as np

# 8 distinct 30-bit NTT-friendly primes p < 2^30 with 2^23 | (p - 1) and
# primitive roots g mod p. Product exceeds 1.07e71; max transform M = 2^23.
_NTT_PRIMES_30BIT: tuple[tuple[int, int], ...] = (
    (998244353, 3),
    (897581057, 3),
    (880803841, 26),
    (754974721, 11),
    (645922817, 3),
    (595591169, 3),
    (469762049, 3),
    (377487361, 7),
)
_MAX_TRANSFORM_LOG2 = 23
_MAX_TRANSFORM_SIZE = 1 << _MAX_TRANSFORM_LOG2


def _require_strict_int(value: Any, name: str) -> int:
    if not isinstance(value, int) or isinstance(value, bool):
        raise ValueError(f"{name} must be a strict int, got {type(value).__name__}")
    return value


def format_ceil_decimal(num: int, den: int, ndigits: int = 18) -> str:
    """Return exact ceiling of num / den to ``ndigits`` decimal places using int arithmetic."""
    _require_strict_int(num, "num")
    _require_strict_int(den, "den")
    _require_strict_int(ndigits, "ndigits")
    if den <= 0:
        raise ValueError(f"den must be positive, got {den}")
    if num < 0:
        raise ValueError(f"num must be non-negative, got {num}")
    if ndigits < 1:
        raise ValueError(f"ndigits must be >= 1, got {ndigits}")

    scale = 10**ndigits
    scaled_ceil = (num * scale + den - 1) // den
    whole, frac = divmod(scaled_ceil, scale)
    return f"{whole}.{frac:0{ndigits}d}"


def _parse_json_certificate(raw_bytes: bytes, path: Path) -> tuple[list[int], int | None]:
    try:
        payload = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError(f"Malformed JSON certificate {path}: {exc}") from exc

    scale_override: int | None = None
    if isinstance(payload, list):
        seq = payload
    elif isinstance(payload, dict):
        seq = None
        for key in ("q", "array", "values", "weights"):
            if key in payload:
                seq = payload[key]
                break
        if seq is None or not isinstance(seq, list):
            raise ValueError(
                f"JSON certificate {path} must contain a list under q/array/values/weights"
            )
        for scale_key in ("D", "scale"):
            if scale_key in payload and payload[scale_key] is not None:
                scale_override = _require_strict_int(payload[scale_key], scale_key)
                break
    else:
        raise ValueError(f"JSON certificate {path} must be a list or dict")

    q_list: list[int] = []
    for idx, elem in enumerate(seq):
        q_list.append(_require_strict_int(elem, f"q[{idx}]"))
    return q_list, scale_override


def load_1b_certificate(path: Path | str) -> tuple[list[int], int | None, str]:
    """Load a 1b step-function certificate from ``.i64le.gz``, ``.i64le``, or ``.json``.

    Returns ``(q_list, embedded_D_or_None, cert_sha256)``.
    """
    cert_path = Path(path)
    if not cert_path.is_file():
        raise ValueError(f"Certificate file not found: {cert_path}")

    file_bytes = cert_path.read_bytes()
    if not file_bytes:
        raise ValueError(f"Certificate file is empty: {cert_path}")
    cert_sha256 = hashlib.sha256(file_bytes).hexdigest()

    name_lower = cert_path.name.lower()
    if name_lower.endswith(".json"):
        q_list, embedded_d = _parse_json_certificate(file_bytes, cert_path)
        return q_list, embedded_d, cert_sha256

    if name_lower.endswith(".i64le.gz") or name_lower.endswith(".gz"):
        try:
            raw_bytes = gzip.decompress(file_bytes)
        except (OSError, EOFError, ValueError) as exc:
            raise ValueError(f"Corrupt gzip certificate {cert_path}: {exc}") from exc
    elif name_lower.endswith(".i64le") or name_lower.endswith(".bin"):
        raw_bytes = file_bytes
    else:
        raise ValueError(
            f"Unsupported certificate extension for {cert_path}; expected .i64le.gz, .i64le, or .json"
        )

    if not raw_bytes:
        raise ValueError(f"Decompressed certificate payload is empty: {cert_path}")
    if len(raw_bytes) % 8 != 0:
        raise ValueError(
            f"Certificate byte length {len(raw_bytes)} is not a multiple of 8: {cert_path}"
        )

    count = len(raw_bytes) // 8
    q_list = list(struct.unpack(f"<{count}q", raw_bytes))
    return q_list, None, cert_sha256


def _select_ntt_primes(max_conv_val: int, transform_size: int) -> list[tuple[int, int]]:
    if transform_size > _MAX_TRANSFORM_SIZE:
        raise ValueError(
            f"Transform size {transform_size} exceeds 2^{_MAX_TRANSFORM_LOG2} limit for 30-bit primes"
        )
    selected: list[tuple[int, int]] = []
    prod = 1
    for prime, root in _NTT_PRIMES_30BIT:
        selected.append((prime, root))
        prod *= prime
        if prod > max_conv_val:
            return selected
    raise ValueError(
        f"Max convolution bound {max_conv_val} exceeds combined 8-prime CRT capacity {prod}"
    )


def _stockham_ntt_mod(vec: np.ndarray, prime: int, prim_root: int, inverse: bool) -> np.ndarray:
    """Vectorized in-order Stockham radix-2 integer NTT modulo ``prime`` (< 2^30)."""
    size = int(vec.shape[0])
    log2_size = size.bit_length() - 1
    if (1 << log2_size) != size or log2_size > _MAX_TRANSFORM_LOG2:
        raise ValueError(f"Invalid Stockham NTT size: {size}")

    w_len = pow(prim_root, (prime - 1) // size, prime)
    if inverse:
        w_len = pow(w_len, prime - 2, prime)

    # Precompute stage root ratios w_{2^(s+1)} = w_size^(size // 2^(s+1))
    stage_roots = [0] * log2_size
    cur_root = w_len
    for stage in range(log2_size - 1, -1, -1):
        stage_roots[stage] = cur_root
        cur_root = (cur_root * cur_root) % prime

    cur = np.array(vec, dtype=np.int64, copy=True)
    twiddles = np.array([1], dtype=np.int64)

    for stage in range(log2_size):
        q_s = 1 << stage
        r_s = size >> (stage + 1)
        if stage > 0:
            next_tw = np.empty(q_s, dtype=np.int64)
            step_root = stage_roots[stage]
            next_tw[0::2] = twiddles
            next_tw[1::2] = (twiddles * step_root) % prime
            twiddles = next_tw

        reshaped = cur.reshape((2, r_s, q_s))
        u = reshaped[0]
        v = (reshaped[1] * twiddles) % prime

        nxt = np.empty((r_s, 2, q_s), dtype=np.int64)
        nxt[:, 0, :] = (u + v) % prime
        nxt[:, 1, :] = (u - v) % prime
        cur = nxt.reshape(size)

    if inverse:
        inv_size = pow(size, prime - 2, prime)
        cur = (cur * inv_size) % prime
    return cur


def _convolve_mod_prime(
    q_arr: np.ndarray,
    r_arr: np.ndarray,
    transform_size: int,
    out_len: int,
    prime: int,
    prim_root: int,
) -> np.ndarray:
    a_buf = np.zeros(transform_size, dtype=np.int64)
    b_buf = np.zeros(transform_size, dtype=np.int64)
    a_buf[: q_arr.shape[0]] = q_arr % prime
    b_buf[: r_arr.shape[0]] = r_arr % prime

    fa = _stockham_ntt_mod(a_buf, prime, prim_root, inverse=False)
    fb = _stockham_ntt_mod(b_buf, prime, prim_root, inverse=False)
    fc = (fa * fb) % prime
    conv = _stockham_ntt_mod(fc, prime, prim_root, inverse=True)
    return conv[:out_len]


def _garner_digits_and_argmax(
    residues: list[np.ndarray],
    primes: list[int],
) -> tuple[list[np.ndarray], np.ndarray]:
    """Compute Garner mixed-radix digits and all argmax indices via lexicographic scan."""
    k_primes = len(primes)
    digits: list[np.ndarray] = []
    for i in range(k_primes):
        p_i = primes[i]
        d_i = residues[i].copy()
        for j in range(i):
            inv_pj = pow(primes[j], p_i - 2, p_i)
            d_i = ((d_i - digits[j]) * inv_pj) % p_i
        digits.append(d_i)

    out_len = int(residues[0].shape[0])
    cand_idx = np.arange(out_len, dtype=np.int64)
    for i in range(k_primes - 1, -1, -1):
        vals = digits[i][cand_idx]
        max_digit = vals.max()
        cand_idx = cand_idx[vals == max_digit]

    return digits, cand_idx


def _reconstruct_garner_int(digits: list[np.ndarray], primes: list[int], idx: int) -> int:
    val = 0
    for i in range(len(primes) - 1, -1, -1):
        val = val * primes[i] + int(digits[i][idx])
    return val


def _direct_convolution_at_knot(q_list: list[int], r_list: list[int], n_bins: int, m: int) -> int:
    j_lo = max(0, m - n_bins + 1)
    j_hi = min(n_bins, m + 1)
    total = 0
    for j in range(j_lo, j_hi):
        total += q_list[j] * r_list[m - j]
    return total


def evaluate_1b_exact(q: Sequence[int], D: int, ndigits: int = 18) -> dict[str, Any]:
    """Verify and evaluate a step-function 1b certificate using exact integer arithmetic."""
    _require_strict_int(D, "D")
    _require_strict_int(ndigits, "ndigits")
    if D <= 0:
        raise ValueError(f"Scale D must be positive, got {D}")
    if ndigits < 1:
        raise ValueError(f"ndigits must be >= 1, got {ndigits}")

    if isinstance(q, np.ndarray):
        if q.ndim != 1 or not np.issubdtype(q.dtype, np.integer):
            raise ValueError(f"q ndarray must be 1D integer array, got shape={q.shape} dtype={q.dtype}")
        q_list = q.tolist()
    else:
        q_list = [_require_strict_int(val, f"q[{idx}]") for idx, val in enumerate(q)]

    n_bins = len(q_list)
    if n_bins < 2 or n_bins % 2 != 0:
        raise ValueError(f"Number of bins N must be an even integer >= 2, got {n_bins}")

    # Strict range check [0, D] before building NumPy arrays.
    for idx, val in enumerate(q_list):
        if val < 0 or val > D:
            raise ValueError(f"q[{idx}] = {val} out of valid range [0, {D}]")

    # Exact mass check in Python arbitrary-precision int (avoids int64 overflow!).
    expected_mass = (n_bins // 2) * D
    actual_mass = sum(q_list)
    if actual_mass != expected_mass:
        raise ValueError(
            f"Mass constraint violated: sum(q)={actual_mass} != (N//2)*D={expected_mass}"
        )

    out_len = 2 * n_bins - 1
    transform_size = 1 << (out_len - 1).bit_length()
    max_conv_val = expected_mass * D  # (N // 2) * D^2
    selected = _select_ntt_primes(max_conv_val, transform_size)
    primes = [p for p, _ in selected]

    # Pre-split q and r = D - q[::-1] modulo each prime; note D can exceed int64.
    r_list = [D - q_list[n_bins - 1 - k] for k in range(n_bins)]
    residues: list[np.ndarray] = []
    for prime, root in selected:
        q_mod = np.array([val % prime for val in q_list], dtype=np.int64)
        r_mod = np.array([val % prime for val in r_list], dtype=np.int64)
        residues.append(_convolve_mod_prime(q_mod, r_mod, transform_size, out_len, prime, root))

    digits, max_indices = _garner_digits_and_argmax(residues, primes)
    k_star = int(max_indices[0])
    c_star = _reconstruct_garner_int(digits, primes, k_star)

    # Direct O(N) Python arbitrary-precision int verification at deciding knot & ties.
    direct_knot_verified = True
    for tie_idx in max_indices.tolist():
        tie_m = int(tie_idx)
        if _reconstruct_garner_int(digits, primes, tie_m) != c_star:
            direct_knot_verified = False
            break
        if _direct_convolution_at_knot(q_list, r_list, n_bins, tie_m) != c_star:
            direct_knot_verified = False
            break

    # Cross-verify continuous shift formula s = (N - 1) - k_star directly on q_list.
    shift_s = (n_bins - 1) - k_star
    j_shift_lo = max(0, -shift_s)
    j_shift_hi = min(n_bins, n_bins - shift_s)
    shift_sum = 0
    for j in range(j_shift_lo, j_shift_hi):
        shift_sum += q_list[j] * (D - q_list[j + shift_s])
    if shift_sum != c_star:
        direct_knot_verified = False

    # Direct O(N) verification at neighbor knots (k_star - 1, k_star + 1) and center (N - 1).
    neighbor_knots_verified = True
    check_knots = [n_bins - 1]
    if k_star > 0:
        check_knots.append(k_star - 1)
    if k_star < out_len - 1:
        check_knots.append(k_star + 1)
    for m_check in check_knots:
        crt_val = _reconstruct_garner_int(digits, primes, m_check)
        dir_val = _direct_convolution_at_knot(q_list, r_list, n_bins, m_check)
        if crt_val != dir_val or dir_val > c_star:
            neighbor_knots_verified = False
            break

    if not direct_knot_verified or not neighbor_knots_verified:
        raise RuntimeError(
            f"Internal verification mismatch: direct={direct_knot_verified}, "
            f"neighbor={neighbor_knots_verified} at k_star={k_star}"
        )

    unreduced_den = (n_bins // 2) * D * D
    exact_fraction = Fraction(c_star, unreduced_den)
    ceil_decimal = format_ceil_decimal(exact_fraction.numerator, exact_fraction.denominator, ndigits)
    ceil_18 = (
        ceil_decimal
        if ndigits == 18
        else format_ceil_decimal(exact_fraction.numerator, exact_fraction.denominator, 18)
    )

    return {
        "status": "PASS",
        "problem_id": "1b",
        "N": n_bins,
        "D": D,
        "exact_fraction": exact_fraction,
        "exact_num": exact_fraction.numerator,
        "exact_den": exact_fraction.denominator,
        "unreduced_num": c_star,
        "unreduced_den": unreduced_den,
        "ceil_decimal": ceil_decimal,
        "exact_bound_ceil_18": ceil_18,
        "deciding_knot": k_star,
        "shift_s": shift_s,
        "num_ties": int(len(max_indices)),
        "num_primes_used": len(primes),
        "direct_knot_verified": direct_knot_verified,
        "neighbor_knots_verified": neighbor_knots_verified,
    }


def evaluate_1b_certificate(
    cert_path: Path | str,
    D: int | None = 10**16,
    ndigits: int = 18,
    target: str | None = None,
) -> dict[str, Any]:
    """Load and independently evaluate a 1b certificate file."""
    t0 = time.perf_counter()
    resolved_path = Path(cert_path)
    q_list, embedded_d, cert_sha256 = load_1b_certificate(resolved_path)

    effective_d = D
    if effective_d is None:
        if embedded_d is None:
            raise ValueError(f"No scale D provided and none embedded in {resolved_path}")
        effective_d = embedded_d
    elif embedded_d is not None and embedded_d != effective_d:
        raise ValueError(
            f"Scale mismatch for {resolved_path}: embedded D={embedded_d} != requested D={effective_d}"
        )

    res = evaluate_1b_exact(q_list, effective_d, ndigits=ndigits)
    elapsed = time.perf_counter() - t0

    beats_target: bool | None = None
    if target is not None:
        target_frac = Fraction(target)
        beats_target = res["exact_fraction"] < target_frac
        if not beats_target:
            res["status"] = "FAIL"

    res["cert_file"] = str(resolved_path)
    res["cert_sha256"] = cert_sha256
    res["runtime_sec"] = round(elapsed, 6)
    res["target"] = target
    res["beats_target"] = beats_target
    return res


def _build_json_payload(res: dict[str, Any]) -> dict[str, Any]:
    return {
        "status": res["status"],
        "problem_id": res["problem_id"],
        "cert_file": res["cert_file"],
        "cert_sha256": res["cert_sha256"],
        "N": res["N"],
        "D": str(res["D"]),
        "exact_num": str(res["exact_num"]),
        "exact_den": str(res["exact_den"]),
        "unreduced_num": str(res["unreduced_num"]),
        "unreduced_den": str(res["unreduced_den"]),
        "ceil_decimal": res["ceil_decimal"],
        "exact_bound_ceil_18": res["exact_bound_ceil_18"],
        "deciding_knot": res["deciding_knot"],
        "shift_s": res["shift_s"],
        "num_ties": res["num_ties"],
        "num_primes_used": res["num_primes_used"],
        "direct_knot_verified": res["direct_knot_verified"],
        "neighbor_knots_verified": res["neighbor_knots_verified"],
        "target": res["target"],
        "beats_target": res["beats_target"],
        "runtime_sec": res["runtime_sec"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent zero-float exact rational evaluator for teorth problem 1b."
    )
    parser.add_argument("cert_path", help="Path to .i64le.gz, .i64le, or .json certificate")
    parser.add_argument(
        "--D",
        type=int,
        default=10**16,
        help="Integer scale D (default: 10000000000000000)",
    )
    parser.add_argument(
        "--ndigits",
        type=int,
        default=18,
        help="Decimal places for ceiling bound output (default: 18)",
    )
    parser.add_argument(
        "--target",
        type=str,
        default=None,
        help="Optional target upper bound (rational/decimal string) that certificate must strictly beat",
    )
    parser.add_argument(
        "--format",
        choices=("json", "text"),
        default="json",
        help="Output format (default: json)",
    )
    args = parser.parse_args(argv)

    try:
        res = evaluate_1b_certificate(
            args.cert_path,
            D=args.D,
            ndigits=args.ndigits,
            target=args.target,
        )
    except Exception as exc:
        if args.format == "json":
            print(json.dumps({"status": "FAIL", "error": str(exc)}, indent=2))
        else:
            print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    if args.format == "json":
        print(json.dumps(_build_json_payload(res), indent=2))
    else:
        print(
            f"STATUS={res['status']} N={res['N']} D={res['D']} "
            f"exact={res['exact_num']}/{res['exact_den']} "
            f"ceil18={res['exact_bound_ceil_18']} "
            f"knot={res['deciding_knot']} shift_s={res['shift_s']} "
            f"primes={res['num_primes_used']} "
            f"direct={res['direct_knot_verified']} neighbors={res['neighbor_knots_verified']} "
            f"runtime={res['runtime_sec']}s"
        )

    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
