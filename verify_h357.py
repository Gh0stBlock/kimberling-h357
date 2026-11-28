#!/usr/bin/env python3
"""Exact independent checker for Fibonacci Quarterly Advanced Problem H-357.

Uses exact integer arithmetic only (no floating-point rounding) to:
1. Verify the exact sorted order of {k * phi} for 1 <= k <= 1051 via two
   independent integer methods (integer square roots and the convergent
   2584/1597 = F_18/F_17) and check that both orders match identically.
2. Reproduce the six sums in Kimberling's published example at N = 662.
3. Exhaustively verify every unordered complementary-rank pair for
   1 <= N <= 1050 (276,150 pairs), confirming each sum is a sum of two
   positive Fibonacci numbers (hence also allowing F_0 = 0).
4. Enumerate all failing unordered complementary-rank pairs at N = 1051
   (4 out of 526 pairs, all summing to 1453) and confirm 1453 is not a sum
   of two Fibonacci numbers even with F_0 = 0 and repetition allowed.
"""

from __future__ import annotations

from functools import cmp_to_key
import math


N_TARGET = 1051


def floor_phi(k: int) -> int:
    """Exact floor(k * phi) = floor((k + isqrt(5 * k^2)) / 2) for k >= 1."""
    s = math.isqrt(5 * k * k)
    assert s * s <= 5 * k * k < (s + 1) * (s + 1)
    h = (k + s) // 2
    # Direct strict bracket: h < k * (1 + sqrt(5)) / 2 < h + 1
    lo = 2 * h - k
    hi = 2 * h + 2 - k
    assert (lo <= 0 or lo * lo < 5 * k * k) and hi > 0 and 5 * k * k < hi * hi
    return h


def exact_order_isqrt(n_max: int) -> list[int]:
    """Sort 1..n_max by {k * phi} using exact integer square-root comparisons."""
    floors = [0] + [floor_phi(k) for k in range(1, n_max + 1)]

    def cmp_frac(a: int, b: int) -> int:
        if a == b:
            return 0
        if a < b:
            return -1 if floors[b] - floors[a] <= floors[b - a] else 1
        return -1 if floors[a - b] < floors[a] - floors[b] else 1

    ordered = sorted(range(1, n_max + 1), key=cmp_to_key(cmp_frac))
    for i in range(len(ordered) - 1):
        assert cmp_frac(ordered[i], ordered[i + 1]) == -1
    return ordered


def exact_order_convergent(n_max: int) -> list[int]:
    """Sort 1..n_max by (2584 * k) mod 1597, provably exact for n_max < 1597."""
    p, q = 2584, 1597  # F_18 / F_17
    assert math.gcd(p, q) == 1
    # Verify 0 < phi - p/q < 1 / (q * (2*p - q)):
    # 5*q^2 - (2*p - q)^2 = 4 > 0 implies q*sqrt(5) > 2*p - q, and
    # phi - p/q = 2 / (q * (q*sqrt(5) + 2*p - q)) < 1 / (q * (2*p - q)).
    t = 2 * p - q
    assert 5 * q * q - t * t == 4
    assert n_max < q and n_max < t
    return sorted(range(1, n_max + 1), key=lambda k: (p * k) % q)


def fibonacci_up_to(limit: int) -> list[int]:
    """Return Fibonacci numbers F_0, F_1, ... including the first value > limit."""
    fibs = [0, 1]
    while fibs[-1] <= limit:
        fibs.append(fibs[-1] + fibs[-2])
    return fibs


def main() -> None:
    order_isqrt = exact_order_isqrt(N_TARGET)
    order_conv = exact_order_convergent(N_TARGET)
    assert order_isqrt == order_conv, "Exact ordering methods disagreed"
    ordered = order_isqrt

    fibs = fibonacci_up_to(2 * N_TARGET)
    fibs_pos = fibs[1:]  # F_1 = 1, F_2 = 1, F_3 = 2, ...
    sums_nonneg = {a + b for a in fibs for b in fibs}
    sums_pos = {a + b for a in fibs_pos for b in fibs_pos}

    # Check Kimberling's published N = 662 example (six distinct sums on p. 237).
    arr_662 = [k for k in ordered if k <= 662]
    sums_662 = sorted({arr_662[i] + arr_662[661 - i] for i in range(662)})
    assert sums_662 == [144, 377, 521, 754, 987, 1131]

    # Exhaustive check for 1 <= N <= 1050.
    checked_pairs_1050 = 0
    for n in range(1, N_TARGET):
        arr = [k for k in ordered if k <= n]
        pair_count = (n + 1) // 2
        checked_pairs_1050 += pair_count
        for i in range(pair_count):
            total = arr[i] + arr[n - 1 - i]
            assert total in sums_pos, f"Unexpected failure at N={n}, rank {i + 1}: {total}"

    assert checked_pairs_1050 == 276_150

    # Check N = 1050 transition pair at rank 471 (mirror rank 580).
    arr_1050 = [k for k in ordered if k <= 1050]
    assert (arr_1050[470], arr_1050[579]) == (402, 441)
    assert 402 + 441 == 843 == 233 + 610

    # Exhaustive check at N = 1051.
    pairs_1051 = (N_TARGET + 1) // 2
    assert pairs_1051 == 526
    failures = []
    for i in range(pairs_1051):
        r1, r2 = i + 1, N_TARGET - i
        a, b = ordered[i], ordered[N_TARGET - 1 - i]
        total = a + b
        if total not in sums_nonneg:
            failures.append((r1, r2, a, b, total))
        else:
            assert total in sums_pos

    expected_failures = [
        (471, 581, 402, 1051, 1453),
        (472, 580, 1012, 441, 1453),
        (485, 567, 436, 1017, 1453),
        (486, 566, 1046, 407, 1453),
    ]
    assert failures == expected_failures, f"Unexpected failures: {failures}"
    assert 1453 not in sums_nonneg

    # Verify nearest-Fibonacci exclusion for 1453.
    assert 2 * 610 == 1220 < 1453
    assert 1453 - 987 == 466 and 377 < 466 < 610
    assert 1597 in fibs and 1597 > 1453

    print("Exact ordering (isqrt vs convergent 2584/1597): MATCH on 1..1051")
    print("Kimberling N=662 example (6 distinct sums): PASS")
    print(f"Exhaustive N=1..1050: PASS ({checked_pairs_1050:,} unordered pairs, positive Fibs)")
    print("N=1050 rank pair (471, 580): 402 + 441 = 843 = 233 + 610 (all 525 pairs pass)")
    print(f"N=1051: FIRST FAILURE ({len(failures)} of {pairs_1051} unordered pairs fail; all sum to 1453):")
    for r1, r2, a, b, total in failures:
        print(f"  ranks ({r1}, {r2}) -> indices ({a}, {b}), sum = {total}")
    print("1453 sum-of-two-Fibonacci check (including F_0 = 0 and repetition): IMPOSSIBLE")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so the verification checks are enabled.")
    main()
