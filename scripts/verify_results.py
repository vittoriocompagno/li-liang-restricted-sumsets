#!/usr/bin/env python3
"""
Standalone exact verification script for:
  "On the Li-Liang Conjecture for Critical Pairs of Restricted Sumsets in Z_p"

Checks:
  1. Theorem 3 (exact algebraic proof over ALL primes p >= 17 that every 3-AP-free
     4-element subset B subset Z_p has |2B - B| >= 12):
     - 41 normalized linear equations (5 degenerate + 36 non-degenerate, each unique to 1 pair)
     - max parallel cross-term = 8 (< 11), max |det| = 9 (< 11)
     - max nonzero scaled difference |v_i - v_j| = 27 (< 29) on all valid rational points
     - only primes p >= 11 with 3-AP-free |2B - B| <= 11 are p in {11, 13}
  2. Exhaustive verification of the cyclic interval-shift formulas in Theorem 1
     and Theorem 2 (both right and left tails) for p in {11, 13, 17, 19, 23}.
  3. Exhaustive verification of Theorem 1 (l = 3, 6 <= k <= p - 4) for p in {11, 13, 17}.
  4. Verification of the boundary duality subcase (l = 4, k = p - 7, |E| = 2)
     for p in {17, 19, 23, 31}.
"""

import math
from fractions import Fraction
from itertools import combinations


def verify_theorem3_all_primes():
    """Exact integer + rational proof of |2B - B| >= 12 for all primes p >= 17."""
    forms = [
        (0, 0, -1), (-1, 0, 0), (0, -1, 0),
        (0, 0, 2),  (-1, 0, 2), (0, -1, 2),
        (2, 0, 0),  (2, 0, -1), (2, -1, 0),
        (0, 2, 0),  (0, 2, -1), (-1, 2, 0),
    ]
    degen = {(1, 0, -1), (0, 1, -1), (1, 0, 0), (0, 1, 0), (1, -1, 0)}

    def sub(f1, f2):
        return (f1[0] - f2[0], f1[1] - f2[1], f1[2] - f2[2])

    def norm(eq):
        a, b, k = eq
        g = math.gcd(math.gcd(abs(a), abs(b)), abs(k))
        a, b, k = a // g, b // g, k // g
        for x in (a, b, k):
            if x != 0:
                if x < 0:
                    a, b, k = -a, -b, -k
                break
        return (a, b, k)

    const_diffs = set()
    eq_to_pairs = {}
    for i in range(12):
        for j in range(i + 1, 12):
            d = sub(forms[i], forms[j])
            if d[0] == 0 and d[1] == 0:
                const_diffs.add(abs(d[2]))
            else:
                eq_to_pairs.setdefault(norm(d), []).append((i, j))

    assert sorted(const_diffs) == [1, 2, 3]
    assert len(eq_to_pairs) == 41
    nondeg = sorted(set(eq_to_pairs.keys()) - degen)
    assert len(nondeg) == 36
    assert all(len(eq_to_pairs[e]) == 1 for e in nondeg), "Every non-degenerate equation must be unique to 1 pair"

    # Check parallel cross-terms among the 36 non-degenerate equations
    max_par = 0
    max_det = 0
    max_valid_diff = 0
    rational_hits = []
    prime_hits = set()
    nonpar_count = 0

    for i1 in range(len(nondeg)):
        a1, b1, k1 = nondeg[i1]
        for i2 in range(i1 + 1, len(nondeg)):
            a2, b2, k2 = nondeg[i2]
            det = a1 * b2 - a2 * b1
            if det == 0:
                m = max(abs(a1 * k2 - a2 * k1), abs(b1 * k2 - b2 * k1))
                assert m > 0
                max_par = max(max_par, m)
                continue
            nonpar_count += 1
            max_det = max(max_det, abs(det))
            Nc = (-k1) * b2 - (-k2) * b1
            Nd = a1 * (-k2) - a2 * (-k1)
            B_scaled = {0, det, Nc, Nd}
            vs = [f[0] * Nc + f[1] * Nd + f[2] * det for f in forms]
            if len(B_scaled) == 4 and not any(v in B_scaled for v in vs):
                if len(set(vs)) <= 7:
                    rational_hits.append((Fraction(Nc, det), Fraction(Nd, det), len(set(vs))))
                for fi in range(12):
                    for fj in range(fi + 1, 12):
                        max_valid_diff = max(max_valid_diff, abs(vs[fi] - vs[fj]))
            # Check all primes p in [11, 23] explicitly (all p >= 29 preserve distinctness since max_valid_diff <= 27)
            for p in [11, 13, 17, 19, 23]:
                inv = pow(det % p, p - 2, p)
                cp = (Nc * inv) % p
                dp = (Nd * inv) % p
                Bp = {0, 1, cp, dp}
                if len(Bp) < 4:
                    continue
                fvp = [(f[0] * cp + f[1] * dp + f[2]) % p for f in forms]
                if any(v in Bp for v in fvp):
                    continue
                if len(set(fvp)) <= 7:
                    prime_hits.add((p, cp, dp, len(set(fvp))))

    assert max_par == 8, f"Expected max parallel cross-term = 8, got {max_par}"
    assert max_det == 9, f"Expected max |det| = 9, got {max_det}"
    assert max_valid_diff == 27, f"Expected max |v_i - v_j| = 27, got {max_valid_diff}"
    assert rational_hits == [], f"Unexpected rational hits: {rational_hits}"
    primes_found = sorted({t[0] for t in prime_hits})
    assert primes_found == [11, 13], f"Unexpected primes with |2B-B|<=11: {primes_found}"
    print(f"[PASS] Theorem 3: 36 non-deg eqs (all multiplicity 1), {nonpar_count} non-parallel pairs,")
    print(f"       max parallel cross={max_par} (<11), max |det|={max_det} (<11), max |v_i-v_j|={max_valid_diff} (<29),")
    print(f"       only primes p>=11 with 3-AP-free |2B-B|<=11 are {primes_found} ({len(prime_hits)} affine configs).")


def verify_interval_formulas():
    """Verify exact cyclic interval shift formulas used in Theorem 1 and Theorem 2."""
    for p in [11, 13, 17, 19, 23]:
        for l in range(3, (p - 2) // 3 + 1):
            for k in range(l + 3, p + 2 - 2 * l):
                L = k - 2
                for u in range(3, p - 1 - L + 1):
                    v = u + L - 1
                    if v > p - 2:
                        continue
                    I = set(range(u, v + 1))
                    J = set(range(u, v + 2))
                    for c in range(2, (p + 1) // 2):
                        Ic = {(x + c) % p for x in I}
                        assert len(Ic - J) == L - max(0, L + 1 - c) - max(0, L + c - p)
                    for d in range(1, (p + 1) // 2):
                        Imd = {(x - d) % p for x in I}
                        assert len(Imd - J) == L - max(0, L - d) - max(0, L + 1 + d - p)
    print("[PASS] Theorem 1 & 2 exact cyclic interval-shift formulas verified for all p in {11,13,17,19,23}.")


def verify_theorem1_exhaustive_small():
    """Exhaustive check of Theorem 1 (l=3, 6 <= k <= p-4) for p in {11, 13, 17}."""
    for p in [11, 13, 17]:
        for c in range(3, (p + 1) // 2):
            B = {0, 1, c}
            forb = {p - 1, 2, (p - c) % p, (2 - c) % p}
            pool = [x for x in range(2, p) if x not in forb]
            for k in range(6, p - 3):
                for rest in combinations(pool, k - 2):
                    A = {0, 1} | set(rest)
                    rs = {(a + b) % p for a in A for b in B if a != b}
                    assert len(rs) != k + 1, f"Counterexample at p={p}, k={k}, A={sorted(A)}, B={B}"
    print("[PASS] Theorem 1 exhaustively verified (no beta_1 assumption) for l=3, 6<=k<=p-4, p in {11,13,17}.")


def verify_theorem4_boundary_case():
    """Check the finite boundary configuration of Theorem 4 Case 2 (l=4, k=p-7, |E|=2)."""
    for p in [17, 19, 23, 31]:
        for miss in [1, 2, 3]:
            B = {0, 1, 2, 3, 4} - {miss}
            for a0 in sorted(B):
                for r in [5, 6, 7, 8]:
                    v = (2 * a0 - r) % p
                    gap8 = {(v + j) % p for j in range(1, 9)}
                    if a0 not in gap8 or a0 in {(v + 1) % p, (v + 8) % p}:
                        continue
                    A = (set(range(p)) - gap8) | {a0}
                    os = {(a + b) % p for a in A for b in B}
                    rs = {(a + b) % p for a in A for b in B if a != b}
                    assert not (len(os) == p - 3 and len(rs) == p - 5)
    print("[PASS] Theorem 4 Case 2 (l=4, k=p-7, |E|=2) finite boundary verified for p in {17,19,23,31}.")


if __name__ == "__main__":
    verify_theorem3_all_primes()
    verify_interval_formulas()
    verify_theorem1_exhaustive_small()
    verify_theorem4_boundary_case()
    print("\nALL VERIFICATIONS PASSED.")
