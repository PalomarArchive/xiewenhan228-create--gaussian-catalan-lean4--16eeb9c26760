r"""
Independent Exact-Integer Audit Suite for the Generalized Signed Catalan Equation
over the Gaussian Integers Z[i] \ {0}:
    epsilon * alpha^m + delta * beta^n = 1   (m, n >= 2, epsilon, delta in {+1, -1}).

100% pure Python big-integer arithmetic (zero floating-point truncation in bounds):
  1. Verifies all 48 signed solutions ({2, 3}: 16, {2, 5}: 32) and 12 classical solutions.
  2. Exhaustively checks Box 1A ({2, p} with e = k*p - 4 >= 3 under 2^127 / 2^106).
  3. Exhaustively checks Box 1B ((2, 5, k=1): Y^5 + 1 = -pi2 * gamma2^5 for 2 <= N(Y) <= 44,275,338).
  4. Exhaustively checks Box 2 ({3, p} with 3 | beta: 9^e * N(gamma1)^p <= 21645278821^2, e <= 21).
  5. Exhaustively checks Box 3 ({p, q} odd primes 5 <= p < q <= 103 first-quadrant under 2^106).
"""

import math
import time


def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


PRIMES_5_103 = [p for p in range(5, 104) if is_prime(p)]


def gmul(a: int, b: int, c: int, d: int) -> tuple[int, int]:
    return a * c - b * d, a * d + b * c


def gpow(a: int, b: int, e: int) -> tuple[int, int]:
    re, im = 1, 0
    ca, cb = a, b
    while e > 0:
        if e & 1:
            re, im = re * ca - im * cb, re * cb + im * ca
        ca, cb = ca * ca - cb * cb, 2 * ca * cb
        e >>= 1
    return re, im


def is_perfect_power_nat(n: int, k: int) -> bool:
    if n < 2:
        return n >= 0
    lo, hi = 1, 1 << ((n.bit_length() + k - 1) // k)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    return lo ** k == n


def verify_48_signed_solutions() -> None:
    sols_23 = []
    for eps in (1, -1):
        alphas = [(3, 0), (-3, 0)] if eps == 1 else [(0, 3), (0, -3)]
        for delta in (1, -1):
            beta = (-2 * delta, 0)
            for alpha in alphas:
                sols_23.append((2, 3, eps, delta, alpha, beta))
                sols_23.append((3, 2, delta, eps, beta, alpha))
    sols_25 = []
    for eps in (1, -1):
        branches = (
            [([(1, 2), (-1, -2)], (-1, 1)), ([(1, -2), (-1, 2)], (-1, -1))]
            if eps == 1
            else [([(2, -1), (-2, 1)], (-1, 1)), ([(2, 1), (-2, -1)], (-1, -1))]
        )
        for delta in (1, -1):
            for alphas, b_base in branches:
                beta = (delta * b_base[0], delta * b_base[1])
                for alpha in alphas:
                    sols_25.append((2, 5, eps, delta, alpha, beta))
                    sols_25.append((5, 2, delta, eps, beta, alpha))
    all_sols = sols_23 + sols_25
    assert len(set(all_sols)) == 48
    classical = [s for s in all_sols if s[2] == 1 and s[3] == -1]
    assert len(classical) == 12
    for m, n, eps, delta, (ar, ai), (br, bi) in all_sols:
        am_r, am_i = gpow(ar, ai, m)
        bn_r, bn_i = gpow(br, bi, n)
        assert eps * am_r + delta * bn_r == 1
        assert eps * am_i + delta * bn_i == 0
    print("[PASS] All 48 signed solutions (and 12 classical solutions) algebraically verified.")


def build_fq2_mask_5(q: int) -> list[int]:
    pows5 = set()
    for x in range(q):
        for y in range(q):
            re, im = 1, 0
            for _ in range(5):
                re, im = (re * x - im * y) % q, (re * y + im * x) % q
            pows5.add((re, im))
    masks = [0] * q
    for b in range(q):
        m = 0
        for a in range(q):
            re, im = 1, 0
            for _ in range(5):
                re, im = (re * a - im * b) % q, (re * b + im * a) % q
            if ((4 * (re + 1)) % q, (4 * im) % q) in pows5:
                m |= 1 << a
        masks[b] = m
    return masks


def main() -> None:
    t_start = time.time()
    verify_48_signed_solutions()

    # Box 1A: {2, p} with e = k*p - 4 >= 3
    t0 = time.time()
    box1a_rows = [
        (5, 2, 6, 2408995, 37733, 194),
        (5, 3, 11, 2408995, 1179, 34),
        (5, 4, 16, 2408995, 36, 6),
        (5, 5, 21, 2408995, 1, 1),
        (7, 1, 3, 289430, 36315, 190),
        (7, 2, 10, 36178, 36, 6),
        (11, 1, 7, 795, 7, 2),
    ]
    pts_1a = 0
    for p, _k, e, max_g1, max_tau, L in box1a_rows:
        pe_r, pe_i = gpow(1, 1, e)
        for a in range(-L, L + 1):
            for b in range(-L, L + 1):
                nt = a * a + b * b
                if nt < 1 or nt > max_tau:
                    continue
                dr, di = gmul(pe_r, pe_i, a, b)
                gr, gi = 1 + dr, di
                if gr * gr + gi * gi > max_g1:
                    continue
                pts_1a += 1
                zr, zi = gpow(gr, gi, p)
                nd = (zr - 1) ** 2 + zi ** 2
                if nd % (1 << e) == 0:
                    assert not is_perfect_power_nat(nd >> e, p)
    print(f"[PASS] Box 1A ({{2, p}}, e >= 3): {pts_1a} points verified, 0 hits ({time.time() - t0:.3f}s)")

    # Box 1B: (2, 5, k=1) for 2 <= N(Y) <= 44,275,338
    t0 = time.time()
    m11 = build_fq2_mask_5(11)
    m19 = build_fq2_mask_5(19)
    m31 = build_fq2_mask_5(31)
    max_ny = 44_275_338
    surv_1b = 0
    for b in range(1, 6654, 2):
        rem = max_ny - b * b
        rmax = math.isqrt(rem)
        jmax = rmax // 2
        b11, b19, b31 = m11[b % 11], m19[b % 19], m31[b % 31]
        for ja in range(-jmax, jmax + 1):
            a = 2 * ja
            ny = a * a + b * b
            if ny < 2 or ny > max_ny:
                continue
            if not ((b11 >> (a % 11)) & 1):
                continue
            if not ((b19 >> (a % 19)) & 1):
                continue
            if not ((b31 >> (a % 31)) & 1):
                continue
            surv_1b += 1
            yr, yi = gpow(a, b, 5)
            nt = (yr + 1) ** 2 + yi ** 2
            if nt % 2 == 0:
                assert not is_perfect_power_nat(nt // 2, 5)
    print(f"[PASS] Box 1B ((2, 5), k=1): {surv_1b} F_q^2-survivors verified, 0 hits ({time.time() - t0:.3f}s)")

    # Box 2: {3, p} with 3 | beta
    t0 = time.time()
    box2_rows = [
        (5, 1, 4, 2348, 48), (5, 2, 9, 260, 16), (5, 3, 14, 28, 5), (5, 4, 19, 3, 1),
        (7, 1, 6, 136, 11), (7, 2, 13, 15, 3), (7, 3, 20, 1, 1),
        (11, 1, 10, 10, 3), (11, 2, 21, 1, 1),
        (13, 1, 12, 5, 2), (17, 1, 16, 2, 1), (19, 1, 18, 1, 1),
    ]
    pts_2 = 0
    for p, _k, e, max_g1, L in box2_rows:
        scale = 3 ** (e - 1)
        for a in range(-L, L + 1):
            for b in range(-L, L + 1):
                ng1 = a * a + b * b
                if ng1 < 1 or ng1 > max_g1 or (a % 3 == 0 and b % 3 == 0):
                    continue
                pts_2 += 1
                gr, gi = gpow(a, b, p)
                qr, qi = scale * gr, scale * gi
                q2r, q2i = gmul(qr, qi, qr, qi)
                Br, Bi = 3 * q2r + 3 * qr + 1, 3 * q2i + 3 * qi
                assert not is_perfect_power_nat(Br * Br + Bi * Bi, p)
    print(f"[PASS] Box 2 ({{3, p}}, 3 | beta): {pts_2} points verified, 0 hits ({time.time() - t0:.3f}s)")

    # Box 3: {p, q} odd primes 5 <= p < q <= 103 first-quadrant
    t0 = time.time()
    lim106 = 1 << 106
    pts_3 = 0
    for q in PRIMES_5_103:
        if q < 7:
            continue
        lo, hi = 1, int(lim106 ** (1.0 / q)) + 10
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if mid ** q < lim106:
                lo = mid
            else:
                hi = mid
        max_n = lo
        L = math.isqrt(max_n)
        sub_primes = [p for p in PRIMES_5_103 if p < q]
        for a in range(0, L + 1):
            for b in range(0, L + 1):
                na = a * a + b * b
                if na < 2 or na > max_n:
                    continue
                pts_3 += 1
                ar, ai = gpow(a, b, q)
                n_plus = (1 + ar) ** 2 + ai ** 2
                n_minus = (1 - ar) ** 2 + ai ** 2
                for p in sub_primes:
                    assert not is_perfect_power_nat(n_plus, p)
                    assert not is_perfect_power_nat(n_minus, p)
    print(f"[PASS] Box 3 ({{p, q}}, 5 <= p < q <= 103): {pts_3} points verified, 0 hits ({time.time() - t0:.3f}s)")
    print(f"ALL EXACT INTEGER AUDITS PASSED IN {time.time() - t_start:.3f}s!")


if __name__ == "__main__":
    main()
