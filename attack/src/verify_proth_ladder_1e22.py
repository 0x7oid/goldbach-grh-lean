#!/usr/bin/env python3
"""Independent generator and verifier for the 2,501-rung Proth prime ladder
bridging B = 4 * 10^18 to N0 = 10^22.

Every rung has the form p_i = k_i * 2^40 + 1 with 0 < k_i < 2^40 and an
explicit Proth witness a_i such that a_i^(k_i * 2^39) == p_i - 1 (mod p_i).
By Proth's theorem, every such p_i is strictly prime (and odd).
"""

import time

B = 4 * 10**18
S = B - 4
N0 = 10**22
M_EXP = 40
TWO_M = 1 << M_EXP
TWO_M1 = 1 << (M_EXP - 1)

K0 = 3_637_000
K_STEP = 3_637_500
N_RUNGS = 2501  # i = 0 .. 2500

SMALL_PRIMES = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
WITNESS_CANDIDATES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]


def find_proth_rung(k_base: int, max_delta: int = 477):
    for delta in range(max_delta + 1):
        k = k_base + delta
        p = k * TWO_M + 1
        # Fast trial division by small odd primes before modular exponentiation
        if any(p % q == 0 for q in SMALL_PRIMES):
            continue
        exp = k * TWO_M1
        # First check base 2 or 3 for Fermat/Proth composite elimination
        for a in WITNESS_CANDIDATES:
            r = pow(a, exp, p)
            if r == p - 1:
                return delta, a, p
            if r != 1:
                # Since r^2 != 1 or r != ±1, p cannot be prime (by Euler's criterion)
                break
    raise RuntimeError(f"No Proth prime found within delta <= {max_delta} of k_base={k_base}")


def main():
    t0 = time.perf_counter()
    rungs = []
    max_delta = 0
    max_a = 0
    max_gap = 0
    prev_p = None

    for i in range(N_RUNGS):
        k_base = K0 + i * K_STEP
        delta, a, p = find_proth_rung(k_base)
        k = k_base + delta
        assert 0 < k < TWO_M, f"Proth condition failed at rung {i}: k={k}"
        assert p == k * TWO_M + 1
        assert p % 2 == 1
        assert pow(a, k * TWO_M1, p) == p - 1, f"Proth witness failed at rung {i}"
        if prev_p is not None:
            gap = p - prev_p
            assert gap > 0, f"Non-ascending rung at {i}"
            assert gap <= S, f"Gap too large at {i}: {gap} > {S}"
            if gap > max_gap:
                max_gap = gap
        prev_p = p
        max_delta = max(max_delta, delta)
        max_a = max(max_a, a)
        rungs.append((i, delta, a, p))

    p_first = rungs[0][3]
    p_last = rungs[-1][3]
    assert p_first <= S, f"First rung too large: {p_first} > {S}"
    assert p_last >= N0 - 4, f"Last rung too small: {p_last} < {N0 - 4}"

    elapsed = time.perf_counter() - t0
    print(f"VERIFIED {N_RUNGS} Proth rungs in {elapsed:.3f}s")
    print(f"  p_0      = {p_first} (<= B - 4 = {S})")
    print(f"  p_{N_RUNGS-1}   = {p_last} (>= N0 - 4 = {N0 - 4})")
    print(f"  max_gap  = {max_gap} (<= B - 4 = {S}, margin = {S - max_gap})")
    print(f"  max_delta = {max_delta} (< 478)")
    print(f"  max_a     = {max_a}")


if __name__ == "__main__":
    main()
