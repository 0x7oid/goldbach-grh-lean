"""Pair 5k and 6k at the same physical residue with two prime denominators."""
from math import cos, gcd, isqrt, log, pi, sin
import json
import sys

from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot


def experiment(n):
    if n < 512 or n % 2:
        raise ValueError("expected an even target of at least 512")
    M = iroot(n**3, 5)
    X, H = n//(4*M), iroot(n**4, 5)
    det_limit, gcd_limit = iroot(n**3, 10), iroot(n, 10)
    mu, plus, minus = coefficients(2*M)
    sieve = bytearray([1]) * (2*M)
    for p in range(2, isqrt(2*M - 1) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    primes = [p for p in range((9*M+4)//5, 2*M) if sieve[p] and n % p]
    count = near = hits = tested = tested_legs = 0
    mass = residual = max_harmonic = 0.0
    control_mass = [0.0, 0.0]
    control_residual = [0.0, 0.0]
    absolute_row = 0.0
    for r in range(max(1, (X+1)//2), X+1):
        partners = {}
        for p in primes:
            a = M + (n*pow(r, -1, p) - M) % p
            if a < 2*M:
                assert 0 < n-a*r < M*M and (n-a*r) % p == 0
                assert a not in partners
                partners[a] = p
                if mu[a]:
                    hits += 1
                    absolute_row += log(a)*log(p)
        for a, p in partners.items():
            k, rem = divmod(a, 5)
            if rem or gcd(k, 30) != 1 or not mu[k] or 6*k not in partners:
                continue
            q = partners[6*k]
            assert p != q and 6*(n-5*k*r) - 5*(n-6*k*r) == n
            assert mu[a] == -mu[6*k] and mu[p] == mu[q] == -1
            count += 1
            near += abs(p-q)*log(M) <= M
            left, right = log(a)*log(p), log(6*k)*log(q)
            mass += left + right
            residual += abs(left - right)
            for i, mask in enumerate((plus, minus)):
                u, v = mask[a]*left, mask[6*k]*right
                assert (u == 0) != (v == 0)
                control_mass[i] += u + v
                control_residual[i] += abs(u + v)
            # Sample genuine opposite legs of each sign after all the row cuts.
            chosen = set()
            for c, d in partners.items():
                if d in (p, q) or mu[c] == 0 or mu[c] in chosen:
                    continue
                if any(abs(e*d - b*c) <= det_limit or gcd(e*d, b*c) > gcd_limit
                       for e, b in ((a, p), (6*k, q))):
                    continue
                for e, b in ((a, p), (6*k, q)):
                    rb, rd = n*pow(e, -1, b) % b, n*pow(c, -1, d) % d
                    assert rb + b*((rd-rb)*pow(b, -1, d) % d) == r
                chosen.add(mu[c])
                tested_legs += 1
                for h in {H//2 + 1, (3*H)//4, H}:
                    values = []
                    for b, weight in ((p, left), (q, right)):
                        angle = pi*h/(b*d)
                        direction = (2*r-X-1)*angle
                        values.append(weight*complex(cos(direction), sin(direction)) *
                                      sin(X*angle)/(b*d*sin(angle)))
                    fraction = abs(values[0]-values[1]) / (abs(values[0])+abs(values[1]))
                    max_harmonic = max(max_harmonic, fraction)
                    tested += 1
                if len(chosen) == 2:
                    break
    assert control_mass == control_residual
    return dict(n=n, M=M, X=X, squarefree_hits=hits, switch_pairs=count, close_pairs=near,
                share_of_absolute_prime_row=mass/absolute_row if absolute_row else None,
                retained_row=residual/mass if mass else None, sampled_opposite_legs=tested_legs,
                sampled_harmonics=tested,
                largest_retained_harmonic=max_harmonic if tested else None,
                retained_controls=[v/u if u else None for u,v in zip(control_mass, control_residual)])


if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or (2**20, 2**22, 2**24, 2**26, 2**28, 300_300_000)):
        print(json.dumps(experiment(n)), flush=True)
