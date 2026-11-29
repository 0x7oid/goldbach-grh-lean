"""Test a single comparison Euler product across successive even targets."""
from itertools import combinations
from math import gcd, isqrt, log
from random import Random
import json

from check_cofactor_switch_matching import least_factors
from check_rough_quadratic_projection import jacobi


def experiment(targets, seed):
    rng = Random(seed)
    limit = max(targets)
    least = least_factors(limit)
    primes = [p for p in range(2,limit+1) if least[p] == p]
    powers = []
    for p in primes:
        k, t = 2, p*p
        while t <= limit:
            powers.append((t,p,k))
            t *= p
            k += 1
    weights = [1]*(limit+1)
    previous = 0
    output = []
    for n in targets:
        threshold = isqrt(4*n)
        assert n % 2 == 0 and 2*previous < threshold
        before = weights[:previous+1]
        masked_bases = set()
        removed_large = set()
        for t,p,k in powers:
            m = n-t
            if m < 2 or gcd(m,n) != 1 or least[m] != m:
                continue
            if m <= threshold:
                assert k == 2 and previous < p <= threshold
                masked_bases.add(p)
            else:
                removed_large.add(m)
        for p in masked_bases | removed_large:
            weights[p] = 0
        # A large prime removed for a reflected higher power cannot be in a prime pair.
        forced_partners = paired = 0
        for p in primes:
            q = n-p
            if q <= p:
                break
            if least[q] != q:
                continue
            assert q > previous and q not in removed_large
            if p <= threshold:
                weights[q] = 0
                forced_partners += 1
            else:
                weights[p] = 2*rng.randrange(2)
                weights[q] = 2-weights[p]
                paired += 1
        assert before == weights[:previous+1]
        protected = [p for p in primes if previous < p <= threshold and
                     p**3 > n and p not in masked_bases]
        preserved = sum(log(n-r*s) for r,s in combinations(protected,2)
                        if 2 <= n-r*s and least[n-r*s] == n-r*s and
                        n-r*s > threshold and weights[n-r*s] == 1)
        assert preserved > 0
        reflected = [0.]*(n+1)
        for p in primes:
            if p > n:
                break
            if n % p:
                k = p
                local = weights[p]
                while k <= n:
                    reflected[k] = local*log(p)
                    k *= p
                    local *= weights[p]
        prime_mass = semi_mass = signed = unsigned = 0.
        for m in range(2,n):
            p = least[m]
            if p**3 <= n or gcd(n,m) != 1:
                continue
            other = m//p
            if other == 1:
                coefficient = weights[p]
            else:
                assert least[other] == other
                coefficient = weights[p]*weights[other]
            mass = coefficient*reflected[n-m]
            unsigned += mass
            if other == 1:
                prime_mass += mass
                signed -= mass
            else:
                semi_mass += mass
                signed += mass
        assert prime_mass == 0 and signed == unsigned == semi_mass
        assert semi_mass+1e-8 >= preserved
        twists = []
        for d in (1,3,5,7,11,15,21,35):
            twists.append(sum((weights[p]-1)*log(p)*jacobi(p,d) for p in primes if p <= n))
        output.append(dict(n=n,pairs_oriented=paired,large_partners_zeroed=forced_partners,
                           higher_power_prime_deletions=len(removed_large),
                           higher_power_base_deletions=sorted(masked_bases),
                           prime_mass=prime_mass,semiprime_mass=semi_mass,
                           preserved_semiprime_mass=preserved,B_over_U=signed/unsigned,
                           max_sampled_prime_twist=max(map(abs,twists))))
        previous = n
    return output


if __name__ == '__main__':
    for row in experiment([240,521**2+233],17):
        print(json.dumps(row))
