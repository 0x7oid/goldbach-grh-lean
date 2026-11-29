"""Match opposite Möbius signs at fixed physical rows with prime denominators."""

from argparse import ArgumentParser
from collections import defaultdict, deque
from math import gcd, isqrt, log
import json

from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot


def least_factors(limit):
    values = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if values[p] == p:
            for k in range(p*p, limit + 1, p):
                if values[k] == k:
                    values[k] = p
    return values


def switch_factors(a, limit, least):
    """Prime and two-distinct-prime divisors of a squarefree input."""
    primes = []
    rest = a
    while rest > 1:
        p = least[rest]
        if p > limit:
            break
        primes.append(p)
        rest //= p
    yield from ((p, 1) for p in primes)
    for i, p in enumerate(primes):
        for q in primes[i+1:]:
            if p*q > limit:
                break
            yield p*q, 2


def certified_matching(edges):
    """Augment to maximum cardinality and check an equal-sized vertex cover."""
    left, right = {}, {}
    while True:
        queue = deque(u for u in edges if u not in left)
        parent_l = {u: None for u in queue}
        parent_r = {}
        end = None
        while queue and end is None:
            u = queue.popleft()
            for v in edges[u]:
                if v in parent_r or left.get(u) == v:
                    continue
                parent_r[v] = u
                if v not in right:
                    end = v
                    break
                y = right[v]
                if y not in parent_l:
                    parent_l[y] = v
                    queue.append(y)
        if end is None:
            cover_l = set(edges) - parent_l.keys()
            cover_r = parent_r.keys()
            assert len(cover_l) + len(cover_r) == len(left)
            assert all(u in cover_l or v in cover_r for u in edges for v in edges[u])
            return left
        v = end
        while v is not None:
            u = parent_r[v]
            left[u], right[v] = v, u
            v = parent_l[u]


def experiment(n, limits):
    if n < 512 or n % 2 or not limits or min(limits) < 2:
        raise ValueError('expected a positive list of cutoffs and an even target >=512')
    M = iroot(n**3, 5)
    X = n//(4*M)
    least = least_factors(2*M)
    mu, plus, minus = coefficients(2*M)
    denom = [p for p in range((9*M+4)//5, 2*M) if least[p] == p and n%p]
    logarithm = log(M)
    distance = int(M / logarithm)
    summaries = [dict(pairs=0, mass=0., saved=0., rough=0., isolation=0.) for _ in limits]
    total = oracle_mass = unrestricted = prime_mass = signed_energy = transport_energy = 0.
    sf_points = covered_rows = 0
    control_energy = [0., 0.]
    factor_cache = {}
    for r in range((X+1)//2, X+1):
        points = {}
        for p in denom:
            a = M + (n*pow(r, -1, p)-M)%p
            if a < 2*M and mu[a]:
                assert a not in points and 0 < n-r*a < M*M
                points[a] = p
        if not points:
            continue
        covered_rows += 1
        sf_points += len(points)
        mass = {a:log(a)*log(p) for a,p in points.items()}
        plus_mass = sum(mass[a] for a in points if mu[a] > 0)
        minus_mass = sum(mass[a] for a in points if mu[a] < 0)
        total += plus_mass + minus_mass
        prime_mass += sum(mass[a] for a in points if least[a] == a)
        oracle_mass += 2*min(plus_mass, minus_mass)
        signed_energy += (plus_mass-minus_mass)**2
        # The residual signed measure tested against all denominator thresholds.
        partial = area = 0.
        previous = (9*M+4)//5
        for a, p in sorted(points.items(), key=lambda e:e[1]):
            area += abs(partial)*(p-previous)/M
            previous = p
            partial += mu[a]*mass[a]
        area += abs(partial)*(2*M-previous)/M
        transport_energy += (abs(partial)+area)**2
        for idx, mask in enumerate((plus, minus)):
            control_energy[idx] += sum(mass[a]*mask[a] for a in points)**2

        pos = sorted((p,a) for a,p in points.items() if mu[a]>0)
        neg = sorted((p,a) for a,p in points.items() if mu[a]<0)
        i = j = 0
        while i<len(pos) and j<len(neg):
            p,a = pos[i]
            q,b = neg[j]
            if p+distance < q:
                i += 1
            elif q+distance < p:
                j += 1
            else:
                unrestricted += mass[a]+mass[b]
                i += 1
                j += 1

        buckets = defaultdict(lambda: ([], []))
        for a in points:
            if a not in factor_cache:
                factor_cache[a] = list(switch_factors(a, max(limits), least))
            for u, omega in factor_cache[a]:
                buckets[a//u][omega-1].append((u,a))
        adj = [defaultdict(set) for _ in limits]
        for k, (primes, semis) in buckets.items():
            for u,a in primes:
                for v,b in semis:
                    if abs(points[a]-points[b]) > distance:
                        continue
                    assert mu[a] == -mu[b] and gcd(k,u*v) == 1
                    y,z = (a,b) if mu[a]>0 else (b,a)
                    for K, edges in zip(limits, adj):
                        if max(u,v) <= K:
                            edges[y].add(z)
        for K, edges, stats in zip(limits, adj, summaries):
            matched = certified_matching(edges)
            incident = set(edges).union(*(set(vs) for vs in edges.values()))
            stats['isolation'] += sum(mass[a] for a in points if a not in incident)
            stats['rough'] += sum(mass[a] for a in points if least[a]>K)
            for a,b in matched.items():
                assert b in edges[a] and plus[a]*plus[b] == minus[a]*minus[b] == 0
                stats['mass'] += mass[a]+mass[b]
                stats['saved'] += 2*min(mass[a], mass[b])
            stats['pairs'] += len(matched)
    scale = M*M*(X-((X+1)//2)+1)
    return dict(n=n,M=M,X=X,squarefree_points=sf_points,occupied_rows=covered_rows,
                oracle_cancellable=oracle_mass/total, unrestricted_close_covered=unrestricted/total,
                prime_mass_share=prime_mass/total,energy=signed_energy/scale,
                transport_energy=transport_energy/scale,control_energy=[e/scale for e in control_energy],
                switches=[dict(K=K,pairs=s['pairs'],covered=s['mass']/total,saved=s['saved']/total,
                               isolated=s['isolation']/total,rough=s['rough']/total) for K,s in zip(limits,summaries)])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--limits', nargs='+', type=int, default=[16,64,256,1024])
    parser.add_argument('targets', nargs='*', type=int, default=[2**20,2**22,2**24,2**26,2**28,300300000])
    args = parser.parse_args()
    for target in args.targets:
        print(json.dumps(experiment(target,args.limits)),flush=True)
