"""Enumerate the W39 cofactor rows and the three coefficient models exactly."""
from collections import defaultdict
from math import isqrt


def coefficients(limit):
    mu = [1] * (limit + 1)
    liouville = [1] * (limit + 1)
    prime = bytearray([1]) * (limit + 1)
    for p in range(2, limit + 1):
        if not prime[p]:
            continue
        for m in range(p, limit + 1, p):
            if m > p:
                prime[m] = 0
            mu[m] *= -1
        for m in range(p * p, limit + 1, p * p):
            mu[m] = 0
        power = p
        while power <= limit:
            for m in range(power, limit + 1, power):
                liouville[m] *= -1
            power *= p
    return mu, [1 + s for s in liouville], [1 - s for s in liouville]


def singleton_tests():
    for p, k in ((17, 2), (101, 4), (1009, 10), (10007, 22)):
        assert all(p % f for f in range(2, isqrt(p) + 1))
        n = 5 * k * p
        triples = []
        for x in range(p, 2 * p - 1):
            y, z = (n - 2 * k * x) // k, (n - 3 * k * x) // k
            if all(2*p-1 < t <= 4*p-2 for t in (y, z)):
                triples.append((x, y, z))
        assert triples == [(p, 3*p, 2*p)]
        values = [f[3*p] * f[2*p] for f in coefficients(3*p)]
        assert values == [1, 4, 0]
        print('singleton', n, p, k, p - 1, len(triples), values)


def box_test(n, d1, d2, cut):
    k1_max, k2_max = n // d1, n // d2
    models = coefficients(2 * d2)
    rows = defaultdict(list)
    for x in range(d1 + 1, 2 * d1 + 1):
        hits = []
        for a in range(1, k1_max + 1):
            remainder = n - a * x
            if remainder <= d2:
                break
            for b in range(1, k2_max + 1):
                y, r = divmod(remainder, b)
                if r == 0 and d2 < y <= 2 * d2:
                    hits.append((a, b, y))
        for a, b, y in hits:
            for c, e, z in hits:
                if a != c:
                    rows[a, c, b, e].append((y, z))
    short = [v for v in rows.values() if len(v) <= cut]
    pairs = [pair for row in short for pair in row]
    count_bound = cut * k1_max * (k1_max - 1) * k2_max**2
    assert len(pairs) <= count_bound
    signed = [sum(f[y]*f[z] for y, z in pairs) for f in models]
    assert all(abs(s) <= m * len(pairs) for s, m in zip(signed, (1, 4, 4)))
    print('box', n, d1, d2, cut, len(rows), len(short), len(pairs), signed, count_bound)


if __name__ == '__main__':
    singleton_tests()
    for target, left, right in ((2020, 100, 201), (12000, 500, 700), (50450, 1008, 2017)):
        box_test(target, left, right, 3)
