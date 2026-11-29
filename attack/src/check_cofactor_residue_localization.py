"""Resolve the sharp signed cofactor shell by CRT distance and additive conductor."""

from argparse import ArgumentParser
from cmath import exp
from math import gcd, log, pi, sin
import json

from check_clipped_cofactor_rows import coefficients
from check_cofactor_folded_band import detector, frequency_kernel
from check_parity_core_switch import iroot


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def split_row(row, b, cutoff, mu):
    """Project onto exactly the reduced additive denominators at most cutoff."""
    averages = {}
    low = [0.0] * b
    complete = [0.0] * b
    for d in divisors(b):
        means = [0.0] * d
        for r, value in enumerate(row):
            means[r % d] += value * d / b
        averages[d] = means
        for r in range(b):
            piece = sum(mu[d // t] * averages[t][r % t] for t in divisors(d))
            complete[r] += piece
            if d <= cutoff:
                low[r] += piece
    assert max(abs(a - c) for a, c in zip(complete, row)) < 1e-8
    return low


def experiment(n, band="top"):
    if n < 32 or n % 2:
        raise ValueError("expected an even integer of at least 32")
    M = iroot(n ** 3, 5)
    X = n // (4 * M)
    H = {"top": iroot(n**4, 5), "middle": iroot(n**7, 10), "bottom": M}[band]
    # The default uses the old top-shell bins for comparison with the handoff.
    radius = X if band == "top" else max(1, M*M//H)
    cutoff = iroot(n, 2) if band == "top" else iroot(M**3//H, 2)
    det_limit, gcd_limit = iroot(n**3, 10), iroot(n, 10)
    mu, plus, minus = coefficients(2 * M)
    box = range(M, 2 * M)
    roots = [4 * radius, 16 * radius]
    results = []
    for mask in (mu, plus, minus):
        weights = {a: mask[a] * log(a) for a in box}
        rows, lows, entries = {}, {}, {}
        for b in box:
            row = [0.0] * b
            entries[b] = []
            for a in box:
                if gcd(a, b) == 1 and weights[a]:
                    r = n * pow(a, -1, b) % b
                    row[r] += weights[a]
                    entries[b].append((a, r))
            rows[b] = row
            lows[b] = split_row(row, b, cutoff, mu)

        radial = [0.0] * 3
        sectors = [0.0] * 3
        global_sectors = [0.0] * 3
        transforms = {}
        if n <= 256:
            for b, row in rows.items():
                roots_b = [exp(2j*pi*k/b) for k in range(b)]
                transforms[b] = [sum(v*roots_b[(k*r) % b] for r, v in enumerate(row))
                                 for k in range(b)]
        uncut = cut = 0.0
        for b in box:
            for d in range(b + 1, 2 * M):
                factor = 2 * weights[b] * weights[d]
                if not factor or gcd(b, d) > 1:
                    continue
                Q = b * d
                kernel = frequency_kernel(Q, H // 2 + 1, H, X)
                inv = pow(b, -1, d)
                computed = [0.0] * 3
                direct = [0.0] * 3
                whole_pair = [0.0] * 3
                for r, k in enumerate(kernel):
                    distance = min(r, Q - r)
                    band = (distance > roots[0]) + (distance > roots[1])
                    u, v = rows[b][r % b], rows[d][r % d]
                    W = factor * k
                    computed[band] += W * u * v
                    l, m = lows[b][r % b], lows[d][r % d]
                    pieces = (l*m, l*(v-m) + (u-l)*m, (u-l)*(v-m))
                    for i, piece in enumerate(pieces):
                        whole_pair[i] += W * piece
                        if band == 0:
                            sectors[i] += W * piece
                if transforms:
                    harmonic = [0.0] * 3
                    for h in range(H//2 + 1, H + 1):
                        category = int(b//gcd(h, b) > cutoff) + int(d//gcd(h, d) > cutoff)
                        theta = pi*h/Q
                        sharp = exp(-1j*(X+1)*theta)*sin(X*theta)/(Q*sin(theta))
                        left = transforms[b][h*pow(d, -1, b) % b]
                        right = transforms[d][h*inv % d]
                        harmonic[category] += 2*factor*(sharp*left*right).real
                    for value, reference in zip(whole_pair, harmonic):
                        assert abs(value-reference) < 1e-7*max(1, abs(reference))
                for a, rb in entries[b]:
                    for c, rd in entries[d]:
                        r = rb + b * ((rd - rb) * inv % d)
                        distance = min(r, Q - r)
                        band = (distance > roots[0]) + (distance > roots[1])
                        term = factor * weights[a] * weights[c] * kernel[r]
                        direct[band] += term
                        if a != c and abs(a*d - b*c) > det_limit and gcd(a*d, b*c) <= gcd_limit:
                            cut += term
                for i in range(3):
                    assert abs(computed[i] - direct[i]) < 1e-7 * max(1, abs(direct[i]))
                    radial[i] += computed[i]
                    global_sectors[i] += whole_pair[i]
                uncut += sum(direct)
        scale = M*M*X
        assert abs(sum(sectors) - radial[0]) < 1e-6 * max(1, abs(radial[0]))
        assert abs(sum(global_sectors) - uncut) < 1e-6*max(1, abs(uncut))
        results.append(dict(radial=[z/scale for z in radial], central_conductors=[z/scale for z in sectors],
                            global_conductors=[z/scale for z in global_sectors],
                            uncut=uncut/scale, cut=cut/scale))
    return dict(n=n, M=M, X=X, H=H, band=band, radial_bin_edges=roots, cutoff=cutoff,
                shell=results, rough_ratios=detector(n))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--band", choices=("top", "middle", "bottom"), default="top")
    parser.add_argument("targets", nargs="*", type=int, default=[72, 120, 256, 510, 1000])
    args = parser.parse_args()
    for target in args.targets:
        print(json.dumps(experiment(target, args.band)), flush=True)
