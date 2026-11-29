"""Test multiplicative projections on the complete squarefree denominator box."""
import json
import sys
from cmath import exp
from itertools import product
from math import gcd, log, pi

from check_clipped_cofactor_rows import coefficients
from check_cofactor_character_shell import primitive_root
from check_cofactor_folded_band import detector, frequency_kernel
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def character_table(modulus, least):
    # The genuine outer Mobius coefficient restricts b and hence b/g to squarefree integers.
    local_tables = []
    rest = modulus
    while rest > 1:
        p = least[rest]
        rest //= p
        assert rest % p != 0
        gen = 1 if p == 2 else primitive_root(p)
        residues = [pow(gen, j, p) for j in range(p - 1)]
        roots = [exp(2j*pi*j/(p-1)) for j in range(p-1)]
        tables = []
        for k in range(p-1):
            values = [0j]*p
            for j, residue in enumerate(residues):
                values[residue] = roots[j*k % (p-1)]
            tables.append(values)
        local_tables.append(tables)
    for factors in product(*local_tables):
        values = [1.+0j]*modulus
        for local in factors:
            values = [v*local[t % len(local)] for t,v in enumerate(values)]
        yield values


def rows(n, b, M, weights, least):
    g = gcd(n,b)
    modulus = b//g
    units = [t for t in range(modulus) if gcd(t,modulus) == 1]
    nt = pow(n//g, -1, modulus)
    direct = [0.]*b
    by_unit = [0.]*modulus
    for a in range(M, 2*M):
        if gcd(a,b) == 1:
            direct[n*pow(a,-1,b) % b] += weights[a]
            by_unit[a % modulus] += weights[a]
    components = []
    for character in character_table(modulus, least):
        coeff = sum(by_unit[t]*character[t] for t in units)/len(units)
        row = [0j]*b
        for t in units:
            row[g*t] = coeff*character[t*nt % modulus]
        real_character = all(abs(character[t].imag) < 1e-9 for t in units)
        components.append((real_character, coeff, row))
    assert len(components) == len(units)
    for r,value in enumerate(direct):
        assert abs(sum(row[r] for _,_,row in components)-value) < 1e-8
    # Include a maximizing mode and its conjugate so that the row stays real.
    largest = max(components, key=lambda term:abs(term[1]))[2]
    selected = [row for real,_,row in components
                if real or all(abs(v-w) < 1e-9 for v,w in zip(row,largest))
                or all(abs(v-w.conjugate()) < 1e-9 for v,w in zip(row,largest))]
    projected = [sum(row[r].real for row in selected) for r in range(b)]
    return direct, projected


def experiment(n):
    if n % 2 or n < 128:
        raise ValueError("choose an even target of at least 128")
    M, H = iroot(n**3,5), iroot(n**4,5)
    X = n//(4*M)
    least = least_factors(2*M)
    models = coefficients(2*M)
    denominators = [b for b in range(M,2*M) if models[0][b]]
    weights = [[w[a]*log(a) if a else 0. for a in range(2*M)] for w in models]
    log_rows = [{b:rows(n,b,M,w,least) for b in denominators} for w in weights]
    totals = [[0.]*4 for _ in models]
    pairs = nonunit_pairs = 0
    for i,b in enumerate(denominators):
        for d in denominators[i+1:]:
            if gcd(b,d) != 1:
                continue
            pairs += 1
            nonunit_pairs += gcd(n,b*d) > 1
            q = b*d
            kernel = frequency_kernel(q,H//2+1,H,X)
            for table, w, total in zip(log_rows,weights,totals):
                outer = 2*w[b]*w[d]
                if outer == 0:
                    continue
                u, projected_u = table[b]
                v, projected_v = table[d]
                for r,value in enumerate(kernel):
                    k = outer*value
                    a, c = u[r%b], v[r%d]
                    e, f = projected_u[r%b], projected_v[r%d]
                    total[0] += k*a*c
                    total[1] += k*(e*(c-f)+(a-e)*f)
                    total[2] += k*e*f
                    total[3] += k*(a-e)*(c-f)
    for full, mixed, selected, remaining in totals:
        assert abs(full-mixed-selected-remaining) < 1e-7*max(1,abs(full))
    ratios = detector(n)
    assert ratios[1:] == [1.,-1.]
    return dict(n=n, M=M, X=X, unordered_pairs=pairs, including_nonunit=nonunit_pairs,
                normalized_full_mixed_selected_remaining=[
                    [v/(M*M*X) for v in row] for row in totals], issue_ratios=ratios)


if __name__ == '__main__':
    for n in map(int, sys.argv[1:] or (240,510,1024)):
        print(json.dumps(experiment(n)), flush=True)
