"""Compare the signed physical rows for two prime denominators near 2B."""
from math import isqrt, log
import json
import sys

from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot


def inspect(n):
    if n < 64 or n % 2:
        raise ValueError('expected an even target of at least 64')
    B = iroot(n**3,5)
    X = n//(4*B)
    models = coefficients(2*B)
    primes = [p for p in range((9*B+4)//5,2*B)
              if n%p and all(p%j for j in range(2,isqrt(p)+1))]
    largest = [0]*(n+1)
    for p in primes:
        for value in range(p,n+1,p):
            assert largest[value]==0
            largest[value] = p
    energies = [0.0]*3
    diagonals = [0.0]*3
    centered = [0.0]*3
    principal = []
    for weights in models:
        total = sum(weights[a]*log(a) for a in range(B,2*B))
        principal.append(sum(log(p)*(total-weights[p]*log(p))/(p-1) for p in primes))
    hits = 0
    for x in range(1,X+1):
        points = [(a,largest[n-x*a]) for a in range(B,2*B) if largest[n-x*a]]
        by_congruences = []
        for p in primes:
            a = B+(n*pow(x,-1,p)-B)%p
            if a<2*B:
                by_congruences.append((a,p))
        assert sorted(by_congruences)==points
        hits += len(points)
        for j,w in enumerate(models):
            row = [w[a]*log(a)*log(p) for a,p in points]
            energies[j] += sum(row)**2
            centered[j] += (sum(row)-principal[j])**2
            diagonals[j] += sum(v*v for v in row)
    scale = B*B*X
    return dict(n=n,B=B,X=X,hits=hits,energy=[v/scale for v in energies],
                principal_over_B=[v/B for v in principal],centered=[v/scale for v in centered],
                off_diagonal=[(v-d)/scale for v,d in zip(energies,diagonals)])


if __name__=='__main__':
    for n in map(int,sys.argv[1:] or (8192,16384,30030,65536,131072,262144,524288,1048576)):
        print(json.dumps(inspect(n)))
