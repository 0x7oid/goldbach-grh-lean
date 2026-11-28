"""Test the zero-mode cost in coprime W38 boxes, with the three W39 weights."""
from cmath import exp, pi
from math import gcd
from check_clipped_cofactor_rows import coefficients


def grid_test(q):
    root = exp(2j*pi/q)
    # Discrete orthogonality for every nonconstant residue modulo q.
    assert max(abs(sum(root**(h*j) for j in range(q))) for h in range(1,q)) < 1e-8
    # The squared geometric sum peaks at 1 and vanishes at other grid points.
    values = [abs(sum(root**(h*j) for h in range(q))/q)**2 for j in range(q)]
    assert abs(sum(values) - 1) < 1e-8
    return sum(values)/q


def check(n, D, q):
    fs = coefficients(2*D)
    masses = [0,0,0]
    signed = [0.,0.,0.]
    for a in range(D+1, 2*D+1):
        for b in range(D+1, 2*D+1):
            if gcd(a,b) != 1:
                continue
            delta = n/(a*b)
            assert delta < 1/q
            hit = int(((n*pow(a,-1,b)) % b)*a < n)
            for i,f in enumerate(fs):
                weight = f[a]*f[b]
                masses[i] += abs(weight)
                signed[i] += weight*(hit-delta)
    # The guaranteed lower bound for each model uses abs(weight).
    # Multiply it by q*D² to report integer numerators.
    numerators = [m*(D**2-q*n) for m in masses]
    print(n,D,q, masses, numerators, q*D**2, [round(v,4) for v in signed])


if __name__ == '__main__':
    for q in (2,4,8,16):
        grid_test(q)
    for box in ((1024,96,4),(4096,250,8),(10000,512,8)):
        check(*box)
