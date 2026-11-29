"""Check the quadratic prime-error centering for the cube-root rough detector."""
from argparse import ArgumentParser
from bisect import bisect_right
from cmath import exp
from math import gcd, isqrt, log, pi, sin
import json

from check_cofactor_folded_band import detector
from check_clipped_cofactor_rows import coefficients
from check_rough_balanced_convolution import transform


def profile(t, cube, prime_list):
    if t**3 <= cube**2:
        return 0., 0.
    k = log(3*log(t)/log(cube)-1)
    # The continuous convolution P*I has density sum_{z<p<=t/z} 1/(p log(t/p)).
    top = bisect_right(prime_list, t)
    density = 0.
    for p in prime_list[:top]:
        if cube*p**3 > t**3:
            break
        density += 1/(p*log(t/p))
    return k, log(t)*density-k


def experiment(x):
    upper = 2*x
    least = list(range(upper+1))
    for p in range(2,isqrt(upper)+1):
        if least[p] == p:
            for m in range(p*p,upper+1,p):
                if least[m] == m:
                    least[m] = p
    primes = [p for p in range(2,upper+1) if least[p] == p]
    mangoldt = [0.]*(upper+1)
    for p in primes:
        v = p
        while v <= upper:
            mangoldt[v] = log(p)
            v *= p
    size = 1<<(2*upper).bit_length()
    ft = transform(mangoldt+[0.]*(size-len(mangoldt)))
    checks = (x,x+2,3*x//2,upper-2)
    results = []
    for cube in (x,upper):
        large = [p for p in primes if p**3 > cube]
        prime_term = [0.]*size
        semis = [0.]*size
        ordered = [0]*size
        correction = 0.
        for p in large:
            k, centered = profile(p,cube,large)
            prime_term[p] = centered
            correction = max(correction,abs(centered-k))
        for i,p in enumerate(large):
            if p*p > upper:
                break
            for j in range(i,bisect_right(large,upper//p)):
                semis[p*large[j]] += 1
        for p in large:
            for j in range(bisect_right(large,upper//p)):
                ordered[p*large[j]] += 1
        for m in range(2,upper+1):
            diagonal = int(isqrt(m)**2 == m and least[isqrt(m)] == isqrt(m) and isqrt(m)**3 > cube)
            assert ordered[m]+diagonal == 2*semis[m]
        residual = [s-w for s,w in zip(semis,prime_term)]
        spectrum = transform(residual)
        conv = transform([v*w for v,w in zip(ft,spectrum)],inverse=True)
        for n in checks:
            expected = sum(mangoldt[n-m]*residual[m] for m in range(2,n))
            assert abs(expected-conv[n]) < 1e-7*max(1,abs(expected))
        diagonal = sum(v*w for v,w in zip(residual,mangoldt))
        absolute = sum(abs(v*w) for v,w in zip(spectrum,ft))/size
        inner = sum(v*w.conjugate() for v,w in zip(spectrum,ft))/size
        assert abs(diagonal-inner)<1e-7*max(1,abs(diagonal))
        results.append(dict(cube=cube,zero_mode=spectrum[0].real,largest_sampled_fourier=max(map(abs,spectrum)),
                            largest_profile_correction=correction,diagonal_over_x=diagonal/x,
                            abs_fourier_product_over_x=absolute/x,
                            max_even_error=max(abs(conv[n].real) for n in range(x,upper,2))))
    controls = {n:detector(n) for n in checks}
    for values in controls.values():
        assert values[1:] == [1.,-1.]
    return dict(x=x,profiles=results,original_ratios=controls)


def major_arcs(n):
    """Integrate the actual signed margin over disjoint rational arcs by sincs."""
    Q = isqrt(n)//2
    assert 2*Q**2 < n
    mu = coefficients(Q)[0]
    least = list(range(n+1))
    for p in range(2,isqrt(n)+1):
        if least[p] == p:
            for m in range(p*p,n+1,p):
                if least[m] == m:
                    least[m] = p
    size = 1<<(2*n).bit_length()
    lam, margin = [0.]*size, [0.]*size
    for m in range(2,n+1):
        p = least[m]
        if p == m and n%p:
            v = p
            while v <= n:
                lam[v] = log(p)
                v *= p
        if p**3 > n:
            if m != p:
                assert least[m//p] == m//p
            margin[m] = 7. if p == m else -1.
    spectrum = [a*b for a,b in zip(transform(lam), transform(margin))]
    conv = transform(spectrum,inverse=True)
    actual = sum(lam[n-m]*margin[m] for m in range(2,n))
    assert abs(conv[n]-actual) < 1e-7*max(1, abs(actual))
    main = 0.
    quadrature = 0.
    exceptional_moduli = 0
    for q in range(1,Q+1):
        divs = [d for d in range(1,q+1) if q%d == 0]
        ramanujan = [sum(d*mu[q//d] for d in divs if k%d == 0) for k in range(q)]
        half = Q/(q*n)
        main += sum(val.real*ramanujan[(k-n)%q] *
                    (2*half if k == n else sin(2*pi*(k-n)*half)/(pi*(k-n)))
                    for k,val in enumerate(conv[:2*n+1]))
        if n <= 256:
            units = [a for a in range(q) if gcd(a,q) == 1]
            steps = 32*(1+Q//q)
            block = 0.
            for j in range(steps+1):
                beta = (2*j/steps-1)*half
                coefficient = 1 if j in (0,steps) else 2 if j%2 == 0 else 4
                for a in units:
                    alpha = a/q + beta
                    roots = [exp(2j*pi*k*alpha) for k in range(n+1)]
                    value = sum(v*w for v,w in zip(lam,roots))*sum(v*w for v,w in zip(margin,roots))
                    block += coefficient*(value*roots[n].conjugate()).real
            quadrature += block*2*half/(3*steps)
        big = [p for p in divs if p>1 and least[p] == p and p**3 > n]
        if big:
            p, = big
            exceptional_moduli += 1
            nonunits = [m for m in range(2,n+1) if margin[m] and gcd(m,q)>1]
            expected = [p]+[p*s for s in range(2,n//p+1) if least[s] == s and s**3 > n]
            assert nonunits == expected
    if n <= 256:
        assert abs(quadrature-main) < 1e-5*max(1,abs(main))
    return dict(n=n,Q=Q,nonunit_semiprime_moduli=exceptional_moduli,margin=actual,
                major=main,minor=actual-main,rough_ratios=detector(n))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--major',action='store_true')
    parser.add_argument('targets',nargs='*',type=int,default=[1024,4096,16384])
    args = parser.parse_args()
    for target in args.targets:
        if target < 64 or target % 4:
            raise ValueError("endpoint must be a multiple of four and at least 64")
        print(json.dumps(major_arcs(target) if args.major else experiment(target)),flush=True)
