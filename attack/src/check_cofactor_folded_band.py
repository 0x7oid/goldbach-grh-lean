"""Evaluate the signed upper cofactor band at its actual CRT residues.

Three cofactor diagnostics use mu, 1+lambda and 1-lambda times log on
all four divisor variables. The rough detector at the end separately uses
Lambda(n-m) and the two genuine issue controls on identical m support.
"""
from collections import defaultdict
from cmath import exp
from fractions import Fraction
from math import cos, gcd, isqrt, lcm, log, pi, sin
from random import Random
import json
import sys

from check_clipped_cofactor_rows import coefficients
from check_parity_core_switch import iroot


def frequency_kernel(q, lo, hi, length):
    """Both signs of lo <= h <= hi, sharp integer interval 1 <= j <= length."""
    if lo > hi:
        return [0.0] * q
    assert 1 <= lo <= hi < q
    prefix = [0.0] * q
    for j in range(1, q):
        theta = pi*j/q
        value = (sin((2*hi+1)*theta)-sin((2*lo-1)*theta))/sin(theta)
        prefix[j] = prefix[j-1] + value/q
    return [prefix[(r-1) % q]-prefix[(r-length-1) % q] for r in range(q)]


def primitive_kernel(q, lo, hi, length):
    # Exclude h divisible by each prime dividing q by inclusion-exclusion.
    factors = {1: 1}
    left = q
    for p in range(2, isqrt(q)+1):
        if left % p == 0:
            while left % p == 0:
                left //= p
            factors.update({k*p: -sign for k, sign in list(factors.items())})
    if left > 1:
        factors.update({k*left: -sign for k, sign in list(factors.items())})
    result = [0.0] * q
    for f, sign in factors.items():
        if (lo+f-1)//f > hi//f:
            continue
        reduced = q//f
        values = frequency_kernel(reduced, (lo+f-1)//f, hi//f, length)
        for r in range(q):
            result[r] += sign * values[r % reduced]/f
    return result


def detector(n):
    _, plus, minus = coefficients(n)
    primes = [p for p in range(2, n) if all(p % j for j in range(2, isqrt(p)+1))]
    mangoldt = [0.0]*n
    least = list(range(n))
    for p in primes:
        power = p
        while power < n:
            mangoldt[power] = log(p)
            power *= p
        for m in range(p*p, n, p):
            if least[m] == m:
                least[m] = p
    unsigned = [0.0]*3
    signed = [0.0]*3
    prime_complement = 0.0
    for m in range(2, n):
        if gcd(m, n) != 1 or least[m]**3 <= n:
            continue
        # On the rough set m has at most two prime factors. K0 cancels in B/U.
        base = (least[m]-1)/(least[m]-2)
        other = m//least[m]
        if other > 1 and other != least[m]:
            base *= (other-1)/(other-2)
        weights = (mangoldt[n-m], base*plus[m], base*minus[m])
        for i, weight in enumerate(weights):
            unsigned[i] += weight
            signed[i] += (plus[m]-1)*weight
        if least[m] == m:
            prime_complement += weights[0]
    assert signed[1] == unsigned[1] and signed[2] == -unsigned[2]
    assert abs(unsigned[0]-signed[0]-2*prime_complement) < 1e-9*max(1,n)
    return [v/u if u else None for v,u in zip(signed,unsigned)]


def experiment(n, crosscheck=False):
    if n % 2 or n < 32:
        raise ValueError('expected an even target of at least 32')
    B = iroot(n**3, 5)
    X = max(1,n//(4*B))
    H = iroot(n**4,5)
    lo = H//2+1
    det_cut, gcd_cut = iroot(n**3,10), iroot(n,10)
    interval = range(B,2*B)
    model = coefficients(2*B)
    weights = [[w[t]*log(t) if t else 0.0 for t in range(2*B)] for w in model]
    pairs = defaultdict(list)
    # Both ordered orientations are identical and distinct. Count each with weight two.
    for b in interval:
        for d in range(b+1,2*B):
            if gcd(b,d)==1:
                pairs[b*d].append((b,d))
    residues = {b: [(a,n*pow(a,-1,b)%b) for a in interval if gcd(a,b)==1] for b in interval}
    metrics = ('signed_band','signed_primitive','before_folding','after_folding','within_X','per_product',
               'before_folding_full','after_folding_full','per_distance_full')
    sums = {key:[0.0]*3 for key in metrics}
    distances = defaultdict(lambda: [0.0]*3)
    counts = [0,0]
    for q, decompositions in pairs.items():
        kernel = frequency_kernel(q,lo,H,X)
        prim = primitive_kernel(q,lo,H,X)
        masses = defaultdict(lambda: [0.0]*3)
        for b,d in decompositions:
            inv = pow(b,-1,d)
            isolated = (5*b >= 9*B and 5*d >= 9*B and gcd(n,q)==1
                        and all(b%j for j in range(2,isqrt(b)+1))
                        and all(d%j for j in range(2,isqrt(d)+1)))
            left_residues = {r for _,r in residues[b]}
            for a,rb in residues[b]:
                unmatched = isolated and (X+1-rb)%b not in left_residues
                for c,rd in residues[d]:
                    if a==c or abs(a*d-b*c)<=det_cut or gcd(a*d,b*c)>gcd_cut:
                        continue
                    r = rb + b*((rd-rb)*inv % d)
                    reflected = (X+1-r)%q
                    assert abs(prim[r]-prim[reflected]) < 1e-8
                    if isolated and model[0][a]*model[0][c]:
                        counts[0] += 2
                        counts[1] += 2*unmatched
                    fold = min((2*r-X-1)%(2*q),(X+1-2*r)%(2*q))
                    cell = masses[fold]
                    for i,w in enumerate(weights):
                        v = 2*w[a]*w[b]*w[c]*w[d]
                        sums['signed_band'][i] += v*kernel[r]
                        sums['before_folding'][i] += abs(v*prim[r])
                        sums['before_folding_full'][i] += abs(v*kernel[r])
                        cell[i] += v
                    if crosscheck:
                        for k,primitive in ((kernel,False),(prim,True)):
                            direct = sum(2*cos(2*pi*h*(r-j)/q)/q for h in range(lo,H+1)
                                         if not primitive or gcd(q,h)==1 for j in range(1,X+1))
                            assert abs(k[r]-direct)<1e-9
        bins = defaultdict(lambda: [0.0]*3)
        modulus_sum = [0.0]*3
        for fold,mass in masses.items():
            r = ((X+1+fold)//2)%q  # fold has the same parity as X+1
            cell = bins[fold//(2*X)]
            for i in range(3):
                v = mass[i]*prim[r]
                sums['after_folding'][i] += abs(v)
                cell[i] += v
                modulus_sum[i] += v
                full_value = mass[i]*kernel[r]
                sums['after_folding_full'][i] += abs(full_value)
                distances[fold][i] += full_value
        for i in range(3):
            sums['signed_primitive'][i] += modulus_sum[i]
            sums['within_X'][i] += sum(abs(cell[i]) for cell in bins.values())
            sums['per_product'][i] += abs(modulus_sum[i])
    for i in range(3):
        sums['per_distance_full'][i] = sum(abs(v[i]) for v in distances.values())
        assert abs(sum(v[i] for v in distances.values())-sums['signed_band'][i]) < 1e-8*max(1,sums['before_folding_full'][i])
        seq = [sums[key][i] for key in ('before_folding','after_folding','within_X','per_product')]
        assert all(right<=left+1e-7*max(left,1) for left,right in zip(seq, seq[1:]))
    for i in (1,2):
        assert abs(sums['before_folding'][i]-sums['after_folding'][i])<1e-7*max(sums['before_folding'][i],1)
    return dict(n=n,B=B,X=X,band=[lo,H],unmatched_left=counts[1],isolated_sector=counts[0],
                normalized={k:[v/(B*B*X) for v in vals] for k,vals in sums.items()},
                rough_B_over_U=detector(n))

def lift_test(n, count=500):
    """Check the two lifts using their original CRT solutions and sharp kernels."""
    B, H = iroot(n**3,5), iroot(n**4,5)
    X = n//(4*B)
    models = coefficients(2*B)
    rng = Random(n)

    def eligible(low, high):
        return [v for v in range((low*B+99)//100,(high*B+99)//100)
                if gcd(v,30)==1 and models[0][v]]

    pools = [eligible(25,30),eligible(100,105),eligible(170,175),eligible(185,195)]
    masses = [0.0]*3
    residuals = [0.0]*3
    accepted = 0
    for _ in range(count*20):
        u,a,c,d = (rng.choice(pool) for pool in pools)
        if any(gcd(i,j)!=1 for i,j in ((u,a),(u,c),(u,d),(a,c),(a,d),(c,d))):
            continue
        k = rng.randrange((12*H+99)//100,(15*H+99)//100)
        terms = []
        centers = []
        for s in (5,6):
            b,h = s*u,s*k
            q = b*d
            assert H//2 < h <= H and B <= b < 2*B and gcd(a*d,b*c)==1
            assert abs(a*d-b*c)>iroot(n**3,10)
            left = n*pow(a,-1,b)%b
            r = left + b*((n*pow(c,-1,d)-left)*pow(b,-1,d)%d)
            assert (a*r-n)%b == (c*r-n)%d == 0
            centers.append(r)
            angle = pi*h/q
            kernel = (sin(X*angle)/sin(angle)/q
                      * exp(1j*(2*pi*((h*r)%q)/q-(X+1)*angle)))
            log_weight = log(a)*log(b)*log(c)*log(d)
            terms.append([w[a]*w[b]*w[c]*w[d]*log_weight*kernel for w in models])
        assert (centers[0]-centers[1])%(u*d)==0
        for i in range(3):
            v,w = terms[0][i],terms[1][i]
            total = abs(v)+abs(w)
            residual = abs(v+w)
            if i==0:
                assert residual < total/11
            else:
                assert residual == total  # One weight is exactly zero.
            masses[i] += total
            residuals[i] += residual
        accepted += 1
        if accepted == count:
            break
    assert accepted == count and min(masses)>0
    return dict(n=n, pairs=count, retained=[v/t for v,t in zip(residuals,masses)])

def exact_lifts(u):
    """Use exact rational phases and coefficients of each log prime."""
    groups = ((10,14,11,13),(51,57,47,61))
    primes = (2,3,5,7,11,13,17,19,47,61)
    parts = [[lcm(*group)//e for e in group] for group in groups]
    lifts = [i*j for i in parts[0] for j in parts[1]]
    assert len(set(lifts)) == 16 and max(lifts)<2*min(lifts)
    assert u==1 or (all(u%p for p in primes)
                    and all(u%p for p in range(2,isqrt(u)+1)))
    wanted_B = u*min(lifts)
    n = 2*((iroot(wanted_B**5,3)+1)//2)
    B, H = iroot(n**3,5), iroot(n**4,5)
    if B>wanted_B:
        n -= 2
        B, H = iroot(n**3,5), iroot(n**4,5)
    k = H//max(lifts)
    assert min(lifts)*u >= B and max(lifts)*u < 19*B//10

    def next_prime(start):
        p = start + (1-start%2)
        while any(p%d==0 for d in range(3,isqrt(p)+1,2)):
            p += 2
        return p

    reports = []
    for outer_sign, multipliers in ((-1,(1,1,1)),(1,(71,73,79))):
        a,c,d = (f*next_prime(base*B//(100*f)+1)
                 for f,base in zip(multipliers,(160,101,195)))
        assert min(a,c,d)>=B and max(a,c,d)<2*B
        assert gcd(a,c)*gcd(a,d)*gcd(c,d)==1
        log_coeff = {p:Fraction(0) for p in primes}
        log_u = Fraction(0)
        controls = [0,0]
        phase = None
        for t in lifts:
            b,h = t*u,t*k
            q = b*d
            assert H//2 < h <= H and gcd(a*d,b*c)==1
            assert abs(a*d-b*c)>iroot(n**3,10)
            r = n*pow(a,-1,b)%b
            r += b*((n*pow(c,-1,d)-r)*pow(b,-1,d)%d)
            sample = (Fraction(h,q),Fraction(h*r%q,q))
            if phase is None:
                phase = sample
            assert sample == phase
            sign = (-1)**sum(t%p==0 for p in primes)
            v = Fraction(sign,t)
            log_u += v
            for p in primes:
                if t%p==0:
                    log_coeff[p] += v
            b_sign = sign if u==1 else -sign
            controls[0] += (1+outer_sign)**3*(1+b_sign)
            controls[1] += (1-outer_sign)**3*(1-b_sign)
        assert log_u==0 and all(value==0 for value in log_coeff.values())
        expected_control = 0 if outer_sign==1 else 1
        assert controls[expected_control]>0 and controls[1-expected_control]==0
        reports.append(controls)
    return dict(n=n,B=B,u=u,terms=len(lifts),genuine_log_coefficients_zero=True,
                active_control_weights=reports)

def primitive_switch(B, samples=60):
    """Evaluate two different partitions of one modulus at the same primitive h."""
    n = 2*(iroot(B**5,3)//2)
    B, H = iroot(n**3,5), iroot(n**4,5)
    prime = bytearray([1])*(2*B)
    prime[:2] = bytes(2)
    for p in range(2,isqrt(2*B-1)+1):
        if prime[p]:
            prime[p*p::p] = bytes((2*B-1-p*p)//p+1)

    def candidates(lo,hi,mod,residue):
        start = lo+(residue-lo)%mod
        return [p for p in range(start,hi,mod) if prime[p]]

    ps = candidates((23*B+1099)//1100,(25*B+1099)//1100,30,1)
    vs = candidates((26*B+99)//100,(28*B+99)//100,30,1)
    cs = [candidates((180*B+99)//100,(182*B+99)//100,30,11),
          [13*r for r in candidates((180*B+1299)//1300,(182*B+1299)//1300,30,17)]]
    if not all((ps,vs,*cs)):
        raise ValueError('no eligible prime in a required interval, use a larger box')
    rng = Random(B)
    weights = coefficients(2*B)
    totals = [0.0]*3
    residuals = [0.0]*3
    for i in range(samples):
        for _ in range(500):
            p = rng.choice(ps)
            u = 11*p
            ss = candidates((108*B+200*u+699)//700,(114*B+200*u+699)//700,30,29)
            ss = [s for s in ss if prime[7*s-2*u]]
            if ss:
                break
        else:
            raise ValueError('no admissible prime pattern in this box')
        s,v,c = rng.choice(ss),rng.choice(vs),rng.choice(cs[i%2])
        a = 7*s-2*u
        q = 30*u*v
        h = rng.randrange(H//2+1,H+1)
        while gcd(h,q)!=1:
            h = H//2+1 if h==H else h+1
        centers = []
        terms = []
        for aa,b,d in ((a,5*u,6*v),(7*s,6*u,5*v)):
            assert all(B<=i<2*B for i in (aa,b,c,d))
            assert gcd(aa*d,b*c)==1 and gcd(b,d)==1 and abs(aa*d-b*c)>iroot(n**3,10)
            rb = n*pow(aa,-1,b)%b
            r = rb+b*((n*pow(c,-1,d)-rb)*pow(b,-1,d)%d)
            assert (aa*r-n)%b==(c*r-n)%d==0
            centers.append(r)
            terms.append([w[aa]*w[b]*w[c]*w[d]*log(aa)*log(b)*log(c)*log(d) for w in weights])
        assert centers[0]==centers[1] and terms[0][0]*terms[1][0]<0
        for j in range(3):
            # The two sharp Fourier factors coincide exactly and drop out of the pair ratio.
            totals[j] += abs(terms[0][j])+abs(terms[1][j])
            residuals[j] += abs(terms[0][j]+terms[1][j])
    assert all(residuals[i]==totals[i]>0 for i in (1,2))
    return dict(n=n,B=B,pairs=samples,retained=[v/w for v,w in zip(residuals,totals)])


if __name__=='__main__':
    if sys.argv[1:2] == ['--primitive-switch']:
        for B in map(int,sys.argv[2:] or (50000,100000,200000,400000)):
            print(json.dumps(primitive_switch(B)),flush=True)
    elif sys.argv[1:2] == ['--exact-lifts']:
        for u in map(int,sys.argv[2:] or (1,83,89,101)):
            print(json.dumps(exact_lifts(u)),flush=True)
    elif sys.argv[1:2] == ['--lifts']:
        for target in map(int,sys.argv[2:] or (32768,100000,262144,1048576)):
            print(json.dumps(lift_test(target)),flush=True)
    else:
        for target in map(int, sys.argv[1:] or (64,100,250,510,1000)):
            print(json.dumps(experiment(target,crosscheck=target<=64)), flush=True)
