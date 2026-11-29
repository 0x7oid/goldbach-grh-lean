"""Compare a band in the two input frequencies with its shifted CRT sum."""
from argparse import ArgumentParser
from cmath import exp
from math import cos, gcd, isqrt, log, pi, sin
import json

from check_clipped_cofactor_rows import coefficients
from check_cofactor_auxiliary_arcs import kernel
from check_cofactor_folded_band import detector
from check_parity_core_switch import iroot
from check_rough_balanced_convolution import transform


def fejer(t, length):
    t -= round(t)
    if abs(t) < 1e-14:
        return 1.
    return (sin(pi*length*t)/(length*sin(pi*t)))**2


def experiment(n, length):
    M, H = iroot(n**3, 5), iroot(n**4, 5)
    X = n//(4*M)
    if length < 1 or length > M:
        raise ValueError("use 1 <= length <= M")
    coeffs = coefficients(2*M)
    inputs = [a for a in range(M, 2*M) if coeffs[0][a]]
    denominators = [b for b in inputs if 5*b >= 9*M]
    weights = [[0.] + [w[a]*log(a) for a in range(1, 2*M)] for w in coeffs]
    bands = [(1, 0), (-1, 0), (-1, 1/3)]
    totals = [[0.]*3 for _ in bands]
    actual = [0.]*3
    inverse_checks = 0
    max_error = 0.
    for r in range((X+1)//2, X+1):
        shifted = {}
        spectra = {}
        for b in denominators:
            if gcd(r,b) != gcd(n,b):
                continue
            g = gcd(r,b)
            stride = b//g
            center = (n//g)*pow(r//g,-1,stride) % stride
            rows = []
            for j in range(1-length, length):
                start = M+(center+j-M) % stride
                allowed = [a for a in range(start, 2*M, stride) if coeffs[0][a] and gcd(a,b)==1]
                rows.append([sum(w[a] for a in allowed) for w in weights])
            shifted[b] = rows
            if n <= 1536 and len(spectra) < 7:
                allowed = [a for a in inputs if gcd(a,b)==1]
                phase = [exp(2j*pi*t/b) for t in range(b)]
                spectra[b] = [[phase[k*n % b]*sum(w[a]*phase[-k*r*a % b] for a in allowed)/b
                               for k in range(b)] for w in weights]
        for pos, b in enumerate(denominators):
            if b not in shifted:
                continue
            for d in denominators[pos+1:]:
                if d not in shifted or gcd(b,d)>1:
                    continue
                K = 2*kernel(b*d, H, X, r)
                for i,w in enumerate(weights):
                    scale = K*w[b]*w[d]
                    actual[i] += scale*shifted[b][length-1][i]*shifted[d][length-1][i]
                    for u,(sign,center) in enumerate(bands):
                        value = sum((length-abs(j))*cos(2*pi*j*center) *
                                    shifted[b][length-1+j][i]*shifted[d][length-1+sign*j][i]
                                    for j in range(1-length, length))/(length**2)
                        totals[u][i] += scale*value
                        if b in spectra and d in spectra and inverse_checks < 18 and scale:
                            direct = 0j
                            for kb, vb in enumerate(spectra[b][i]):
                                for kd, vd in enumerate(spectra[d][i]):
                                    t = (kb*r % b)/b + sign*(kd*r % d)/d
                                    mask = (fejer(t-center,length)+fejer(t+center,length))/2
                                    direct += vb*vd*mask
                            max_error = max(max_error, abs(direct-value))
                            assert abs(direct-value) < 1e-7*max(1.,abs(value))
                            inverse_checks += 1
    norm = M*M*X
    return dict(n=n,M=M,X=X,length=length,actual=[v/norm for v in actual],
                same_direction=[v/norm for v in totals[0]],opposite=[v/norm for v in totals[1]],
                opposite_thirds=[v/norm for v in totals[2]],
                direct_frequency_checks=inverse_checks,max_direct_error=max_error if inverse_checks else None,
                issue_ratios=detector(n) if n<=65536 else None)


def tangent_moment(n):
    """Count actual solutions by r,b and, independently, by the primitive line r,k."""
    M = iroot(n**3, 5)
    X = n//(4*M)
    weights = coefficients(2*M)
    entries = [[0.]*3 for _ in range(3)]
    counts = [0]*3
    check = [0.]*3
    fibers = 0
    for r in range(X, 2*X+1):
        if n % r == 0:
            continue
        rows = {}
        for b in range(M, 2*M):
            if weights[0][b] == 0:
                continue
            g = gcd(r,b)
            if n % g:
                continue
            modulus = b//g
            residue = (n//g)*pow(r//g,-1,modulus) % modulus
            for a in range(M+(residue-M)%modulus, 2*M, modulus):
                k = (n-a*r)//b
                if X <= k <= 2*X and weights[0][a] and gcd(a,b)==1:
                    rows.setdefault(k, []).append((a,b))
        for k in range(X, 2*X+1):
            g = gcd(r,k)
            if n % g:
                assert k not in rows
                continue
            rp, kp = r//g, k//g
            a0 = (n//g)*pow(rp,-1,kp) % kp
            pairs = []
            for a in range(M+(a0-M)%kp, 2*M, kp):
                b = (n-r*a)//k
                if M <= b < 2*M and weights[0][a] and weights[0][b] and gcd(a,b)==1:
                    pairs.append((a,b))
            assert pairs == sorted(rows.get(k, []))
            if not pairs:
                continue
            fibers += 1
            vals = [[w[a]*w[b]*log(a)*log(b) for w in weights] for a,b in pairs]
            for i in range(3):
                check[i] += sum(v[i] for v in vals)**2
            for s,(a,b) in enumerate(pairs):
                for t in range(s, len(pairs)):
                    c,d = pairs[t]
                    j = (c-a)//kp
                    assert c-a==kp*j and b-d==rp*j and a*d-b*c==-j*(n//g)
                    assert gcd(c-a,b-d)==j
                    bucket = 0 if j==0 else (1 if 4*X*j <= M else 2)
                    mult = 1 if j==0 else 2
                    counts[bucket] += mult
                    for i in range(3):
                        entries[bucket][i] += mult*vals[s][i]*vals[t][i]
    assert all(abs(sum(v[i] for v in entries)-check[i]) < 1e-8*max(1.,check[i]) for i in range(3))
    return dict(n=n,M=M,X=X,fibers=fibers,diagonal_small_large_counts=counts,
                normalized_signed_parts=[[z/(M*M) for z in v] for v in entries],
                normalized_second_moment=[z/(M*M) for z in check],
                issue_ratios=detector(n) if n<=65536 else None)


def determinant_products(n):
    """Reconstruct the positive-shift unit part of the tangent moment from ad and bc."""
    M = iroot(n**3, 5)
    X = n//(4*M)
    coeffs = coefficients(2*M)
    units = [a for a in range(M,2*M) if coeffs[0][a] and gcd(a,n)==1]
    weights = {a: [w[a]*log(a) for w in coeffs] for a in units}
    products = {}
    for a in units:
        for d in units:
            products.setdefault(a*d, []).append((a,d))
    data = [[0.]*3 for _ in range(3)]
    counts = [0]*3
    for u, factors in products.items():
        for j in range(1, ((2*M-1)**2-u)//n+1):
            v = u+j*n
            for b,c in products.get(v, []):
                for a,d in factors:
                    value = [weights[a][i]*weights[d][i]*weights[b][i]*weights[c][i] for i in range(3)]
                    counts[0] += 1
                    for i,w in enumerate(value):
                        data[0][i] += w
                    if (b-d)%j or (c-a)%j:
                        continue
                    counts[1] += 1
                    for i,w in enumerate(value):
                        data[1][i] += w
                    r,k = (b-d)//j,(c-a)//j
                    if not (X<=r<=2*X and X<=k<=2*X and gcd(r,k)==1 and n%r):
                        continue
                    assert r*a+k*b == r*c+k*d == n
                    counts[2] += 1
                    for i,w in enumerate(value):
                        data[2][i] += w
    direct = [0.]*3
    count = 0
    for r in range(X,2*X+1):
        if n%r==0:
            continue
        for k in range(X,2*X+1):
            if gcd(r,k)>1:
                continue
            start = n*pow(r,-1,k)%k
            vals = []
            for a in range(M+(start-M)%k,2*M,k):
                b = (n-r*a)//k
                if a in weights and b in weights:
                    vals.append([v*w for v,w in zip(weights[a],weights[b])])
            count += len(vals)*(len(vals)-1)//2
            for i in range(3):
                direct[i] += (sum(v[i] for v in vals)**2-sum(v[i]**2 for v in vals))/2
    assert count == counts[-1]
    assert all(abs(a-b)<1e-7*max(1.,abs(a),abs(b)) for a,b in zip(data[-1], direct))
    return dict(n=n, M=M, X=X, raw_divisible_filtered_counts=counts,
                normalized_signed_parts=[[v/(M*M) for v in row] for row in data],
                issue_ratios=detector(n) if n<=65536 else None)


def inversion(n):
    """Recover a separated unit box by the involution on the odd prime field."""
    prime = n//2
    if n != 2*prime or prime<5 or any(prime%p==0 for p in range(2,isqrt(prime)+1)):
        raise ValueError("expected twice an odd prime")
    M, X = iroot(n**3,5), n//(4*iroot(n**3,5))
    coeffs = coefficients(2*M)
    low = {a for a in range(M,(11*M+9)//10) if coeffs[0][a] and gcd(a,n)==1}
    high = [c for c in range((37*M+19)//20,(39*M+19)//20) if coeffs[0][c] and gcd(c,n)==1]
    spectra = (prime-1) & (prime-2) == 0
    order = {}
    if spectra:
        # In a cyclic 2-group every quadratic nonresidue generates the group.
        gen = next(h for h in range(2,prime) if pow(h,(prime-1)//2,prime)==prime-1)
        u = 1
        for t in range(prime-1):
            order[u] = t
            u = u*gen % prime
    output = []
    for j in range(2, 13*M*M//(5*n)+1, 2):
        if 5*j*n < 12*M*M or j%prime==0:
            continue
        rays = {}
        full = {}
        for c in high:
            for a in range(M+(c-M)%j, (11*M+9)//10, j):
                if a not in low:
                    continue
                k = (c-a)//j
                if gcd(k,n)>1:
                    continue
                s = a*pow(c,-1,prime) % prime
                full.setdefault(s,[]).append((a,c,k))
                if gcd(k,c)==1:
                    assert s not in rays
                    rays[s] = (a,c,k)
        hits = 0
        sums = [0.]*3
        mass = [0.]*3
        norm = 0.
        series = [0.]*(prime-1) if spectra else None
        for s,(a,c,k) in rays.items():
            w = [f[a]*f[c]*log(a)*log(c) for f in coeffs]
            for i in range(3):
                mass[i] += w[i]
            norm += w[0]**2
            if spectra:
                series[order[s]] = w[0]
            inv = pow(s,-1,prime)
            if inv not in full:
                continue
            assert len(full[s])==len(full[inv])==1 and inv in rays
            d,b,r = rays[inv]
            assert X<=r<=2*X and X<=k<=2*X and gcd(r,k)==1
            assert a*r+b*k==n and c*r+d*k==n and b*c-a*d==j*n
            hits += 1
            for i,f in enumerate(coeffs):
                sums[i] += w[i]*f[d]*f[b]*log(d)*log(b)
        assert sum(len(ls)*len(full.get(pow(s,-1,prime),[])) for s,ls in full.items())==hits
        means = [v*v/(prime-2) for v in mass]
        spectral = None
        if spectra:
            ft = transform(series)
            total = sum(z*z for z in ft)/(prime-1)
            assert abs(total-sums[0])<1e-7*max(1.,norm)
            re = sum(z.real**2 for z in ft)/(prime-1)
            im = sum(z.imag**2 for z in ft)/(prime-1)
            assert abs(re+im-norm)<1e-6*max(1.,norm)
            spectral = dict(real_squares=re/M**2,imaginary_squares=im/M**2)
        output.append(dict(j=j,raw_rays=sum(map(len,full.values())),primitive_rays=len(rays),
                           actual_ordered_pairs=hits,raw_over_M2=[x/M**2 for x in sums],
                           means_over_M2=[x/M**2 for x in means],full_character_check=spectral))
    return dict(n=n,M=M,X=X,odd_prime=prime,shifts=output)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("targets", type=int, nargs="+")
    parser.add_argument("--length", type=int, default=12)
    parser.add_argument("--tangent", action="store_true")
    parser.add_argument("--products", action="store_true")
    parser.add_argument("--inversion", action="store_true")
    args = parser.parse_args()
    for target in args.targets:
        if args.inversion:
            result = inversion(target)
        elif args.products:
            result = determinant_products(target)
        elif args.tangent:
            result = tangent_moment(target)
        else:
            result = experiment(target, args.length)
        print(json.dumps(result), flush=True)
