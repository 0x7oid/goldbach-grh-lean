"""Compare the two actual divisibility tests with their unit-class character projections."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from math import factorial, gcd, isqrt, log, pi, prod, sin
import json

from check_clipped_cofactor_rows import coefficients
from check_cofactor_folded_band import detector
from check_cofactor_small_parts import power_sums
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def factors(value, least):
    result = []
    while value>1:
        p = least[value]
        result.append(p)
        while value%p==0:
            value //= p
    return result


def unit_modes(s_primes, n, r, a):
    # Unit inputs at every p|s. Sum the primitive character contributions at each conductor.
    unit_modulus = prod(s_primes)
    assert gcd(unit_modulus,a) == 1
    if any((n%p==0) != (r%p==0) for p in s_primes):
        return 0, {}
    terms = {1:1}
    size = 1
    for p in s_primes:
        if n%p==0:
            continue
        size *= p-1
        primitive = p-2 if (a*r-n)%p==0 else -1
        terms.update({p*f:k*primitive for f,k in list(terms.items())})
    assert sum(terms.values()) == size*int((n-a*r)%unit_modulus==0)
    return size, terms


def experiment(n, Z, low, high, mode_cut, full=False):
    M,H = iroot(n**3,5),iroot(n**4,5)
    X = n//(4*M)
    if not full and not (1<=low<=high<=Z**2 and Z<M and (high<=Z or low>Z)):
        raise ValueError("choose a range entirely in [1,Z] or (Z,Z²]")
    least = least_factors(2*M)
    mu,plus,minus = coefficients(2*M)
    weights = mu.copy()
    if not full:
        for a in range(M,2*M):
            if mu[a]:
                weights[a] += sum(mu[u]*mu[v] for u in range(1,Z+1) for v in range(1,Z+1)
                                  if a%(u*v)==0)
    denoms = []
    order = 13 if full else 9
    first_b = M if full else (9*M+4)//5
    for b in range(first_b,2*M):
        if not mu[b]:
            continue
        primes = factors(b,least)
        small = primes if full else [p for p in primes if p<=Z]
        s = prod(small)
        ell = b//s
        rough_sign = 1 if s<=Z else -1
        if not full and (not low<=s<=high or mu[ell]!=rough_sign):
            continue
        if not full:
            assert weights[b] == 2*rough_sign*mu[s]
        divs = [1]
        for p in primes:
            divs += [e*p for e in divs]
        denoms.append((b,s,ell,small,divs,[(M/b)**(2*k+1) for k in range(order+1)]))
    # The channels are raw, 1/s, unit principal and small primitive conductors including principal.
    channels = 6 if full else 4
    totals = [[[0.]*channels for _ in range(channels)] for _ in range(3)]
    physical = [[[0.]*channels for _ in range(channels)] for _ in range(3)]
    h1,h0 = power_sums(H,2*order),power_sums(H//2,2*order)
    checks = nonunit = candidates = 0
    truncation_bound = 0.
    direct = 0.
    for r in range(-X,2*X+1):
        if not r:
            continue
        moments = defaultdict(lambda:[[[0.]*channels for _ in range(order+1)] for _ in range(3)])
        raw_rows = []
        channel_masses = [[0.]*channels for _ in range(3)]
        for b,s,ell,small,divs,scale in denoms:
            g = gcd(r,ell)
            if n%g:
                continue
            q = ell//g
            start = M+(n//g*pow(r//g,-1,q)-M)%q
            rows = [[0.]*channels for _ in range(3)]
            for a in range(start,2*M,q):
                if not mu[a] or gcd(a,b)>1:
                    continue
                residue = n-a*r
                assert residue%ell==0
                hit = int((residue//ell)%s==0)
                units, terms = unit_modes(small,n,r,a)
                principal = (1/units) if units else 0.
                lower = sum(v for f,v in terms.items() if f<=mode_cut)/units if units else 0.
                if s<=30:
                    active = sum(1 for u in range(s) if gcd(u,s)==1 and (r*u-n)%s==0)
                    phi = sum(1 for u in range(s) if gcd(u,s)==1)
                    assert abs(principal-active/phi)<1e-12
                assert (sum(terms.values())==units*hit if units else hit==0)
                candidates += 1
                nonunit += gcd(n*r,s)>1
                if full and units:
                    # Summing modes at fixed gcd(f,n-ar) cancels every non-hit prime.
                    groups = defaultdict(int)
                    for conductor, value in terms.items():
                        groups[gcd(conductor,residue)] += value
                    for divisor,value in groups.items():
                        expected = hit*prod(p-2 for p in small if divisor%p==0)
                        assert value == expected
                values = [hit,1/s,principal,lower]
                if full:
                    values.extend([(hit-lower)*hit,(hit-lower)*(1-hit)])
                for j,factors_ in enumerate(((weights[a],weights[b]),
                                             (plus[a],plus[b]),(minus[a],minus[b]))):
                    weight = prod(factors_)*log(a)*log(b)
                    for k,value in enumerate(values):
                        rows[j][k] += weight*value
            if any(any(row) for row in rows):
                raw_rows.append((b,rows[0][0]))
                for masses,row in zip(channel_masses,rows):
                    for i,v in enumerate(row):
                        masses[i] += abs(v)
                for e in divs:
                    for model,row in zip(moments[e],rows):
                        for vec,scale_k in zip(model,scale):
                            for i,v in enumerate(row):
                                vec[i] += v*scale_k
        coeffs = []
        minimum_product = first_b**2
        argument = 2*pi*H*max(abs(r-1),abs(r-X))/minimum_product
        remainder = 2*(H-H//2)*X/minimum_product*argument**(2*order+2)/factorial(2*order+2)
        truncation_bound += remainder*max(v for masses in channel_masses for v in masses)**2
        for k in range(order+1):
            power_mean = (h1[2*k]-h0[2*k])/H**(2*k)*sum(((r-j)/X)**(2*k) for j in range(1,X+1))
            coeffs.append(2*(-1)**k/M**2*(2*pi*H*X/M**2)**(2*k)*power_mean/factorial(2*k))
        for e,alls in moments.items():
            for j,model in enumerate(alls):
                for cf,vec in zip(coeffs,model):
                    for i,u in enumerate(vec):
                        for k,v in enumerate(vec):
                            z = cf*mu[e]*u*v
                            totals[j][i][k] += z
                            if X/2<=r<=X:
                                physical[j][i][k] += z
        if n<=65536:
            for b,u in raw_rows:
                for d,v in raw_rows:
                    if gcd(b,d)>1:
                        continue
                    q = b*d
                    exact = 0.
                    for j in range(1,X+1):
                        t = pi*(r-j)/q
                        exact += (2*(H-H//2) if t==0 else
                                  (sin((2*H+1)*t)-sin((2*(H//2)+1)*t))/sin(t))/q
                    direct += u*v*exact
                    checks += 1
    norm = M*M*X
    if n<=65536:
        assert abs(direct-totals[0][0][0])<1e-9*norm
    def summarize(m):
        result = dict(actual=m[0][0]/norm,reciprocal=m[1][1]/norm,unit=m[2][2]/norm,
                    centered_both=(m[0][0]-2*m[0][2]+m[2][2])/norm,
                    above_cut_both=(m[0][0]-2*m[0][3]+m[3][3])/norm)
        if full:
            parts = [m[4][4]/norm, (m[4][5]+m[5][4])/norm, m[5][5]/norm]
            assert abs(sum(parts)-result["above_cut_both"]) < 1e-9
            result["high_by_missed_legs"] = parts
        return result
    return dict(n=n,full=full,Z=None if full else Z,s_range=None if full else [low,high],
                mode_cut=mode_cut,candidates=candidates,
                nonunit_candidates=nonunit,exact_comparisons=checks,
                issue_ratios=detector(n) if n<=65536 else None,
                entry_truncation_bound=truncation_bound/norm,
                central=[summarize(m) for m in totals],physical=[summarize(m) for m in physical])


def check_lifts(n):
    """Recover the full preimage of occupied (r,h,i,j) from the complementary product."""
    M = iroot(n**3,5)
    X = n//(4*M)
    mu,_,_ = coefficients(2*M)
    @lru_cache(maxsize=None)
    def divisors(m):
        small = [q for q in range(1,isqrt(m)+1) if m%q==0]
        return small + [m//q for q in reversed(small) if q*q!=m]
    def key(r,a,b,c,d):
        h,P,R = gcd(a,c),gcd(a,d),gcd(b,c)
        return r,h,(a//(h*P))*(c//(h*R)),(b//R)*(d//P)
    occupied = defaultdict(list)
    for r in range(-X,2*X+1):
        if r==0 or n%r==0:
            continue
        row = [(a,b) for a in range(M,2*M) if mu[a] and n!=a*r
               for b in divisors(abs(n-a*r)) if M<=b<2*M and mu[b] and gcd(a,b)==1]
        for a,b in row:
            for c,d in row:
                if gcd(b,d)==1:
                    occupied[key(r,a,b,c,d)].append((a,b,c,d))
    keys = sorted(occupied)
    selected = set(keys[::max(1,len(keys)//160)])
    selected.update(sorted(keys,key=lambda entry:len(occupied[entry]),reverse=True)[:20])
    orientations = max_t_count = negative_keys = max_lifts = 0
    for r,h,i,j in selected:
        g = gcd(n,j)
        assert r%g==0 and gcd(i*h,j)==1
        modulus = j//g
        bound = (n+4*M*abs(r))*j//M**2
        residue = (-(h*h*i*r*r//g)*pow(n//g,-1,modulus))%modulus
        first = -bound+(residue+bound)%modulus
        candidates = range(first,bound+1,modulus)
        max_t_count = max(max_t_count,len(candidates))
        recovered = []
        signs = set()
        for t in candidates:
            if not t:
                continue
            product = (n*t+h*h*i*r*r)//j
            if not product:
                continue
            for u in divisors(i):
                v = i//u
                for s in divisors(j):
                    ell = j//s
                    for magnitude in divisors(abs(product)):
                        for k in (magnitude,-magnitude):
                            P,rem_p = divmod(s*k-h*v*r,t)
                            R,rem_r = divmod(ell*(product//k)-h*u*r,t)
                            if rem_p or rem_r or min(P,R)<1:
                                continue
                            a,b,c,d = h*P*u,R*s,h*R*v,P*ell
                            if not all(M<=m<2*M and mu[m] for m in (a,b,c,d)):
                                continue
                            if gcd(a,b)*gcd(c,d)*gcd(b,d)!=1 or key(r,a,b,c,d)!=(r,h,i,j):
                                continue
                            assert (n-a*r)==b*k and (n-c*r)==d*(product//k)
                            signs.add(mu[a]*mu[b]*mu[c]*mu[d])
                            recovered.append((a,b,c,d))
        factor_counts = [len(divisors(x)) for x in (i,j)]
        assert all(count & (count-1)==0 for count in factor_counts)
        expected_sign = (-1)**sum(count.bit_length()-1 for count in factor_counts)
        assert sorted(recovered)==sorted(occupied[r,h,i,j]) and signs=={expected_sign}
        negative_keys += int(-1 in signs)
        max_lifts = max(max_lifts,len(recovered))
        orientations += len(recovered)
    return dict(n=n,occupied_keys=len(keys),tested_keys=len(selected),orientations=orientations,
                negative_keys=negative_keys,max_lifts=max_lifts,max_congruent_t_in_coarse_window=max_t_count)


def check_fixed_input_fibers():
    # Trial division makes the complete-divisor comparison independent of the character code.
    n = prod((2,3,5,7,11,13,17,19,23,29,31))
    M = iroot(n**3,5)
    X,T = n//(4*M),isqrt(31**3)
    small_primes = [p for p in range(2,isqrt(2*M)+1)
                    if all(p%t for t in range(2,isqrt(p)+1))]
    def squarefree_sign(a):
        sign = 1
        for p in small_primes:
            if p*p>a:
                break
            if a%p==0:
                a //= p
                if a%p==0:
                    return 0
                sign = -sign
        return sign if a==1 else -sign
    checked = choices = 0
    by_sign = [0,0]
    for f in range(17*M//(10*T),19*M//(10*T)):
        if any(f%p==0 for p in small_primes if p*p<=f):
            continue
        for r in range((X+1)//2,3*X//4+1):
            if gcd(r,n)>1 or r%f==0:
                continue
            a0 = M+(n*pow(r,-1,f)-M)%f
            for a in range(a0,2*M,f):
                if gcd(a,n)>1 or not (sign:=squarefree_sign(a)):
                    continue
                residual = n-a*r
                small = residual//f
                if not (0<small<M):
                    continue
                bs = [f*v for v in range((M+f-1)//f,(2*M-1)//f+1) if small%v==0]
                if not bs:
                    continue
                all_divs = set()
                for v in range(1,isqrt(residual)+1):
                    if residual%v==0:
                        all_divs.update((v,residual//v))
                assert bs == sorted(b for b in all_divs if M<=b<2*M)
                assert all(squarefree_sign(b)==1 and gcd(a,b)==1 for b in bs)
                by_sign[int(sign<0)] += 1
                choices += len(bs)
                checked += 1
                if checked==40:
                    return dict(n=n,M=M,X=X,fibers=checked,all_denominators=choices,
                                positive_and_negative_inputs=by_sign)
    raise AssertionError("failed to locate forty nonempty fibers")


def primorial_box(n):
    """The f and fu primitive components at b=fu, for large f and small prime u."""
    M,H = iroot(n**3,5),iroot(n**4,5)
    X = n//(4*M)
    least = least_factors(2*M)
    primes = [p for p in range(2,2*M) if least[p]==p]
    leftover = n
    z = 1
    for p in primes:
        if leftover%p:
            break
        leftover //= p
        z = p
    if leftover!=1:
        raise ValueError("expected a product of all distinct primes up to z")
    T = isqrt(z**3)
    first_b = (9*M+4)//5
    mu,_,_ = coefficients(2*M)
    partners = {}
    for f in primes:
        if not (13*M<=10*f*T<=19*M):
            continue
        us = range((first_b+f-1)//f,(2*M-1)//f+1)
        assert min(us)>z and max(us)<min(z*z,f)
        eligible = [u for u in us if gcd(u,n)==1]
        assert all(least[u]==u for u in eligible)
        if eligible:
            partners[f] = eligible
    order = 6
    high,low = power_sums(H,2*order),power_sums(H//2,2*order)
    results = [[0.]*4 for _ in range(3)]
    truncation = 0.
    large_hits = complete_hits = records = 0
    for r in range((X+1)//2,X+1):
        # For each mode record positive and negative inner Möbius weights separately.
        masses = {}
        for f,us in partners.items():
            if r%f==0:
                continue
            start = M+(n*pow(r,-1,f)-M)%f
            for a in range(start,2*M,f):
                if not mu[a]:
                    continue
                large_hits += 1
                residue = n-a*r
                for u in us:
                    if (r*a)%u==0:
                        continue
                    b = f*u
                    hit = int(residue%u==0)
                    complete_hits += hit
                    records += 1
                    weight = log(a)*log(b)
                    at_f = (f-2)/(f-1)/(u-1)
                    at_fu = at_f*((u-1)*hit-1)
                    assert abs(at_f+at_fu-hit*(f-2)/(f-1))<1e-12
                    row = masses.setdefault((f,u),[[0.,0.] for _ in range(3)])
                    for pair,value in zip(row,(at_f,at_f+at_fu,hit)):
                        pair[int(mu[a]<0)] += weight*value
        envelope = max((sum(sum(row[j]) for row in masses.values()) for j in range(3)),default=0)
        phase_bound = 2*pi*H*X/first_b**2
        truncation += 16*envelope**2*2*(H-H//2)*X/first_b**2*phase_bound**(2*order+2)/factorial(2*order+2)
        for k in range(order+1):
            scalar = (2*(-1)**k/M**2*(2*pi*H*X/M**2)**(2*k)/factorial(2*k)
                      *(high[2*k]-low[2*k])/H**(2*k)*sum(((r-j)/X)**(2*k) for j in range(1,X+1)))
            grouped = defaultdict(lambda:[[0.,0.] for _ in range(3)])
            for (f,u),row in masses.items():
                scale = (M/(f*u))**(2*k+1)
                for v in (1,f,u,f*u):
                    for accum,parts in zip(grouped[v],row):
                        for sign in range(2):
                            accum[sign] += scale*parts[sign]
            for v,rows in grouped.items():
                for result,(pos,neg) in zip(results,rows):
                    values = ((pos-neg)**2,pos**2+neg**2,16*pos**2,0.)
                    for i,value in enumerate(values):
                        result[i] += mu[v]*scalar*value
    norm = M*M*X
    return dict(n=n,z=z,M=M,X=X,T=T,conductors=len(partners),
                large_hits=large_hits,records=records,complete_hits=complete_hits,
                columns=["signed","same_inner_sign","plus","minus"],
                f_only=[v/norm for v in results[0]],f_and_fu=[v/norm for v in results[1]],
                actual=[v/norm for v in results[2]],entry_truncation_bound=truncation/norm)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument("targets",type=int,nargs="*",default=[32768,65536,2**20,30030*32])
    p.add_argument("--cutoffs",type=int,nargs=4,default=(7,2,7,2),metavar=("Z","LOW","HIGH","F"))
    p.add_argument("--full",action="store_true",help="project the original squarefree denominators on all of I")
    p.add_argument("--primorial",action="store_true",help="test the prime complementary-factor box on primorial targets")
    p.add_argument("--fibers",action="store_true",help="enumerate every divisor on forty fixed-input primorial fibers")
    p.add_argument("--lifts",action="store_true",help="independently invert the complementary-product formula")
    args=p.parse_args()
    if args.fibers:
        print(json.dumps(check_fixed_input_fibers()),flush=True)
    else:
        for n in args.targets:
            if args.lifts:
                result = check_lifts(n)
            elif args.primorial:
                result = primorial_box(n)
            else:
                result = experiment(n,*args.cutoffs,full=args.full)
            print(json.dumps(result),flush=True)
