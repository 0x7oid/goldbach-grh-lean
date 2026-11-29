"""Compare a relaxed divisor row with its exact complementary-divisor enumeration."""
from collections import Counter
from math import gcd, lcm, log, pi, cos
import json
import sys

from check_clipped_cofactor_rows import coefficients
from check_cofactor_folded_band import detector, frequency_kernel
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def experiment(n, bounds):
    if n < 128 or n % 2:
        raise ValueError("choose an even target of at least 128")
    M, H = iroot(n**3,5), iroot(n**4,5)
    X = n//(4*M)
    box = range(M,2*M)
    mu, plus, minus = coefficients(2*M)
    true_rows = {b:[0.]*b for b in box}
    for a in box:
        for b in box:
            if gcd(a,b) == 1:
                true_rows[b][n*pow(a,-1,b)%b] += mu[a]*log(a)
    results = []
    for Z in bounds:
        small, large = [0]*(2*M), [0]*(2*M)
        coeff = Counter()
        for u in range(1,2*M):
            for v in range(1,(2*M-1)//u+1):
                val = mu[u]*mu[v]
                if u <= Z and v <= Z:
                    coeff[u*v] -= val
                    out = small
                    val = -val
                elif u > Z and v > Z:
                    out = large
                else:
                    continue
                for b in range(u*v,2*M,u*v):
                    out[b] += val
        assert all(mu[b] == small[b]+large[b] for b in box)
        assert all(large[b] == 0 for b in box if all(b%j for j in range(2,iroot(b,2)+1)))
        for b in box:
            if not mu[b]:
                small[b] = large[b] = 0
        counters = Counter()
        for r in range(-8*X,8*X+1):
            direct = sum(small[b]*log(b)*true_rows[b][r%b] for b in box)
            switched = 0.
            for a in box:
                residual = n-a*r
                if not mu[a]:
                    continue
                if residual == 0:
                    counters["zero_residual"] += 1
                    switched += mu[a]*log(a)*sum(small[b]*log(b) for b in box if gcd(a,b)==1)
                    continue
                for k_abs in range(1,abs(residual)//M+1):
                    k = k_abs if residual>0 else -k_abs
                    if residual%k:
                        continue
                    b = residual//k
                    if b not in box:
                        continue
                    sieve = sum(mu[j] for j in range(1,iroot(b,2)+1) if b%(j*j) == 0)
                    assert sieve*sum(coef for t,coef in coeff.items() if b%t == 0) == small[b]
                    # Insert the gcd cut by divisors common to a,b. Each also divides n.
                    gcd_sum = sum(mu[z] for z in range(1,gcd(a,b)+1)
                                  if a%z == b%z == n%z == 0)
                    assert gcd_sum == (gcd(a,b)==1)
                    switched += mu[a]*log(a)*small[b]*log(b)*gcd_sum
                    counters["positive_k" if k > 0 else "negative_k"] += 1
            assert abs(direct-switched) < 1e-8*max(M,abs(direct))
        long_rows = {b:[0.]*b for b in box}
        for a in box:
            for b in box:
                if gcd(a,b) == 1:
                    long_rows[b][n*pow(a,-1,b)%b] += large[a]*log(a)
        for r in range(-3*X,3*X+1):
            if not r:
                continue
            for k in range(-8*X,8*X+1):
                if not k:
                    continue
                possible = [a for a in box if
                            (M*k <= n-a*r < 2*M*k if k>0 else 2*M*k < n-a*r <= M*k)]
                if not possible:
                    continue
                for A in range(1,Z*Z+1):
                    for B in range(1,Z*Z+1):
                        common = gcd(A*r,B*k)
                        count = sum(a%A == 0 and (n-a*r)%(B*k) == 0 for a in possible)
                        period = A*B*abs(k)//common
                        assert (count == 0 if n%common else
                                abs(count*period-len(possible)) <= period)
                        counters["progression_tests"] += 1
                for s in range(1,Z*Z+1):
                    z = next((d for d in (3,2) if n%d == 0),1)
                    # Include a square-divisibility constraint on each side.
                    fixed_a = lcm(z,4 if r%2 else 1)
                    B = lcm(s,z,9 if k%3 else 1)
                    primes_in_modulus = fixed_a*B*abs(k)
                    # Split each Mobius input into primes inside and outside z B k.
                    direct_main = split_main = 0.
                    for u in range(1,Z+1):
                        for v in range(1,Z+1):
                            A = lcm(u*v,fixed_a)
                            common = gcd(A*r,B*k)
                            if n%common == 0:
                                direct_main -= mu[u]*mu[v]*common/A
                    parts = {}
                    for u in range(1,Z+1):
                        if mu[u]:
                            e = gcd(u,primes_in_modulus)
                            assert gcd(u//e,primes_in_modulus) == 1
                            parts[e] = parts.get(e,0.)+mu[u//e]/(u//e)
                    for e,left in parts.items():
                        for f,right in parts.items():
                            A0 = lcm(e*f,fixed_a)
                            common = gcd(A0*r,B*k)
                            if n%common == 0:
                                assert (fixed_a*gcd(B*k,n))%e == (fixed_a*gcd(B*k,n))%f == 0
                                split_main -= mu[e]*mu[f]*left*right*common/A0
                    assert abs(direct_main-split_main) < 1e-9
        shell = [0.]*4
        by_long_count = [0.]*5
        for b in box:
            for d in range(b+1,2*M):
                if gcd(b,d) != 1:
                    continue
                q = b*d
                kernel = frequency_kernel(q,H//2+1,H,X)
                inner = [[0.,0.],[0.,0.]]
                for r,kw in enumerate(kernel):
                    i,j = r%b, r%d
                    lb,ld = long_rows[b][i],long_rows[d][j]
                    sb,sd = true_rows[b][i]-lb,true_rows[d][j]-ld
                    inner[0][0] += kw*sb*sd
                    inner[0][1] += kw*sb*ld
                    inner[1][0] += kw*lb*sd
                    inner[1][1] += kw*lb*ld
                weight = 2*log(b)*log(d)
                base = weight*sum(map(sum,inner))
                factors = (mu[b]*mu[d],small[b]*small[d],
                           small[b]*large[d]+large[b]*small[d],large[b]*large[d])
                for i,val in enumerate(factors):
                    shell[i] += base*val
                for i,outer_b in enumerate((small[b],large[b])):
                    for j,outer_d in enumerate((small[d],large[d])):
                        for u,row in enumerate(inner):
                            for v,component in enumerate(row):
                                by_long_count[i+j+u+v] += weight*outer_b*outer_d*component
        assert abs(shell[0]-sum(shell[1:])) < 1e-8*max(1,abs(shell[0]))
        assert abs(shell[0]-sum(by_long_count)) < 1e-8*max(1,abs(shell[0]))
        results.append(dict(Z=Z,full_short_short_mixed_long_long=[s/(M*M*X) for s in shell],
                            by_number_of_long_inputs=[s/(M*M*X) for s in by_long_count],
                            switch_counts=dict(counters),
                            nonzero_long_denominators=sum(large[b]!=0 for b in box),
                            control_identity_failures=[sum(w[b]!=small[b]+large[b] for b in box)
                                                       for w in (plus,minus)]))
    ratios = detector(n)
    assert ratios[1:] == [1.,-1.]
    return dict(n=n,M=M,X=X,issue_ratios=ratios,boxes=results)


def physical(n):
    M, H = iroot(n**3,5), iroot(n**4,5)
    X = n//(4*M)
    least = least_factors(2*M)
    mu,plus,minus = coefficients(2*M)
    Z = max(2,iroot(M,12))
    long_coeff = [0]*(2*M)
    for j in range(M,2*M):
        if not mu[j]:
            continue
        short_sum = sum(mu[u]*mu[v] for u in range(1,Z+1) for v in range(1,Z+1) if j%(u*v)==0)
        long_coeff[j] = mu[j]+short_sum
        small, rest = 1,j
        while rest > 1 and least[rest]<=Z:
            small *= least[rest]
            rest //= least[rest]
        if small <= Z:
            assert long_coeff[j] == mu[small]*(1+mu[rest])
    def rough_semiprime(m):
        p = least[m]
        return p>Z and mu[m]==1 and least[m//p]==m//p
    denominators = [b for b in range((9*M+4)//5,2*M) if n%b and gcd(n,b)==1 and rough_semiprime(b)]
    det_cut, gcd_cut = iroot(n**3,10), iroot(n,10)
    pairs = vertices = 0
    unweighted_kernel_lower = 0.
    for r in range((X+1)//2,X+1):
        hits = []
        for b in denominators:
            if gcd(r,b)>1:
                continue
            a = M+(n*pow(r,-1,b)-M)%b
            if a >= 2*M or not rough_semiprime(a):
                continue
            assert (a*r-n)%b==0 and gcd(a,b)==1
            assert (long_coeff[a],long_coeff[b],plus[a],plus[b],minus[a],minus[b])==(2,2,2,2,0,0)
            hits.append((a,b))
        vertices += len(hits)
        for i,(a,b) in enumerate(hits):
            for c,d in hits[:i]:
                if gcd(b,d)>1 or a==c or abs(a*d-b*c)<=det_cut or gcd(a,c)>gcd_cut:
                    continue
                q = b*d
                angle = 2*pi*H*max(r-1,X-r)/q
                assert angle < pi/2
                kernel_lower = 2*(H-H//2)*X*cos(angle)/q
                unweighted_kernel_lower += 2*16*log(a)*log(b)*log(c)*log(d)*kernel_lower
                pairs += 2
    return dict(n=n,M=M,X=X,Z=Z,vertices=vertices,ordered_pairs_after_cuts=pairs,
                normalized_semiprime_contribution_at_least=unweighted_kernel_lower/(M*M*X))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--physical']:
        for n in map(int,sys.argv[2:] or (2**20,2**22)):
            print(json.dumps(physical(n)),flush=True)
    else:
        for n in map(int,sys.argv[1:] or (240,510,1024)):
            print(json.dumps(experiment(n,(2,3))),flush=True)
