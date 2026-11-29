"""Resolve the physical four-factor contribution by the sign of its small-prime parts."""
import json
import sys
from collections import defaultdict
from math import comb, factorial, gcd, log, pi, sin

from check_clipped_cofactor_rows import coefficients
from check_cofactor_switch_matching import least_factors
from check_parity_core_switch import iroot


def power_sums(stop, degree):
    totals = [stop]
    for k in range(1,degree+1):
        numerator = (stop+1)**(k+1)-1-sum(comb(k+1,j)*totals[j] for j in range(k))
        value, rem = divmod(numerator,k+1)
        assert rem == 0
        totals.append(value)
    return totals


def experiment(n, Z):
    M, H = iroot(n**3,5), iroot(n**4,5)
    X = n//(4*M)
    least = least_factors(2*M)
    mu = coefficients(2*M)[0]
    L, small = [0]*(2*M), [1]*(2*M)
    for j in range(M,2*M):
        if mu[j]:
            L[j] = mu[j]+sum(mu[u]*mu[v] for u in range(1,Z+1) for v in range(1,Z+1)
                             if j%(u*v)==0)
            rest = j
            while least[rest]<=Z and rest>1:
                small[j] *= least[rest]
                rest //= least[rest]
            if small[j]<=Z:
                assert L[j] == mu[small[j]]*(1+mu[rest])
            elif small[j]<=Z*Z:
                assert L[j] == mu[small[j]]*(mu[rest]-1)
    order = 5
    bins = 4  # rough, both small parts controlled with positive/negative sign, other
    matrix = [[0.]*bins for _ in range(bins)]
    direct_matrix = [[0.]*bins for _ in range(bins)]
    h0 = power_sums(H//2,2*order)
    h1 = power_sums(H,2*order)
    denoms = []
    for b in range((9*M+4)//5,2*M):
        if L[b] == 0 or gcd(b,n)>1:
            continue
        factors = [1]
        rest = b
        while rest>1:
            p = least[rest]
            factors += [d*p for d in factors]
            rest //= p
        denoms.append((b,factors,[(M/b)**(2*k+1) for k in range(order+1)]))
    norm = M*M*X
    error = 0.
    checked_pairs = 0
    for r in range((X+1)//2,X+1):
        coeffs = []
        for k in range(order+1):
            cm = (h1[2*k]-h0[2*k])/H**(2*k)*sum(((r-j)/X)**(2*k) for j in range(1,X+1))
            coeffs.append(2*(-1)**k/M**2*(2*pi*H*X/M**2)**(2*k)*cm/factorial(2*k))
        moments = defaultdict(lambda:[[0.]*bins for _ in coeffs])
        absolute = 0.
        hits = []
        for b,factors,scale in denoms:
            if gcd(r,b)>1:
                continue
            a = M+(n*pow(r,-1,b)-M)%b
            if a>=2*M or L[a]==0:
                continue
            w = L[a]*L[b]*log(a)*log(b)
            assert gcd(a,b)==1
            group = 0 if small[a]==small[b]==1 else 3 if max(small[a],small[b])>Z else 1 if w>0 else 2
            if group==0:
                assert w>0
            absolute += abs(w)
            hits.append((b,w,group))
            for e in factors:
                for k,row in enumerate(moments[e]):
                    row[group] += w*scale[k]
        angle = 2*pi*H*X/(1.8*M)**2
        error += absolute**2*2*(H-H//2)*X/(1.8*M)**2*angle**(2*order+2)/factorial(2*order+2)
        for e,arr in moments.items():
            for c,row in zip(coeffs,arr):
                factor = c*mu[e]
                for i,x in enumerate(row):
                    for j,y in enumerate(row):
                        matrix[i][j] += factor*x*y
        # Sum both signs of h geometrically for each j, independently of power moments.
        for b,w,i in (hits if n<=65536 else hits[:2]):
            for d,v,j in (hits if n<=65536 else hits[-2:]):
                q = b*d
                approx = sum(c*(M*M/q)**(2*k+1) for k,c in enumerate(coeffs))
                exact = 0.
                for t in range(1,X+1):
                    angle = pi*(r-t)/q
                    exact += (2*(H-H//2) if t==r else
                              (sin((2*H+1)*angle)-sin((2*(H//2)+1)*angle))/sin(angle))/q
                assert abs(approx-exact) < 1e-9
                checked_pairs += 1
                if n<=65536 and gcd(b,d)==1:
                    direct_matrix[i][j] += w*v*exact
    if n<=65536:
        assert all(abs(x-y)<1e-8*norm for row,check in zip(matrix,direct_matrix) for x,y in zip(row,check))
    rounded = [[round(x/norm,8) for x in row] for row in matrix]
    return dict(n=n,Z=Z,M=M,X=X,rough_positive_negative_other=rounded,
                normalized_total=sum(map(sum,matrix))/norm,normalized_taylor_error=error/norm,
                literal_kernel_checks=checked_pairs)


if __name__=='__main__':
    for n in map(int,sys.argv[1:] or (32768,65536,2**20,2**22,30030*128)):
        print(json.dumps(experiment(n,5)),flush=True)
