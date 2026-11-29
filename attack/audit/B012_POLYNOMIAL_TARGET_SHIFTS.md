# The signed error between one center and polynomially shifted targets

Write P and S for the genuine rough prime and semiprime masses with the original unit, cube-root, multiplicity and reflected Λ weights. The pointwise requirement at c=1/4 is 7P(n)−S(n)≥0. This paper argument estimates averages over other targets while keeping the center explicit. [Short-interval estimate and local Fourier input](B012_ROUGH_LOCAL_WINDOWS.md)

## Fixed polynomial targets

For a fixed integer polynomial F of degree k with positive leading coefficient, put N^(1/k)≤u≤N^(1/k)+H, N^(1/(3k)+ε)≤H≤N^(1/k). At even targets F(u), except for O_{A,F,ε}(H/log^A N) indices, the original ratio S/P is log 2+O_F(log log N/log N). This is an unconditional deduction from the estimates in Perelli's proof and the reduced-class prime and semiprime means. Perelli proves a mean square for the two-prime Goldbach function with logarithms. His estimates (5)–(25) bound the supremum over minor-arc ξ of ∫_{minor}|Λ̂(α)|² |K(α−ξ)|dα by O_A(HN/log^A N), where K is the exponential sum on these polynomial values and the prime sum is cut at a sufficiently large fixed multiple of N. For any second input A the mixed minor-arc mean square is at most this last bound times ‖A‖₂². Expand the square and use 2|Â(α)Λ̂(α)Â(ξ)Λ̂(ξ)|≤|Â(α)Λ̂(ξ)|²+|Â(ξ)Λ̂(α)|². [Perelli, Theorem 1 and §2](https://content.ems.press/assets/public/full-texts/serials/rmi/12/2/5197/online/10.4171-rmi-205.pdf)

For details freeze the lower cutoff first at each endpoint of the range of F(u)^(1/3), which consists of constant multiples of N^(1/3). The nonnegative prime and semiprime masses may be sandwiched separately. For a frozen z take the left discrepancy g_z(m)=1_{m=rs, z<r≤s primes}−k_z(m)1_{m prime}, with k_z(v)=log(log v/log z−1) for v>z², zero below. For polylogarithmic moduli the count up to each endpoint has reduced-class discrepancy O_B(N/log^B N) and the total mean of g_z is of the same size. This follows from Siegel–Walfisz on the two prime factors in the density convolution, with the square counted once; the continuous semiprime density is k_z(v)/log v. The lower limit z is a fixed power, and errors can save as many logs as needed. The nonunit classes of g_z are empty. Partial summation therefore handles the small rational arcs through log^B N and frequency offsets up to log^B N/N. Combine this with the mixed minor-arc bound for A=g_z and Chebyshev. On v>N/log^C N, k_z(v)=log 2+O_F(log log N/log N); the initial segment costs O(N/log^(C−1)N). Finally P≫N/log N on the nonexceptional even targets by Perelli's Theorem 1 for Λ*Λ, discarding prime powers or prime arguments below z and dividing by an upper log. Omitting nonunit m costs O(log²N) in each genuine convolution. All estimates here allow an exceptional value. [Density calculation](B012_ROUGH_RATIO_MEAN.md)

## A sparse average near every center under Dirichlet ERH

There is a different conclusion for *every* sufficiently large even n, concerning the offsets rather than the center. Fix k≥2, set h=⌈exp(log n/log log n)⌉, v₀=log n/(log log n)² and let W be the product of primes through v₀. Write t_j=n+Wj^k, 1≤j≤h. Under Dirichlet ERH the mean of the actual 7P(t_j)−S(t_j) is (7−log 2+o(1))J, uniformly in n, J=𝔖(n)n/log n.

Here is a proof. Put Q=⌊h^(1/8)⌋ and truncate on [1,2n]. Write E=Λ−T_Q, T_Q(v)=Σ_{q≤Q}μ(q)c_q(v)/φ(q). For L=n^o(1) the estimate (1) of the short-interval note gives, on every arc of length 1/L,

    ∫ |Ê|² ≪ n [log² n/√L + Q⁴/L + (log log n)²/Q²] + n^o(1).

In its proof the lower endpoints and the clipped windows only cost a fixed power of Q,L and log n. This extension uses the same total progression variance under Dirichlet ERH. Also ‖E‖₂²≪n log^C n: distinct reduced frequencies in T_Q are separated by Q^(−2), their absolute coefficient sum is O(Q), and only matching frequencies contribute to the diagonal main term. [Local estimate (1)](B012_ROUGH_LOCAL_WINDOWS.md) · [Goldston and Yıldırım, equations (1.1)–(1.4)](https://doi.org/10.4153/CJM-1998-031-9)

Use K(θ)=Σ_j e(t_j θ). Choose b=1/16, L≈h^(k−b). Except where Wθ is within O(1/(qL)) of a fraction with q≤h^b, Weyl's inequality gives |K|/h≪h^(−b/2^k): Dirichlet approximation through L gives h^b<q≤L, and the usual arbitrarily small h-power in Weyl is absorbed. On the remaining O(W h^(2b)) arcs of individual length O(1/L) use |K|≤h and the local bound. Apply the expanded square inequality above to any frozen input A on all frequencies. The mean of |A*E(t_j)|² is bounded by

    ‖A‖₂² [h^(−b/2^k) ‖E‖₂² + O(W h^(2b)) sup_{|I|≈1/L}∫_I |Ê|²].

Here W=h^o(1), k≥2. Every term saves a power of h, even after log factors. The same argument with h a sufficiently high power of log n gives any prescribed fixed log saving for fixed k and W≤h^(1/32), without the large wheel conclusion. [Polynomial differencing estimate](https://content.ems.press/assets/public/full-texts/serials/rmi/12/2/5197/online/10.4171-rmi-205.pdf)

For Q=n^o(1), prime and semiprime frozen profiles have equal mass across reduced classes up to errors O(n^(5/6+o(1))) per class under ERH. For semiprimes, sum over the smaller prime p≤√n, counting the other up to x/p with square-root error, then replace that remaining one-prime main sum by its integral using the prime number theorem under RH. All p≥z≈n^(1/3); integrating the outer prime error against the n/p weight costs O(n z^(−1/2)log^C n). Nonunit classes are empty. The error still saves a power after any fixed power of Q. Summing Ramanujan sums gives the same truncated singular series 𝔖_Q(t_j) for both profiles times their ordinary mass integrals, of size (1+o(1))n/log n and (log 2+o(1))n/log n respectively.

For these even targets 𝔖_Q(t_j)=(1+o(1))𝔖(n), uniformly. In the absolutely summed Euler product for 𝔖(t), the total absolute mass is O(𝔖(t)) because only primes outside t can contribute a negative factor, and those magnitudes are square-summable in the Euler product. The normalized first log q moment is O(log log n): primes dividing t contribute at most Σ_{p|t}(log p)/p, bounded by splitting at log²n, and the others have a convergent series. The absolute tail relative to 𝔖(t) is thus O(log log n/log Q). Finally the primes through v₀ divide t_j exactly when they divide n. The sum of 1/p over larger prime divisors is o(1) uniformly, by Mertens up to log²n with a sharper split at log n (between v₀ and log n the reciprocal prime sum is o(1), above log n use the number of such divisors ≤log(2n)/log log n). This compares the full singular series. The nonnegative cutoff sandwich or the freezing error below now gives the stated average on the actual issue weights. [Prime and semiprime major terms](B012_ROUGH_MAJOR_ARCS.md)

Freeze A_n(m) at 7 on primes m>n^(1/3), −1 on products of two primes both >n^(1/3), and zero elsewhere, with 1<m<n and without the gcd mask. Each shift is n^o(1); the cube-root cutoff crosses at most one integer. The affected left prime/semiprime entries weigh O(n^(2/3)log n); the moving upper endpoint costs O(W h^k log n) and removing the unit mask on physical Λ costs O(log² n). Thus, on paper under ERH,

    7P(n)−S(n) = (7−log 2+o(1))J
        − Σ_m A_n(m) [ h⁻¹ Σ_{j≤h} Λ(n−m+Wj^k) − Λ(n−m) ].

The one-sided upper bound on this signed difference by (7−log 2−ε)J, for some fixed ε>0 at every sufficiently large even n, remains unproved. The premise is that all shifted right inputs are translates of the very same Λ. On a finite replay the frozen jump was +1080.9913 at n=4096 and −34083.8674 at n=30030 for the recorded quadratic shifts. Each original parity control still gives its exact ratio at each target. The discrete Fourier replay at targets 130,136,146 had direct energy 9497.65329 and mixed Schur upper bound 495633.83995, with zero padding to prevent wrap-around. Neither equality of the average with its main term nor the Fourier inequality supplies the missing bound at the center.

## Reproducible finite checks

Run these Python blocks independently from the repository root. Each block uses only the standard library and the existing repository arithmetic routines. The checks assert finite identities. All asymptotic estimates above are paper arguments.

### shifted_margin.py

```python
"""Compare the exact signed jump, a direct convolution at the shifts, and the physical controls."""
from math import gcd,log,prod
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays
from check_parity_core_switch import iroot
def run(n,W,H,k):
    shifts=[W*j**k for j in range(1,H+1)]
    top=n+max(shifts);sp=least_factors(top)
    lam=[0.]*(top+1)
    for p in range(2,top+1):
        if sp[p]==p:
            v=p
            while v<=top:lam[v]=log(p);v*=p
    def profile(m,z):
        if m<2 or sp[m]**3<=z:return 0
        if sp[m]==m:return 7
        q=m//sp[m]
        return -1 if sp[q]==q else 0
    def sig(n):
        if n%2:return 0.
        ps=set()
        while n>1:ps.add(sp[n]);n//=sp[n]
        return prod((p-1)/(p-2) for p in ps if p>2)
    left=[profile(m,n) for m in range(n)]
    center=sum(left[m]*lam[n-m] for m in range(2,n))
    physical=[];frozen=[]
    for h in shifts:
        v=n+h;_,classes,controls=arrays(v)
        assert controls==[1.,-1.]
        mgn=sum((7 if s==1 else -1)*lam[v-m] for m,s in enumerate(classes) if s)
        physical.append(mgn)
        frozen.append(sum(left[m]*lam[v-m] for m in range(2,n)))
    jump=sum(left[m]*(sum(lam[n+h-m] for h in shifts)/H-lam[n-m]) for m in range(2,n))
    assert abs(sum(frozen)/H-center-jump)<1e-6
    print(n,W,H,k,'frozen center and jump',round(center,4),round(jump,4),'largest physical/freezing difference',
          round(max(abs(x-y) for x,y in zip(physical,frozen)),4),'singular ratios',
          [round(sig(n+h)/sig(n),4) for h in shifts], 'controls +1,-1')
if __name__=='__main__':
    for pars in [(4096,6,5,2),(30030,30,5,2),(10010,30,3,3)]:run(*pars)
```

### shift_kernel.py

```python
"""Check the mixed Fourier second moment for a sparse polynomial target family."""
from cmath import exp
from math import gcd,log,pi
import sys
sys.path.insert(0,'attack/src')
from check_cofactor_switch_matching import least_factors
from check_rough_unit_rotations import arrays

def run(n,W,h,k,Q):
    ts=[n+W*j**k for j in range(1,h+1)]
    top=max(ts); size=2*top+1; sp=least_factors(top)
    A=[0.]*(top+1)
    for m in range(2,n):
        if sp[m]**3>n:
            if sp[m]==m:A[m]=7
            elif sp[m//sp[m]]==m//sp[m]:A[m]=-1
    E=[0.]*(top+1)
    for p in range(2,top+1):
        if sp[p]!=p:continue
        z=p
        while z<=top:E[z]+=log(p);z*=p
    for q in range(1,Q+1):
        ell=q;fs=[]
        while ell>1:fs.append(sp[ell]);ell//=fs[-1]
        if len(fs)!=len(set(fs)):continue
        unit=[a for a in range(q) if gcd(a,q)==1]
        for t in range(1,top+1):
            cq=sum(exp(2j*pi*a*t/q) for a in unit)
            assert abs(cq.imag)<1e-8
            E[t]-=(-1)**len(fs)*round(cq.real)/len(unit)
    roots=[exp(2j*pi*j/size) for j in range(size)]
    def transform(v):return [sum(w*roots[t*j%size] for t,w in enumerate(v)) for j in range(size)]
    F,G=transform(A),transform(E)
    K=[sum(roots[-j*t%size] for t in ts) for j in range(size)]
    direct=sum(sum(A[m]*E[t-m] for m in range(1,n))**2 for t in ts)
    kernel=sum(F[j]*G[j]*(F[l]*G[l]).conjugate()*K[(j-l)%size] for j in range(size) for l in range(size))/size**2
    schur=sum(abs(f)**2 for f in F)/size*max(sum(abs(G[j])**2*abs(K[(j-l)%size]) for j in range(size))/size for l in range(size))
    assert abs(kernel-direct)<1e-7*max(1,direct) and direct<=schur+1e-7
    assert all(arrays(t)[2]==[1.,-1.] for t in ts)
    print(n,'targets',ts,'direct energy and Schur upper bound',round(direct,5),round(schur,5),'controls +1,-1')
if __name__=='__main__':
    run(128,2,3,2,5);run(256,2,3,3,7)
```
