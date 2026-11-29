# The signed rough ratio on almost all even targets

This is a paper calculation for the literal rough detector in the issue 9 handoff. For each even n take 1<m<n, (m,n)=1 and P⁻(m)³>n, where P⁻ is the least prime factor. Count each m once with weight Λ(n−m), including all reflected prime powers. Let P and S be the weighted prime and semiprime masses. A square is one semiprime. The common unsigned weight and the signed weight give U=P+S and B=S−P. A factorization version of this calculation would have to reproduce this counting measure on m. Unrestricted ordered factor pairs give a different measure. [Support and weighted identity](B012_BILINEAR_PARITY_ATTACK.md)

The deduction below gives, for each A>0, outside O_A(x/log^A x) even targets in [x,2x),

    S/P = log 2 + O(log log x / log x),
    B/U = (log 2−1)/(log 2+1) + O(log log x / log x).

In particular any fixed c<2/(1+log 2) works on this set for large x. A larger fixed c cannot work uniformly on this detector. The main term comes from the distribution of balanced semiprimes in arithmetic progressions and from the Fourier estimates for the actual shifted Mangoldt weights. The result permits exceptions for every x. None of these deductions has a Lean verdict.

## Balancing the semiprime and prime densities

Freeze z at either x^(1/3) or (2x)^(1/3). On m≤2x define

    k_z(t) = log(log t / log z − 1) for t>z², and 0 otherwise,
    g_z(m) = 1_{m=rs with z<r≤s both prime} − k_z(m) 1_{m prime}.

The continuous density of the first term at t>z² is k_z(t)/log t. Indeed its density integral is ∫ from z to √t of du/[u log u log(t/u)]. The substitution v=log u/log t gives the formula, with no factor of two because r≤s.

For any fixed K,A>0 and q≤log^K x, each reduced class b has cumulative g_z mass O_{K,A}(x/log^A x), uniformly up to y≤2x. To count the semiprimes, fix the smaller prime r in (z,√y] and count the larger prime s in [r,y/r], s≡b/r modulo q. Siegel–Walfisz gives the log-integral divided by φ(q) with total error O_A(x/log^A x), taking extra log powers before summing 1/r. Endpoint errors cost O(√x). The ordinary prime number theorem replaces the outer prime r by an integral with the same saving: on each dyadic r interval partially sum the decreasing nonnegative inner integral, bounded by O(y/r), against the prime counting error O_A(r/log^A x). Changing variables t=rs gives the density integral above. Partial summation of the nondecreasing bounded k_z against the prime count in class b gives the identical main term. Nonunit classes have zero mass once q<z. [Vaughan, Siegel–Walfisz and Bombieri–Vinogradov](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

Let hats denote unnormalized exponential sums on m≤2x. On major arcs q≤log^K x with |α−a/q|≤log^K x/(qx), the preceding cancellation and partial summation give |ĝ_z(α)|≪_{K,A}x/log^A x for every A. Off those arcs, Dirichlet approximation and Vaughan's bound for the Mangoldt sum give |Λ̂(α)|≪_A x/log^A x by taking K sufficiently large. Parseval, ΣΛ²≪x log x and Σ|g_z|²≪x/log x then give

    Σ_{x≤n<2x}|(Λ*g_z)(n)|² ≪_A x³/log^A x.

The last ℓ² count uses the prime number theorem and Σ_{z<r≤√(2x), r prime}1/r=O(1). Markov's inequality, with extra log powers in the input, bounds |(Λ*g_z)(n)| by x/log² x outside the claimed exceptional set, simultaneously for both z. [Montgomery and Vaughan, theorems 17.1 and 18.4](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

The same authors' unconditional mean-square theorem for ψ₂(n)=Σ_m Λ(m)Λ(n−m) gives ψ₂(n)≥(3/4)𝔖(n)n outside O_A(x/log^A x) even targets, where 𝔖(n) is their binary singular series, bounded below by an absolute positive constant on even n. Uniformly,

    ψ₂(n) ≤ (log n) P(n) + O(√n log² n + n^(1/3)log² n).

Deleting m=pʲ, j≥2, costs O(√n log² n) using Σ_{j≥2,pʲ≤n} log p≪√n log n. Deleting small primes costs O(n^(1/3)log² n). Deleting m prime with (m,n)>1 costs O(ω(n)log² n), absorbed above. Consequently P(n)≫x/log x on the retained targets.

For m≥x/log⁴ x both frozen k_z(m) equal log 2+O(log log x/log x). Smaller m have total reflected weight O(x/log³ x) even with no primality restriction. Removing (m,n)>1 from any convolution costs at most ω(n)log n times an absolute bound on the left coefficient: a contributing n−m=pʲ must then have base p|n, and its exponents contribute at most log n per p. Restoring the prime cutoff to the prime mass also costs O(n^(1/3)log n). The actual semiprime sum lies between the two frozen semiprime sums on the coprime domain. This sandwich is valid for the semiprime indicator itself, including squares and the strict cube-root endpoint. Substitution and division by P(n) prove the two ratios.

For the issue's matched controls the pointwise weights are w(m)(1±λ(m))/K. With the same support and multiplicities their signed masses are exactly +U and −U respectively. Replacing the reflected Mangoldt coefficients by these target-dependent measures breaks the convolution estimate used above.

## A conditional count of possible failures for a fixed saving

For even n, upper-bound the genuine U by sifting the sequence Λ(n−m) with primes ℓ<y, ℓ∤n, where D=n^(1/2)/log^C n and y=√D. The rough support survives the relaxed cutoff for large n. The density for a squarefree sieve divisor d is 1/φ(d). Bombieri–Vinogradov, with the maximum over reduced classes, controls the summed remainders at level D for the residue n modulo d, uniformly in n. The dimension-one upper linear sieve at log D/log y=2 gives F(2)=exp(γ). The product over eligible primes equals (1+o(1))exp(−γ)𝔖(n)/log y. This follows by factoring out ∏_{ℓ<y}(1−1/ℓ), with the usual twin-prime product and the factors for ℓ|n. Omitting the ℓ|n above y incurs relative error O(log n/y). The dimension-one product bound for sieve remainders is uniform because omitting primes only decreases the inverse local product. These give

    U(n) ≤ (4+o(1)) 𝔖(n)n/log n.

Thus ψ₂(n)≥(3/4)𝔖(n)n implies 2P/U≥3/8−o(1) and in particular B≤3U/4 for large n. Under **Dirichlet ERH**, the mean-square bound Σ_{n≤2x}|ψ₂(n)−𝔖(n)n|²≪x^(5/2)log⁵ x bounds the number of possible failures of this last inequality in [x,2x) by O(√x log⁵ x). This deduction counts targets with low weighted supply, so it also allows targets with a positive representation count below the required fraction. [Montgomery and Vaughan, theorem 18.7 and §21.3](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf) · [Vaughan, level of distribution with maximum over classes](https://personal.science.psu.edu/rcv4/Bombieri.pdf)

## What fails for a single target

The minor-arc integral of |Λ̂ ĝ_z| is of order x. Indeed Parseval for the inner product with a conjugate gives

    ∫ Λ̂(α) conjugate(ĝ_z(α)) dα = Σ_m Λ(m)g_z(m) = −(2 log 2+o(1))x.

Only prime squares can give a positive overlap. The prime terms give the displayed main term by the prime number theorem and the two ranges in m above. The major arcs have measure O(log^(2K) x/x), and |ĝ_z| has arbitrary logarithmic saving there after K is fixed. Their absolute contribution is o(x). Cauchy gives the matching O(x) upper bound over the whole circle. Taking the absolute product on the minor arcs therefore spends order x even though the error scale on the retained targets is x/log x or smaller. This lower bound is on the triangle inequality. The actual convolution at n retains the target phase e(−nα) and has no such lower bound here.

Run `python3 attack/src/check_rough_balanced_convolution.py`. It counts the moving strict cutoff by direct enumeration of reflected prime powers and compares extreme targets and endpoints against an independent detector. It checks the two frozen convolutions and the diagonal identity using discrete Fourier transforms. On the dyadic intervals starting at 1024, 4096 and 16384 all 512, 2048 and 8192 even targets had U>0. The maximum genuine ratios were −0.189932, −0.236022 and −0.247064, attained at 1238, 4412 and 23678. The finite runs supply no estimate on the exceptional targets at larger scales.
