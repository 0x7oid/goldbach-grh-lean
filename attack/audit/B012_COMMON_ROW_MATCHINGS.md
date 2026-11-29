# Opposite signs on the same physical cofactor row

Fix an even n, M=⌊n^(3/5)⌋, X=⌊n/(4M)⌋, I=[M,2M), and J=[1.8M,2M). The test uses X/2≤r≤X and primes p∈J coprime to n. A vertex is a squarefree a∈I with p|n−ar. There is at most one a for a given p,r, and at most one p for a given a,r because 0<n−ar<M². Its positive weight is log(a)log(p). The genuine sign is −μ(a) since μ(p)=−1. This is the physical interval of the top cofactor shell, with its actual first-leg multiplicities. [Support and transfer of the shell cuts](B012_SHARP_SHELL_LOCALIZATION.md)

## What disjoint switches cover

Join two vertices a=ku and a′=kv when one multiplier is prime, the other is a product of two distinct primes, both are ≤K, and the two prime denominators differ by at most M/log M. The vertices have opposite Möbius signs. The edge preserves the physical residue r, and keeps the full complex harmonic to relative error O(1/log M) with the same admissible opposite leg. This uses the bounded derivative of the window with respect to log p on this interval. The two prime-anchored inner controls 1±λ each activate exactly one endpoint on the identical support.

The finite program constructs the full graph at each r. An augmenting-path matching terminates with a vertex cover of the same size, which the program checks against every edge. This certifies maximum **cardinality**. The weight covered and weight actually canceled are evaluated for that matching. For a separate comparison, two sorted lists of prime denominators can be matched by proximity alone: discard a first entry too small to match the other list, otherwise pair the two first entries. An exchange of crossed matched pairs establishes maximum cardinality for this distance threshold. With arbitrary splitting of weights and no structural restriction the cancellable physical weight is exactly twice the smaller sign mass.

```sh
python3 attack/src/check_cofactor_switch_matching.py
```

At n=2²⁸ there were 175,582 squarefree vertices across 294 rows. The fractions below refer to the entire absolute weight of these vertices.

| K | Disjoint pairs | Covered weight | Canceled weight | Weight with no edge |
|---:|---:|---:|---:|---:|
| 16 | 334 | 0.003796 | 0.003765 | 0.996204 |
| 64 | 1,697 | 0.019294 | 0.019116 | 0.980290 |
| 256 | 5,764 | 0.065547 | 0.064938 | 0.929209 |
| 1,024 | 13,740 | 0.156289 | 0.154831 | 0.817238 |

At this target, dropping the common-factor restriction while keeping the proximity condition covered 0.970191 of the weight. The unrestricted fractional cancellation ceiling was 0.970294. Across the six targets the results are finite observations. The existence of opposite signs after observing the exact inputs cannot substitute for an arithmetic lower bound on the number or weight of partners.

## A uniform obstruction for bounded multipliers

On paper, for every fixed ε>0 with 0<ε<1/12 and 2≤K≤M^(1/12−ε), put z₀=max(2K,log³ M). For large n, uniformly in the even target there are

    ≫_ε MX/(log M · log z₀)

squarefree vertices whose least prime factor exceeds K. Such a vertex cannot lie on any common-k switch with both multipliers ≤K, even allowing arbitrary squarefree multipliers of either sign. A multiplier greater than one would divide a. The multiplier one could only be replaced by an integer ≥2, which takes a outside I.

For the count, fix p and impose e|a first. In the variables a=e t and r there is a modular hyperbola tr≡n/e modulo p. For e≤D=M^(1/6−ε) it has

    |I| · #{r} /(p e) + O(√p log² p+1)

points in the rectangle, uniformly in e and n. Here e<p is a unit, and the two interval lengths are less than p. Fourier completion in each variable gives this error by the Weil bound, including endpoint rounding. The total remainder through D is O(D√M log² M)=o(X/log M). The local density is 1/e. The lower dimension-one linear sieve up to z₀ has positive lower function uniformly since log D/log z₀ stays above 2 by a fixed amount (the factor 2 in z₀ is harmless). Mertens' product therefore gives ≫X/log z₀ rough hits per eligible prime. The prime number theorem gives ≫M/log M such primes. To impose squarefreeness, count after summing over p: each fixed a,r has at most one eligible p, so all a divisible by a square s² with s≥z₀ cost O(X(M/z₀+√M)). This is negligible since z₀≥log³ M. Sifting primes <z₀ also excludes every prime ≤K. [Chan and Shparlinski, modular hyperbola estimate and completion](https://www.impan.pl/shop/en/publication/transaction/download/product/83339) · [Montgomery and Vaughan, §21.3, lower linear sieve](https://personal.science.psu.edu/rcv4/Vol2/Vol2.pdf)

Write D₀(r) for the surviving count. Cauchy gives Σ_r D₀(r)² ≫ M²X/(log² M log² z₀). The equal-prime diagonal costs at most O(MX/log M). The fixed power determinant and gcd cuts in the preceding audit cost o(M²X/log⁴ M) in counts. On the physical prime-denominator box the top-shell real kernel is bounded below by a positive constant and each four-log product is ≫log⁴ M. Therefore the absolute cost of the surviving pairs of isolated vertices, normalized by M²X, is at least

    ≫_ε (log M/log z₀)².

For every subpower multiplier bound K=M^o(1) this tends to infinity. Even K=M^(1/12−ε) leaves an absolute cost of order at least the comparison scale. This is a lower bound for charging unmatched entries absolutely. Their **signed** contribution could still be small.

## A sum that retains the denominator ordering

Write W_r(u)=Σ_{p≤u} μ(a)log(a)log(p) on this prime box, and set

    D_r = |W_r(2M)| + M⁻¹ ∫_J |W_r(u)| du.

Twice applying summation by parts, once on each denominator, bounds the absolute signed prime-pair sum for this r by O(D_r²) before removing equal primes. Indeed the kernel K_{pq}(r) and its derivatives in log p, log q through mixed order (1,1) are uniformly bounded since |h(r−j)|≪M². Endpoint terms give the first summand in D_r. The equal-prime diagonal costs O(MX log⁴ M) over r. Thus Σ_r D_r²=o(M²X) would suffice on this physical prime box. At n=2²⁸ the actual row-square and the squared bound statistic, divided by M² times the number of rows, were 0.000847 and 0.001060. The two anchored controls' row-squares were 0.593512 and 0.604934 on the identical squarefree support. A pointwise-in-n bound for the genuine statistic is missing. The original issue uses different controls on m, with exact ratios +1 and −1. [Direct signed-margin calculation](B012_ROUGH_MAJOR_ARCS.md)
