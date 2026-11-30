# B-012 — composite Liouville pairs just below the cube-root cutoff

Let `N` be even and large, `1≤D≤N^(1/24)`, and `z=N^(1/3)/D`.
Count ordered pairs `a+b=N` with `a,b>1`, Liouville signs both −1, and
all prime factors of both entries at least `z`. Let `M_z(N)` be their
number and `C_z(N)` the number for which at least one entry is composite.
The following bound is a paper deduction, unconditional and uniform in
`D` in this range.

```text
C_z(N) ≪ S(N) N (1+log D)^2 / (log N)^4,
S(N) = 2 ∏_{p>2} (1−1/(p−1)^2) ∏_{p>2, p|N} (p−1)/(p−2).
```

The constant is absolute. Earlier notes give an angular
`O(δ²) S(N)N/log² N` bound with a fixed exponent `1/3−δ`. The estimate
above is uniform when `D` is fixed or changes with `N), including when
the exponent difference `log(D)/log(N)` tends to zero.
[Earlier fixed-exponent estimate](B012_LEAST_PRIME_LINES.md)

## Derivation

1. Each negative-sign composite on this support has exactly three prime
   factors counted with multiplicity. Five would give a product at least
   `z^5>N`, and the factor count is odd. Write the triple as `p≤q≤r`.
   The inequality `z*q²≤N` gives `p,q∈[z,Y]` with
   `Y=(N/z)^(1/2)=N^(1/3)*D^(1/2)`.
   Lean checks the triple and middle-factor bound for natural cutoffs.
   For a real cutoff, use its ceiling.
2. Fix `p,q` in this band. The remaining prime `r` lies in
   `[1,X]` with `X=N/(pq)`. Both `r` and `N-pqr` avoid every prime below
   `z`. For primes `ℓ≤X^(1/10)`, both `p,q` exceed `ℓ`, since
   `N^(7/24)≤X≤N^(5/12)` and `z≥N^(7/24)`.
   Thus there is exactly one forbidden class for `r` modulo `ℓ` when
   `ℓ|N`, and exactly two otherwise. In particular the density at 2 is
   1/2.
3. The dimension-two Selberg upper bound gives
   `O(S(N) X/log² X)` on this interval, uniformly in `p,q,N`. For an
   explicit justification take Selberg parameter `R=X^(1/10)` and sieve
   primes through `U=R^α` for a small absolute `α>0`. Write
   `g(ℓ)=ν(ℓ)/ℓ` for the forbidden density and `h(ℓ)=g(ℓ)/(1−g(ℓ))`.
   On squarefree divisors of the product of these primes give each
   divisor weight proportional to `h(d)`. The mean of `log d` under
   those weights is `Σ g(ℓ)log ℓ≪log U`, at most
   `(log R)/2` for small enough `α`. Hence at least half of the total
   weight lies at `d≤R). The total weight is `∏(1−g(ℓ))^(-1)` and the
   corresponding reciprocal is `≪ S(N)/log² U` by Mertens' product.
   For a squarefree modulus the counting remainder is at most
   `2^ω(d)`, by CRT and interval counting. The Selberg remainder is
   therefore at most `Σ_{d≤R²} τ₆(d)≪R²(1+log R)^5`, negligible
   on the required scale. No prime-progression hypothesis enters.
4. Sum the result over `p,q∈[z,Y]` and double it to allow the composite
   on either side. Partial summation and the Chebyshev bound for
   `π(x)` give
   `Σ_{z≤p≤Y} 1/p≪(1+log(Y/z))/log z≪(1+log D)/log N`.
   Together with `log X≍log N`, this proves the bound. Repeated prime
   factors are included. Counting some pairs twice only increases this
   upper bound.

[Selberg upper-bound sieve, Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

## Consequences for the search

For fixed `D>1`, composite-bearing pairs cost two extra powers of
`log N` compared with the conjectured prime-pair scale. This remains
`o(S(N)N/log² N)` for choices such as
`D=exp(sqrt(log N))`. If `D<2^(1/3)`, two composite entries are
impossible even before counting, because each is at least `z^3`.

It would suffice to prove a lower bound for `M_z(N)` that exceeds the
composite upper bound at each target. The upstream Liouville theorem
guarantees existence before imposing the cutoff. It supplies no such
lower bound after the cutoff. This wave gives an upper bound for
composites and does not prove the required lower bound. B-012 remains
open.

As a finite check, at `N=262144,z=48`, direct factorization gives
1,314 unordered pairs on the negative-sign support, of which five
contain a composite. Each of those composites passes the exact triple
and middle-factor checks. This example does not establish a uniform
lower bound.

## Reproduce the Lean factorization check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleNearCubeFactors)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleNearCubeFactors.lean \
  attack/audit/B012_LIOUVILLE_NEAR_CUBE_FACTORS.statement \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Liouville \
  --statement-import Mathlib.Tactic.NormNum
```

Strict checker run `7e4cb60e7fc249fe8020d51e33e93d34` accepted the exact factorization statement after replaying
seven constants. Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `ddc8dcc732fb4b4c891bce1c86562328`.
