# B-012 — a uniform conductor cutoff closer to the full modulus

Use the disjoint complete-numerator neighborhoods at moduli
`M≤q≤2M`, with `M≍sqrt(N)`, and common detuning
`|β|≤c/M²`. The preceding estimates remove pairs whose product
or ratio conductor is at most `M^(1−δ)` for fixed positive
`δ`. The loss from a worst-case divisor function of the target
prevents those estimates from reaching close to the full modulus.
This note gives sharper bounds on paper. The underlying finite
weighted reindexing has a separate Lean check.

Write `L=log N` and `ell=log L`. For any fixed `A>0` one can take

```text
F = M exp(−C_A ell²/log ell)
```

with a sufficiently large constant `C_A`. Under explicit
Dirichlet ERH, the contributions of pairs with ratio conductor
at most `F`, and of pairs with product conductor at most `F`,
are each `O_A(N/L^A)` on the neighborhoods, uniformly for
`t=N+O(log^8 N)`. This cutoff is larger than `M^(1−δ)` for
every fixed `δ>0` when `N` is large enough.
[Earlier complete character-block estimate](B012_LIOUVILLE_RATIO_CONDUCTORS.md)

## Uniform weighted sparsity of large common factors

Let `b(q)=τ(q)^2`. On prime powers
`τ(p^j)^2=(j+1)^2≤binomial(j+3,3)`, so `b(q)≤τ₄(q)`.
Counting quadruples by the first three entries gives
`Σ_{q≤X} b(q)≪X(1+log X)^3`. The weight `b` is
submultiplicative, since `a+b+1≤(a+1)(b+1)` on exponents.

For `0<θ≤1/2`, define the nonnegative multiplicative weight
`J_θ(p^j)=p^(jθ)−p^((j−1)θ)` for `j≥1`, with `J_θ(1)=1`.
Telescoping gives `g^θ=Σ_{d|g} J_θ(d)`. The exact identity
that switches this divisor sum and the modulus weight is

```text
Σ_{q≤X} b(q) gcd(q,t)^θ
  = Σ_{d|t} J_θ(d) Σ_{j≤X/d} b(dj).
```

Lean checks the reindexing with arbitrary real weights in both
positions. Submultiplicativity and the bound for the average of
`b` give the upper bound

```text
X (1+log X)^3 Σ_{d|t} b(d) J_θ(d)/d
  ≪ X (1+log X)^3 ∏_{p|t} (1+C p^(-1+θ)).
```

The last step follows by summing
`Σ_{j≥1} (j+1)^2 p^(-j(1−θ))` at each prime, with an absolute
constant because `θ≤1/2`.

For large `N`, take `θ=log ell/(4 ell)`. The logarithm of the
product above is `O(sqrt(ell) log ell)=o(ell)` uniformly for
`1≤t≤2N`. At `p≤L²`, use `p^θ≤sqrt(ell)` and the prime
reciprocal bound `Σ_{p≤L²}1/p=O(log ell)`. At larger primes use
at most `O(L)` prime divisors of `t`, each contributing at most
`L^(-2+2θ)`.

Set `D=exp(K ell²/log ell)`. For `X=2M`, the weighted number
of moduli with `gcd(q,t)>D` is now at most

```text
O(M L^(3+o(1)−K/4)).
```

This is Markov's inequality with
`D^θ=exp(K ell/4)=L^(K/4)`. By choosing `K` it saves any
prescribed power of `L`, uniformly even for highly composite
targets.

## Uniform weighted sparsity of large repeated prime powers

Write `q=uv` where `u` is the product of all full prime powers
with exponent at least two and `v` is squarefree. The factors
are coprime. If `u>R`, then `q` has a powerful divisor larger
than `R`. There are `O(sqrt(Y))` powerful numbers at most
`Y`, by writing them as `a²b³` with `b` squarefree. Therefore

```text
Σ_{q≤2M, u(q)>R} b(q)
  ≪ M L³ Σ_{d>R, d powerful} b(d)/d
  ≪ M L³ R^(-1/4).
```

For the last inequality use `b(d)≪d^(1/4)` and dyadic
summation. Choosing `R=L^B` with large fixed `B` gives
arbitrary logarithmic saving here too.

## Carry the sparsity estimates through the character blocks

At the stated detunings, the ERH progression estimate gives
`||U||₂ ||V||₂≪N L^C` for two error vectors, or for a
principal vector and an error vector, with some fixed `C`.
Here `N|β|=O(1)`, so partial summation introduces a bounded
factor. The principal coefficient is at most
`O(N/(φ(q)L))` and is also covered by this energy bound.

A complete conductor-divisibility restriction has bilinear
norm at most `φ(q)` before applying any local Gauss bound.
Möbius selection and summing the exact conductor restrictions
cost at most `τ₃(q)≤b(q)`. Thus the entire restricted term on
moduli exceptional for either `D` or `R` is bounded by its
weighted count times `O(N L^C/M)` after detuning integration.
The two sparsity bounds make it `O_A(N/L^A)`, after allowing
extra logarithms for the signed target window.

On the remaining moduli every gcd term at the complementary
modulus in the preceding report is at most `D`, because the
complement divides `q`. The ordinary sums over `f,e` then give

```text
Σ_{v≤X, v squarefree} Σ_{f|v, f≤F} Σ_{e|f} φ(e) sqrt(v/e)
  ≪ X^(3/2) sqrt(F),
Σ_{v≤X, v squarefree} Σ_{f|v, f≤F} Σ_{e|f} φ(e)
  ≪ X F.
```

For example, swap `v` and `f`, count multiples of `f`, and
write `f=eg`. The sums over `g` are bounded by
`Σg^(-3/2)` and `Σg^(-2)`, respectively. The powerful factor
`u≤R` costs at most `u²` in each block. With `X=2M/u` this
gives `Σ_{u≤R, u powerful} sqrt(u)≪R` in the ratio bound and
`Σ_{u≤R, u powerful}u≪R^(3/2)` in the product bound. After
integration, the respective bounds on the remaining moduli are

```text
O(N L^C D R sqrt(F/M)),
O(N L^C D R^(3/2) F/M).
```

With the choices above and `C_A>2K` sufficiently large, both
are smaller than `N/L^A`. The advantage comes from controlling
the common divisors and repeated prime-power factors over
moduli, with the conductor-inversion weights included.

## A remaining prime factor with two nontrivial local tests

Put `Y=2M/F`. The weighted count of moduli having no prime factor
above `Y` is smaller than `M/L^A` for every fixed `A`. Indeed
take `s=1−1/log Y`, which is at least 1/2 for large `N`.
A direct Rankin bound is

```text
Σ_{q≤2M, all p|q ≤Y} b(q)
 ≤ (2M)^s ∏_{p≤Y} Σ_{j≥0} (j+1)^2 p^(−js)
 ≪ M exp(−log(2M)/log Y) (log Y)^C.
```

In the product use `p^(1/log Y)≤exp(1)` and the prime reciprocal
bound. Here `log Y=O(ell²/log ell)`, so the exponential beats
every fixed power of `L`. This family is negligible under the
same full-block estimate. On the other moduli, choose a prime
`p>Y` dividing `q`. It occurs only to the first power once the
large powerful parts have been removed, because `Y>R`.
It cannot divide the target on the good moduli, since `Y>D`.

Every remaining conductor `f>F` must contain this `p`: otherwise
`q/f≥p>2M/F`. Thus in a remaining double-error pair the local
characters at `p` are distinct and their product is nonprincipal.
In the remaining mixed term the error character at `p` is
nonprincipal. The signed sum for these primitive local characters
at the prescribed target remains open, as do the minor arcs
outside the square-root neighborhoods.

As a finite check, direct weighted enumeration agreed with the
gcd divisor expansion at nine choices of `(t,θ)`, using
`X=12000`, targets 30030, 720720, 9699690 and exponents
1/4, 1/2 and 1.

## Reproduce the Lean check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleGcdMoment)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleGcdMoment.lean \
  attack/audit/B012_LIOUVILLE_GCD_MOMENT.statement \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Basic.Real.Basic \
  --statement-import Mathlib.NumberTheory.Divisors
```

Strict checker run `7d910ee78d7743dfbc07135552612786` accepted the exact finite identity.
Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `a16bd8c41a8c49c7b2f161d9b7e84fd8`.
