# B-012 — character ratios on the square-root minor arcs

Keep the disjoint complete-numerator neighborhoods at
`M≤q≤2M`, with `M≍sqrt(N)` and detuning `|β|≤c/M²`. For the frozen
prime sequence write the arithmetic progression error as
`E_q(a,β)=Σ_χ A_q(χ,β)χ(a)`.
Under explicit Dirichlet ERH, the existing prime estimate gives
`Σ_χ |A_q(χ,β)|²≪_ε N^(1+ε)` uniformly in these neighborhoods.
The previous wave removed small conductors of the product `χψ`.
This paper calculation removes small conductors of the **ratio**
`ψχ^(-1)`, even when the product has high conductor.
[Setup and product-conductor bound](B012_LIOUVILLE_PRODUCT_CONDUCTORS.md)

## Complete blocks for squarefree moduli

Write `G_q(ξ;t)=Σ_{a mod q, (a,q)=1} ξ(a)e(ta/q)`.
In the square of the progression error, restrict pairs `χ,ψ` to
those whose ratio is induced modulo a divisor `e|q`. If `q` is
squarefree, put `d=q/e`; the two moduli are coprime. The condition
on the ratio fixes the `d`-component of both characters to the same
character `θ`. The product character on that component is `θ²`.
CRT factors its Gauss coefficient into

```text
G_e(χ_e ψ_e; t d^(-1)) · G_d(θ²; t e^(-1)).
```

The inverses are taken modulo the indicated complementary moduli.
For arbitrary coefficient arrays `U(χ),V(ψ)`, the bilinear form in
the `e`-block has norm at most `φ(e)`. Indeed, expand the Gauss
sum and apply Cauchy–Schwarz to the product of the two character
sums over units modulo `e`. Each squared norm is its coefficient
energy times `φ(e)` by orthogonality, while the exponential phase
has modulus one. On the squarefree `d`-part the elementary prime
Gauss sums give

```text
|G_d(θ²; t e^(-1))| ≤ sqrt(d) gcd(d,t).
```

At a prime dividing `t`, this uses the upper bound given by the
number of units. At every other prime it uses square-root size.
Summing the resulting block bounds over `θ`, by Cauchy–Schwarz on
the coefficient energies, gives the bound

```text
φ(e) sqrt(q/e) gcd(q/e,t) · ||U||₂ ||V||₂
```

for the form restricted to ratios induced modulo `e`.

## Select exact ratio conductors and sum over moduli

For a ratio with actual conductor `c`,

```text
Σ_{e|f} μ(f/e) 1_{c|e} = 1_{c=f}.
```

This is the exact Lean statement. Apply it to the complete block
estimate and sum over the allowed exact conductors `f≤F`.
For squarefree `q`, before multiplying by the coefficient energies,
the resulting bound is

```text
B_q(F,t) = Σ_{f|q, f≤F} Σ_{e|f} φ(e) sqrt(q/e) gcd(q/e,t).
```

For any positive cutoff `X`, swap the sums over `q` and `f`.
For `q=fk`, use
`gcd((f/e)k,t)≤gcd(f/e,t)gcd(k,t)` and
`Σ_{k≤X/f} gcd(k,t)≤(X/f) τ(t)`. Then

```text
Σ_{q≤X, q squarefree} B_q(F,t)
 ≤ X^(3/2) τ(t) Σ_{f≤F} (1/f) Σ_{e|f} φ(e)/sqrt(e) gcd(f/e,t)
 ≪ X^(3/2) sqrt(F) τ(t)^2.
```

For the last bound put `f=eg` and use
`Σ_{e≤F/g} φ(e)/e^(3/2)≪sqrt(F/g)` and
`Σ_{g≥1} gcd(g,t)/g^(3/2) ≤ ζ(3/2) Σ_{b|t} φ(b)/b^(3/2)≪τ(t)`.
This uses no restriction on common factors between modulus and
target. Integrating on the common detuning interval and applying
the ERH energy bound gives
`O_ε(N^(1+ε) sqrt(F/M))` for the selected double errors on squarefree
moduli in the given range.

## Nonsquarefree moduli

Factor `q=uv`, where `u` consists of the full prime powers with
exponent at least two and `v` is squarefree. The factors are coprime.
Such an `u` is a powerful number, including 1. There are
`O(sqrt(X))` powerful numbers through `X`, since each is of the
form `a²b³` with `b` squarefree. Consequently the reciprocal sum
above a cutoff `R` is `O(R^(-1/2))`, by dyadic summation.
At most `O(M R^(-1/2))` moduli in the range have `u>R`.

For these large-`u` moduli the unrestricted Gauss bilinear form
has norm at most `φ(q)`, by the same character-orthogonality argument.
Restricting to ratios induced modulo any `e|q` makes the form
block-diagonal on cosets of the induced subgroup. On each block
apply the unrestricted bound to the two supported subarrays.
Summing over cosets by Cauchy–Schwarz keeps the norm bound `φ(q)`.
Möbius inversion and the sum over exact conductors add at most
`τ₃(q)≪_ε q^ε`. Thus the low-ratio contribution of all large-`u`
moduli is `O_ε(N^(1+ε)R^(-1/2))` after integration. The entire double
error on these sparsely occurring moduli obeys the same bound as well.

For `u≤R`, fix the two characters on the `u`-component. Their
ratio conductor is some `f_u`, so the condition on the squarefree
`v`-part is a ratio conductor at most `F/f_u`. Bound its bilinear
form using `B_v(F,t)`, which is a nonnegative upper bound for all
smaller cutoffs. The CRT change to the target on the `v`-component
is multiplication by a unit and preserves all its gcd terms.
The remaining Gauss factor is at most `φ(u)`. If `A_χ` denotes the
slice on the `v`-component associated to a character of `u`, then
`(Σ_χ ||A_χ||₂)^2≤φ(u)||A||₂²`. Thus this step loses at most
`φ(u)^2≤u²`. Now sum the squarefree bound for `v≤2M/u` and then
over powerful `u≤R`. As
`Σ_{u≤R, u powerful} sqrt(u)≪R`, the integrated bound on these moduli
is `O_ε(N^(1+ε)R sqrt(F/M))`.

## Result and remaining terms

Choose `R=(M/F)^(1/3)` for `1≤F≤M`. All moduli in the disjoint
square-root neighborhoods together contribute

```text
O_ε(N^(1+ε) (F/M)^(1/6))
```

from pairs with ratio conductor at most `F`. For
`F=M^(1−δ)` and fixed `0<δ<1` this is power-saving below
`N/log² N`. The estimate is uniform in
`t=N+O(log^8 N)`, so a polylogarithmic absolute weight sum
preserves the saving for the signed window.

A finite replay tested the complete-block bound with genuine
prime-error arrays at moduli 15, 35 and 105 and target 1024.
All 16 divisor blocks satisfied the ratio bound. A second replay
checked the product bound on the same 16 blocks.

At prime modulus, all unequal character pairs have ratio conductor
equal to the modulus. The result therefore removes the diagonal
there and does not estimate most primitive off-diagonal pairs.
The high-ratio, high-product-conductor signed sum and the portions
of the minor arcs outside these neighborhoods remain open.

## Completing the product blocks improves the earlier cutoff too

For product conductor dividing `e` in the squarefree case, the two
characters on the complementary modulus `d=q/e` now have to be
mutual inverses. The complementary Gauss sum is exactly `c_d(t)`.
The block pairing is a permutation, so the same Cauchy argument
gives `φ(e) gcd(d,t) ||U||₂ ||V||₂`: the square-root factor in
`d` has disappeared. Repeating the divisor average gives

```text
Σ_{q≤X, q squarefree} Σ_{f|q, f≤F} Σ_{e|f} φ(e) gcd(q/e,t)
  ≪ X F τ(t)^2.
```

Indeed, after writing `f=eg`, the remaining sums are bounded using
`Σ_{e≤F/g} φ(e)/e≤F/g` and
`Σ_{g≥1} gcd(g,t)/g²≪τ(t)`. Thus the squarefree integrated cost is
`O_ε(N^(1+ε)F/M)`. For nonsquarefree `q`, use the same powerful
part split. Inversion of the complementary character cosets is a
permutation, so the bound `φ(q)` for a complete restriction also
applies in the large-powerful-part case. The small-powerful-part
cost is `O_ε(N^(1+ε) R^(3/2) F/M)`, since
`Σ_{u≤R, u powerful}u≪R^(3/2)`. The large-powerful-part cost is
still `O_ε(N^(1+ε)R^(-1/2))`. Choose `R=(M/F)^(1/2)` to obtain

```text
O_ε(N^(1+ε) (F/M)^(1/4))
```

for product conductors at most `F` across the whole family of
neighborhoods. This improves the preceding absolute Gauss bound
to a power saving for every `F≤M^(1−δ)` with fixed `0<δ<1`.
It also applies to a mixed error by using the principal vector
`m_q 1_{χ=1}` on one leg and the prime-error vector on the other.
Their norm product is `O_ε(N^(1+ε))` here. The remaining mixed terms
have high product conductor, and the remaining double terms have
both high ratio and high product conductor.

## Reproduce the Lean conductor selector

```sh
(cd attack/lean && lake build Goldbach.LiouvilleRatioDivisor)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleRatioDivisor.lean \
  attack/audit/B012_LIOUVILLE_RATIO_DIVISOR.statement \
  --statement-import Mathlib.NumberTheory.ArithmeticFunction.Moebius
```

Strict checker run `54fd804de5f348f983d7356f763e408c` accepted the exact finite identity.
Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `a8d671d037a4406bb0db148f358fae06`.
