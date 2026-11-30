# B-012 — removing small product conductors at the square-root scale

Work on the prime sequence after discarding composite-bearing
Liouville pairs in the **whole signed transfer**, as in the previous
note. This paper calculation under explicit Dirichlet ERH estimates
the contributions of small character conductors on a disjoint family
of rational neighborhoods with denominator of order `sqrt(N)`.
The finite modulus-counting equality has a separate Lean check.
[Whole-transfer reduction and earlier major arcs](B012_LIOUVILLE_SINGULAR_CUTOFF.md)

## The square-root neighborhoods

Let `M≍sqrt(N)` and use reduced fractions `a/q` with `M≤q≤2M`
and common detuning `|β|≤c/M²`, with a fixed `0<c<1/16`.
Two distinct centers are at least `1/(4M²)` apart, so these intervals
are disjoint. They also lie outside the earlier arcs
`|α−a'/q'|≤N^κ/(q'N)` for `q'≤N^κ` and fixed `κ<1/2`, for large
`N`. The separation is at least `1/(2M q')` and the sum of the
two widths is smaller than this. All reduced numerators are present
for each modulus and detuning, which is necessary for the following
character expansion.

Let `P_q(a,β)` be the prime exponential sum, with negative
exponential convention and with the frozen cutoff and upper endpoint
from the preceding note. Set

```text
m_q(β) = μ(q)V(β)/φ(q),    E_q(a,β) = P_q(a,β) − m_q(β).
```

Here `V` is the continuous prime model. Expand the error as a
function on the unit group modulo `q`,

```text
E_q(a,β) = Σ_χ A_q(χ,β) χ(a).
```

Under ERH, for each fixed `ε>0`,
`Σ_χ |A_q(χ,β)|² ≪_ε N^(1+ε)` uniformly here.
For the unit prime inputs, expand the additive character into group
characters. Its coefficients have squared sum one by Parseval. The
prime progression error against every character is
`O(sqrt(N) log^C N)` uniformly in the prefix and in this modulus
range. Partial summation in the additive twist costs at most
`O(1+N|β|)=O(1)`. The principal-character term has the stated
Ramanujan main term. Primes dividing `q` contribute at most
`O(log N)` uniformly and are included in the error.
[ERH character estimates and progression model](B012_ROUGH_MAJOR_ARCS.md)

## Group by the product character

Let `D_q(ξ,β)` be the Fourier coefficient of
`P_q(a,β)^2 − m_q(β)^2` as a function of the reduced numerator.
Then

```text
D_q(ξ,β) = 2 m_q(β) A_q(ξ,β)
           + Σ_χ A_q(χ,β) A_q(ξ χ^(-1),β).
```

The second sum is at most `Σ_χ |A_q(χ,β)|²` in modulus, since
`χ ↦ ξ χ^(-1)` permutes the characters. Also
`|m_q(β)|≤O(N/(φ(q)log N))≪_ε N^(1/2+ε)`.
Consequently `|D_q(ξ,β)|≪_ε N^(1+ε)`, after renaming `ε`.
This bound covers both the mixed error and the error with two
non-main factors.

The signed sum over the reduced numerators multiplies this
coefficient by the induced Gauss sum

```text
G_q(ξ;t) = Σ_{a mod q, (a,q)=1} ξ(a)e(ta/q).
```

Let `f` be the conductor of `ξ`, with inducing primitive
character `χ_f`; write `q=fd`. There is a useful uniform estimate

```text
|G_q(ξ;t)| ≤ sqrt(f) Σ_{k|d, k|t} k.
```

To prove it, insert `1_{(a,q)=1}=Σ_{e|(a,q)}μ(e)` into the sum
with `χ_f` extended by zero at its nonunits. Terms with `(e,f)>1`
vanish. In a remaining term write `a=e b` and `k=q/(ef)`.
The sum over `b mod fk` is `χ_f(e)` times
`Σ_{b mod fk}χ_f(b)e(tb/(fk))`. Splitting `b` into a residue
modulo `f` and its `k` lifts gives zero unless `k|t`.
Otherwise it gives `k G_f(χ_f;t/k)` times `χ_f(e)).
The modulus of the primitive Gauss sum is at most `sqrt(f)`.
Dropping the remaining restrictions and coefficients proves the
inequality, including for nonsquarefree `q` and `(q,t)>1`.

Now sum over `q` before taking a worst-case estimate on the
common divisors. For each conductor `f`,

```text
Σ_{q≤2M, f|q} Σ_{k|q/f, k|t} k
 = Σ_{k|t} k floor(2M/(f k))
 ≤ (2M/f) τ(t).
```

The exact finite multiples-counting equality here is the Lean
statement. Using at most `φ(f)` inducing characters of conductor
`f`, this gives

```text
Σ_{M≤q≤2M} Σ_{ξ : cond(ξ)≤F} |G_q(ξ;t)|
  ≪ M τ(t) F^(3/2).
```

This step avoids using a pointwise upper bound on `(q,t)`, which
would lose the saving for moduli sharing factors with the target.

## Power saving on the small-conductor part

Integrate in the common detuning of length `2c/M²`, retaining
`e(tβ)` in the exact decomposition and bounding its modulus for
this part only. The sum of the terms with product conductor at
most `F` is at most

```text
O_ε(N^(1+ε) F^(3/2)/M).
```

This is uniform for `t=N+O(log^8 N)`, since `τ(t)≪_ε N^ε`
can be absorbed by renaming `ε`. It therefore applies to the
signed Ramanujan window transfer, whose weight sum in absolute
value is polylogarithmic. At `M≍sqrt(N)`, every fixed cutoff
`F=N^(1/3−δ)` with `0<δ<1/3` gives a power saving below the
Goldbach scale `N/log² N`.

The same calculation works for a restricted character family at
arbitrary conductor. If at most `a(f)` inducing characters are
retained at conductor `f`, replace `F^(3/2)` in the integrated
bound by `Σ_{f≤2M} a(f)/sqrt(f)`. For product characters whose
order divides a fixed integer `k`, there are at most
`k^(ω(f)+1)≪_{k,ε} f^ε` choices at each conductor. By CRT the unit
groups of the odd prime powers are cyclic, and the group at the
power of 2 has at most two cyclic factors. This bounds the number
of characters killed by the `k`-th power. Thus the entire
fixed-order family, including all real product characters, costs
`O_{k,ε}(N^(3/4+ε))` at the square-root scale, with no conductor cutoff.

This removes the specified portions of both types of error on
these neighborhoods. At prime `q>F`, every nonprincipal product
character has conductor `q`; the principal projection is the
only one removed there by the conductor cutoff itself. The high-product-conductor contribution
and the rest of the minor arcs still need a fixed-target signed
bound. B-012 remains open.

For a finite arithmetic check, direct summation of `G_q` and
the imprimitive formula agreed to floating-point tolerance in
920 tests with inducing conductors 1, 3 and 5, moduli up to 150,
and targets 1, 42, 60 and 105. The test includes moduli that
share factors with the target.

## Reproduce the Lean check

```sh
(cd attack/lean && lake build Goldbach.LiouvilleConductorDivisors)
python3 attack/checker/strict_check.py \
  attack/lean/Goldbach/LiouvilleConductorDivisors.lean \
  attack/audit/B012_LIOUVILLE_CONDUCTOR_DIVISORS.statement \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset \
  --statement-import Mathlib.Data.Nat.Factorization.Basic
```

Strict checker run `9221ecb3e9b44544ad53850f8896ab22` accepted the exact finite identity.
Axioms `propext`, `Quot.sound`, and `Classical.choice`.
Desk submission `4f97693474614c3b8aed806baec54b18`.
