# Wave 42. The equal-slope dilation can concentrate every shift on one residue

At targets n=2p, for p an odd prime, the four cofactor parameters can generate many distinct shifts while every reduced shift is divisible by p. A complete-period character example shows why an unweighted average over all additive shifts cannot by itself justify an absolute bound for this restricted average. The example permits cancellation between different slope ratios. The genuine Möbius estimate is open.

## Which shifts occur

Use ax+by=cx+dz=n with a≠c, positive coefficients a,b,c,d below p, and g=gcd(ad,bc). Put t=ad/g and u=bc/g. Eliminating x gives

    g(tz−uy) = (a−c)n.

Since p does not divide g, tz−uy is a nonzero multiple of p. For a product of two Liouville values, complete multiplicativity transforms the two dilated arguments at the cost of fixed row signs. For Möbius values the squarefree masks must also be retained. Dilation samples an arithmetic progression in the new variable. Even granting a full-period correlation estimate does not eliminate concentration in the shift.

## A finite-period countermodel

Let χ be the quadratic character modulo p, extended by zero on multiples of p. Its normalized full-period correlation at h≠0 modulo p is −1/p. At h=0 it equals (p−1)/p by counting nonzero residues. Thus its mean absolute correlation over the complete set of shifts is 2(p−1)/p². Its absolute correlation on the selected shifts is (p−1)/p. This is a factor of p/2, exactly. Multiple complete periods as the inner summation interval give the same normalized values.

More directly, the two cofactor arguments satisfy uy=tz modulo p. When u and z are nonzero modulo p, multiplicativity and χ(v)²=1 for v≠0 give χ(y)χ(z)=χ(tu). If y,z also avoid zero, the product has modulus one. Every term of a fixed reduced ratio therefore has the same sign. Taking absolute values within each ratio and then summing over the ratios recovers the entire point count in boxes where all the variables avoid multiples of p. This remains true if the ratios are restricted to high height. If the two cofactor coefficients can be arbitrary bounded weights, the choice of a factor χ(ab) in the first copy and χ(cd) in the second cancels this sign, since tu=abcd/g² modulo p. This latter observation concerns arbitrary weights and does not assert alignment for the prescribed Goldbach weights.

The Lean statement proves the complete nonzero-shift sum and the product formula over Z/pZ. The first follows by rescaling to the quadratic Jacobi sum. The second uses only the input congruence and two nonzero hypotheses. The shift-divisibility argument above uses the integer elimination identity from Wave 31. [Recorded statement](W42_RESONANT_SHIFTS.statement)

## Comparison with the averaged Chowla input

Matomäki, Radziwiłł and Tao bound the sum of the absolute Liouville correlations over all consecutive shifts 1≤h≤H, for 10≤H≤X. Their stronger one-shift version is equation labelled k-cor-2 in the arXiv source. Restricting this total bound to multiples of p can lose a factor of order p in the normalized average. The character realizes such a loss exactly on complete periods. This is a counterexample to an inference from an averaged bound alone. The quadratic character is distinct from Liouville, and the paper has additional hypotheses and quantitative results concerning multiplicative functions. Transferring those structures to the actual cofactor average remains a separate question. [Paper and LaTeX source](https://arxiv.org/abs/1503.05121)

## Exact integer tests

Run `python3 attack/src/check_cofactor_character.py`. For each p the test computed the full cyclic autocorrelation at every shift. It enumerated every eligible cofactor point in the symmetric box (D,2D]³ and verified the reduced shift and the character identity separately at each point. The absolute sum of the character correlations by reduced ratio equals the number of ordered off-diagonal points in every case.

| n | D | Ratios | Points | Signed character | Signed Möbius | Plus | Minus |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 254 | 30 | 86 | 288 | −8 | 10 | 272 | 312 |
| 1018 | 70 | 588 | 2504 | 116 | −14 | 2056 | 2688 |
| 2018 | 105 | 1596 | 7242 | 2138 | 88 | 6680 | 7896 |
| 4006 | 210 | 1674 | 14170 | −94 | −224 | 14008 | 14288 |

The July 2026 preprint on improved short-interval bounds gives, for k=2, a normalized unrestricted shift average of order at most log log H/log H + (log log X)²/log X. This is the theorem labelled thm:improved_avg_chowla in MAIN.tex. For H and X polynomial in p, this upper bound multiplied by the loss p gives no saving. This assesses direct restriction of the published bound to the chosen shifts. [July 2026 preprint](https://arxiv.org/abs/2607.15574)

Tao's logarithmically averaged two-point theorem uses fixed affine forms and the weight 1/m on X/ω < m ≤ X, with ω tending to infinity. The nonasymptotic formulation lets the threshold depend on the coefficients and offsets. The cofactor problem has changing forms and requires natural sums over short intervals. Those quantifiers prevent direct substitution of this theorem without a uniformity and weighting argument. [Tao's paper](https://arxiv.org/abs/1509.05422)

## Almost-all-scale two-point correlations

Tao and Teräväinen do obtain ordinary two-point cancellation for fixed distinct shifts outside a common set of scales of logarithmic density zero. Their corollary labelled `chow` permits Möbius in either position. The convergence for each fixed shift pair has no asserted uniform rate for the growing shifts and varying cofactor multiplicities here. Even a common exceptional set with no elements would not change that order of quantifiers. For example, the numerical array C(X,h)=1 when floor(sqrt(X))<h≤2floor(sqrt(X)) and zero otherwise tends to zero at every fixed h, while averaging to one on those moving shifts. This example tests only the logical implication. The quadratic character construction above is the arithmetic model for the separate weighted restriction. [Tao and Teräväinen, ordinary averages](https://arxiv.org/abs/1809.02518)

Their earlier structure theorem, labelled `main` in the source, describes generalized limits of logarithmically weighted correlations. Its general vanishing criterion requires that the product of the multiplicative functions fail to weakly pretend to any Dirichlet character. For a pair of μ or λ factors the product at every prime is one, so this particular criterion does not apply. Separate results for two-point correlations, including the almost-all-scale result above, remain applicable with their own quantifiers. Both theorem statements were checked in the authors' arXiv LaTeX. [Tao and Teräväinen, logarithmic correlations](https://arxiv.org/abs/1708.02610)

## Verification

The exact source type matches the recorded statement. In the pinned attack project, `lake env lean Goldbach/CofactorResonantShifts.lean` exited 0. A separate import of the compiled module reported `[propext, Classical.choice, Quot.sound]` for `#print axioms Goldbach.CofactorResonantShifts`. The quick source scan passed in run 7befa9826ec54e979254110557496f8f. The strict verdict is recorded below.

## Higher moments with arbitrary bounded cofactor weights

For the character model there is an identity even before squaring. At each first divisor x with p∤x and on each admissible triple with p∤ab, the weight χ(ab)χ(y) equals χ(a(n−ax)) = χ(−a²x) = χ(−x). Thus every even moment of the inner sum equals the same moment of its unsigned point count. The test above checks the unsquared identity and moments 2, 4 and 8 at every x in the four boxes. An argument uniform over bounded cofactor twists and relying only on this character's unrestricted shift average cannot produce cancellation by increasing the moment order. This leaves methods that use the specific Goldbach cofactor weights available.

## Strict project verdict

Run `1451755677e9410b88484b7b9de930c6` accepted the recorded finite theorem. The source digest is `d2b5081db373cf4e7367a59bf6deb59529f980b6adcf7b2f151a3dda4075ecb1`.

```text
ACCEPTED (check): Goldbach.CofactorResonantShifts; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 1 constants of [Goldbach.CofactorResonantShifts]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/CofactorResonantShifts.lean attack/audit/W42_RESONANT_SHIFTS.statement --statement-import Init --statement-import Mathlib.NumberTheory.JacobiSum.Basic --statement-import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic --statement-import Mathlib.Data.ZMod.Basic --statement-import Mathlib.Tactic.Ring
```
