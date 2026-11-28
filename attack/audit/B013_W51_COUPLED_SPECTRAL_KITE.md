# Wave 51. A low-frequency saving throughout the bottom-left kite

On coprime divisor pairs, the nonzero frequencies 1≤|h|≤n^t of the sharp W38 discrepancy contribute o(n) for every fixed t<11/250 throughout the kite. At its balanced corner the range extends to t<7/125. This paper deduction uses the coupled amplifier estimate in Pascadi's preprint without a Selberg or ERH hypothesis. The finite-dimensional optimization and the two sharp endpoint values are the exact content of the Lean theorem. The full signed discrepancy remains open. [Recorded statement](W51_COUPLED_SPECTRAL_KITE.statement) · [Pascadi, source and preprint](https://arxiv.org/abs/2611.34917)

## The estimate and its hypotheses

Write M comparable to n^a for the longer of the two divisor lengths, N comparable to n^b for the shorter, and Y=n^t for the upper frequency. The kite is 3/5≤b≤a and 2a+b≤2, with both coordinate orderings understood. The spectral input is the bound labelled `eq:spectral-unbalanced-amplifier` with its last summand replaced by `eq:spectral-unbalanced-coupled` in the proof of `thm:unbalanced-spectral-methods`. The LaTeX source gives the estimate for all amplifier lengths at least one, removes the coprimality restriction on the denominator and the multiplier by splitting their gcd, and handles the reversed ordering by additive reciprocity. The standing (m,q)=1 condition between the original divisor variables remains. The multiplier is the target n. For dyadic frequencies of length ≤Y, nY/(MN) is bounded in the range used below. The coupled bound in that source uses the available spectral gap; it requires no additional conjecture. The source was obtained directly from arXiv and the labels above identify the formulas. [Pascadi](https://arxiv.org/abs/2611.34917)

As in Wave 49 the geometric Fourier kernel in the exact sharp count can be replaced by n/(mq) at low frequencies. For q of length D, m of length E and DE comparable to MN, the absolute replacement cost summed over h and pairs is O(n^o(1)[YE + Y²n²/(DE)]). This follows from the elementary bound 1/q + πh ceil(n/m)(ceil(n/m)−1)/q² per pair and frequency. The possible extra Y² E/D from rounding is absorbed by the second term since E≤n. In the kite a≤7/10 and 3t<a+b−1 on the claimed range. Both errors are o(n) in either orientation. What remains is the trilinear form with independent weights in h,m,q, multiplied by n/(DE) after absorbing bounded reciprocal factors in the two long weights. Thus the result applies to μ log on both sides and also to either parity model, with their logarithms. [Sharp kernel derivation](B013_W49_LOW_SPECTRAL_FREQUENCIES.md)

## Optimization

Let the amplifier length be n^L. The squared norms of the three coefficient sequences cost at most n^o(1) MNY. After dividing the square of the original error by n², the prefactor is n^o(1)Y/(MN). Substituting in the five terms of the coupled estimate gives the following exponents.

| Term | Normalized squared exponent |
|---|---|
| Multiplier | 1+3t−a−b |
| First decreasing term | t+a−b−L |
| Second decreasing term | 2t+a/2−b−L/2 |
| Third decreasing term | 3(t−L)/2 |
| Coupled term | 2t−a+b/2+2L + max(0,1+t+3a−3b−8L,6a−4b−14L)/8 |

For 0≤t, b≤a≤1, some L≥0 makes all five negative exactly when

    t < min((a+b−1)/3, (3b−2a)/8, (7b−3a−1)/25, b/9).

Indeed take L₀=t+a−b. The second term forces L>L₀, and the first term implies 3t<b. Hence all three decreasing terms are strictly negative just above L₀. Each affine branch of the last term is increasing in L. At L₀ the three branches give precisely the last three restrictions in the minimum. Strict inequalities permit an amplifier between L₀ and all the upper bounds. The preprint's n^o(1) factor and a logarithmic number of frequency blocks are absorbed in the resulting fixed power saving.

In the kite the minimum is at least 11/250. At (a,b)=(7/10,3/5) it equals 11/250, so the uniform threshold for this substitute is sharp. At (3/5,3/5) it equals 7/125. This recovers the exponent that Wave 49 reached under Selberg with the decoupled formula. At the natural frequency exponent t=a+b−1 the multiplier term alone is 2(a+b−1)>0. This identifies a limit of the displayed estimate. It does not exclude stronger spectral estimates or cancellation between the remaining frequencies.

## Numerical tests

Run `python3 attack/src/check_coupled_spectral_kite.py`. It checks rational thresholds and feasible amplifiers on a grid, tests the limiting exponents at equality, and recomputes sharp and approximate Fourier kernels in both orientations in three boxes. At n=1024 with denominator length 64, other divisor length 128 and Y=2, the normalized sharp sums were 0.0027267, 0.0172166 and −0.0146025 for μ, 1+λ and 1−λ. Reversing the lengths gave 0.0029577, 0.0183387 and −0.0152695. The script checks the complex reciprocity factor for every retained frequency and coprime pair. The finite tests use divisor coefficients without logarithms. The analytic input permits the additional logarithms.

## Local verification

The declaration matched the recorded type. The pinned `lake env lean Goldbach/CoupledSpectralKite.lean` run exited zero. A separate import and `#print axioms Goldbach.CoupledSpectralKite` returned [propext, Classical.choice, Quot.sound]. Source scan `b67e6d934f4d44199ad39ccc7a9bb91e` passed. The strict verdict is recorded below.

## Strict project verdict

Run `a6b8f79682c645dcb0424c16e182db42` accepted the recorded finite theorem. The source digest is `e53e95e1e6b6cb5805cd96289a33fc22320dd4f9e254b4b7a4dea41cf83143c7`.

```text
ACCEPTED (check): Goldbach.CoupledSpectralKite; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2 constants of [Goldbach.CoupledSpectralKite]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/CoupledSpectralKite.lean attack/audit/W51_COUPLED_SPECTRAL_KITE.statement --statement-import Init --statement-import Mathlib.Basic.Real.Basic --statement-import Mathlib.Tactic.Linarith --statement-import Mathlib.Tactic.NormNum
```
