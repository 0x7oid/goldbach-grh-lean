# Wave 49. Low Fourier frequencies of the sharp CRT count at the three-fifths corner

Take both divisor lengths M comparable to n^(3/5), and retain the coprime pairs. In the exact Fourier expansion of their W38 counts, the nonzero frequencies |h|≤n^t contribute o(n) for fixed t<7/151, with independent divisor coefficients of size n^o(1). This is a paper deduction from the balanced spectral amplifier estimate in Pascadi's preprint. It applies to μ(m)log m and to either logarithmic Liouville parity model. The Lean theorem checks the exact optimization of that estimate. With Selberg's eigenvalue conjecture as an additional external hypothesis, the threshold for the same estimate is 7/125. The natural frequency length on this box is n^(1/5).

Wave 51 uses a second estimate from the proof of the unbalanced theorem. It reaches 7/125 at the same corner without assuming Selberg and gives a uniform 11/250 across the kite. The thresholds in this audit concern the decoupled formula. [Coupled estimate](B013_W51_COUPLED_SPECTRAL_KITE.md)

## From the sharp count to the trilinear form

For coprime m,q in (M,2M], write x=mj. Then 0≤j<L=ceil(n/m), with j congruent to n times the inverse of m modulo q. Cyclic Fourier inversion gives the positive h coefficient

    e(hn m⁻¹/q) q⁻¹ Σ_{0≤j<L} e(−hj/q),    e(v)=exp(2πiv).

The corresponding negative mode is its conjugate for real weights. The zero mode L/q and the W38 centering n/(mq) are separate. For each h the kernel differs from n/(mq) by at most 1/q + πh L(L−1)/q², since |e(v)−1|≤2π|v|. Summed over both divisor variables and h≤Y=n^t, the replacement error is O(n^o(1)[YM + Y²n²/M²]). At M comparable to n^(3/5) it is o(n) throughout t<1/10. Thus a power saving for the low-frequency trilinear sum with separable weights transfers to the exact, unsmoothed count. This argument keeps the W38 half-open endpoint.

## Optimization of the published estimate

Use the displayed amplifier bound labelled `eq:spectral-balanced-amplifier` in the source of Pascadi's balanced spectral corollary. Its multiplier is n. The two long lengths are comparable to M, the third is Y, and the amplifier length is n^L. The paper permits θ=7/64 unconditionally in its estimate and θ=0 under Selberg's eigenvalue conjecture. Both are external analytic inputs. The weights contribute ℓ² norms at most M^(1/2+o(1)) on each long variable and Y^(1/2+o(1)) on the short one. The factor n/(mq) costs O(n/M²) after factoring the reciprocals into the two weight sequences. After division by n, the required strictly negative exponents are

    t + (1+t)/2 − 3/5
    t − (t+L)/2
    t − (t+3L)/4
    t + L − 3/20 + max(0,1+t−8L)/16 + θ max(0,3/5−7L)/2.

The middle two require L>t. Using max(0,a)≥a, the last expression at L=t is at least (151t−7)/128 when θ=7/64, and (125t−7)/80 when θ=0. The resulting affine lower bounds increase with L. Conversely, if t lies below the corresponding threshold T, choosing L=t+(T−t)/4 makes all four exponents strictly negative. The fourth exponent uses the positive branch in both maxima for this choice. This proves the sharp scope of this displayed estimate at the corner. The exact feasibility equivalences are the content of the Lean theorem. No assertion about optimal cancellation in the arithmetic sum follows from failure of a particular bound. [Pascadi, paper and LaTeX source](https://arxiv.org/abs/2611.34917) · [Recorded Lean statement](W49_LOW_SPECTRAL_FREQUENCIES.statement)

At the natural upper scale Y comparable to n^(1/5), sqrt(nY)/M has order one. Even Selberg's eigenvalue conjecture leaves that term in the displayed inequality. The interval above the low-frequency cutoff, including the primitive upper shell, remains open for the genuine weights.

## Other published estimates at the same parameters

In Wright's subdyadic theorem labelled `BCsubdy`, let R be the number of equal intervals partitioning each long variable. For bounded coefficients the product of their ℓ² norms saves R per rectangle and the second term saves a further R^(2/5). Independent summation over all R² rectangles therefore costs R in the first term and R^(3/5) in the second, for this direct bound. Without partitioning, the two normalized powers are Y M^(−1/8) and Y^(17/20) M^(−1/20), up to n^o(1) and the bounded reciprocity factor. They give t<3/85 at this corner. A joint restriction on the two intervals could change the counting of rectangles. Maynard's triply well-factorable prime progression estimate in the theorem labelled `thrm:Factorable` requires a strict power below x^(3/5), and concerns a fixed residue a and prime counts. Its hypotheses do not supply a bound for the present moving-residue bilinear form at the endpoint. These comparisons use the primary LaTeX sources. [Wright](https://arxiv.org/abs/2608.27732) · [Maynard](https://arxiv.org/abs/2006.07088)

## Numerical checks

Run `python3 attack/src/check_low_spectral_frequencies.py`. It checks the threshold arithmetic over rational numbers and enumerates all coprime pairs in four boxes with the actual incomplete Fourier kernel. For n=2048, M=96 and Y=3, the normalized two-sided sharp sums were 0.0012827, −0.0242118 and 0.0360600 for μ, 1+λ and 1−λ. At n=256 the magnitude for μ exceeded the minus model. The displayed samples use divisor weights without logarithms. Adding logarithms is allowed in the analytic estimate because they are n^o(1). The enumerations test the approximation bound and signs. They do not estimate an asymptotic exponent.

## Local verification

The declaration matched the recorded type. The pinned `lake env lean Goldbach/LowSpectralFrequencies.lean` check exited zero. A separate import and `#print axioms Goldbach.LowSpectralFrequencies` returned [propext, Classical.choice, Quot.sound]. The token scan passed in run `c1158a5417d94a8390941013a94d01fa`. The strict verdict is recorded below.

## Strict project verdict

Run `25c1e3b5031d4177bcf50f4ff601eb83` accepted the recorded finite theorem. The source digest is `a9086c075abbf40ed3029166dfd19f386d7d5e8ea99d7d5281fc3f68a185b1d3`.

```text
ACCEPTED (check): Goldbach.LowSpectralFrequencies; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 3 constants of [Goldbach.LowSpectralFrequencies]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/LowSpectralFrequencies.lean attack/audit/W49_LOW_SPECTRAL_FREQUENCIES.statement --statement-import Init --statement-import Mathlib.Basic.Real.Basic --statement-import Mathlib.Data.Finset.Insert --statement-import Mathlib.Tactic.Linarith --statement-import Mathlib.Tactic.NormNum
```
