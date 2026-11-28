# Wave 46. Prime pairs in a single reciprocal band

Let h≥1 be a fixed integer and take both divisor variables in the open interval I=(n/(h+1), n/h). The W38 count is zero throughout I×I. If k+l≤h then ka+lb<n. If k+l≥h+1 then ka+lb>n. This includes k=0 or l=0. The open endpoints matter. The first conjunct of the Lean theorem proves precisely the lattice exclusion. [Recorded statement](W46_RECIPROCAL_BAND.statement)

For distinct primes p,q in I the W38 centering term is n/(pq). Each Möbius value is −1. Summing the signed error over ordered distinct prime pairs gives

    −n [(Σₚ log(p)/p)² − Σₚ (log(p)/p)²].

The second conjunct proves the finite off-diagonal sum identity for arbitrary real weights. The substitution uses the preceding exclusion and the coprime W38 formula. For p=q in this band we have p∤n, since no integer n/p lies strictly between h and h+1. Such a diagonal pair contributes zero to the original W38 discrepancy.

With the classical prime number theorem as an external input, partial summation gives Σ log(p)/p = log(1+1/h)+o(1) over I as n grows with h fixed. Indeed θ(t)=t+o(t) uniformly between the two endpoints, and partial summation leaves the integral of dt/t over I. A possible endpoint changes the sum by O_h(log(n)/n). The squared weights sum to O_h(log²(n)/n). Thus this isolated, signed part is −n log²(1+1/h)+o_h(n). The asymptotic is a paper deduction. Both variables are in the W38 large-divisor range for sufficiently large n. Any approach demanding o(n) for each such prime-pair part separately fails, including for h≥2 where the integers a+b can be below n. Cancellation in the recombined sum remains possible.

## Independent tests

Run `python3 attack/src/check_reciprocal_band.py`. It exhausts the divisibility test at every lattice point in five bands, compares direct and factored ordered prime-pair sums, and evaluates genuine μ, 1+λ and 1−λ coefficients with the W38 logarithms. On primes the plus coefficient vanishes and the minus coefficient is two. The minus sum is therefore four times the genuine sum. In the band n=2048, h=2, the normalized sums were −0.1494394, zero and −0.5977578, respectively. At n=1,000,000 the genuine magnitudes divided by n were 0.4789805, 0.1639170 and 0.0334246 for h=1,2,5, against limiting values 0.4804530, 0.1644020 and 0.0332412. All printed weighted values are rounded.

## Local verification

The declaration matched the recorded statement. Lean 4.36.0 compiled it in the pinned project with `lake env lean Goldbach/ReciprocalBand.lean`. Importing the resulting module and running `#print axioms Goldbach.ReciprocalBand` returned [propext, Classical.choice, Quot.sound]. The token scan passed in run `f36805b7bbb34251a3b377018510540e`. The strict verdict is recorded below.

## Strict project verdict

Run `c2e1d591dc7b4ef3a098e13653871cfb` accepted the recorded finite theorem. The source digest is `f0938a5cb41e69e4f6d5b39b9e3f718ef6f5f177939b81bdcb4a36c77632018e`.

```text
ACCEPTED (check): Goldbach.ReciprocalBand; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 8 constants of [Goldbach.ReciprocalBand]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/ReciprocalBand.lean attack/audit/W46_RECIPROCAL_BAND.statement --statement-import Init --statement-import Mathlib.Algebra.BigOperators.Ring.Finset --statement-import Mathlib.Basic.Real.Basic --statement-import Mathlib.Tactic.Ring
```
