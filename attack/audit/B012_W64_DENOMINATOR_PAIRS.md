# Wave 64. Fixed denominator pairs in the cofactor dispersion

Issue [#9](https://github.com/nisbenz/goldbach-grh-lean/issues/9) asks for a strict bilinear saving for the genuine coefficients. For the physical cofactor rows, an arbitrary prescribed set of at most `B² n^(−δ)` coprime denominator pairs has negligible normalized mass for every fixed δ > 0. For the separated Fourier product from Wave 57, a bound on the number of partners per denominator gives a saving even at the top frequency. The signed estimate over the full set of pairs remains open.

## Finite theorem

Fix positive n, b, d with gcd(b,d)=1 and nonnegative integer cutoffs X, L, M. At each x from 1 through X, choose arbitrary sets S(x) of integers 0 ≤ a < Lb with xa ≡ n (mod b), and T(x) of integers 0 ≤ c < Md with xc ≡ n (mod d). Then

    Σ_x |S(x)| |T(x)| ≤ L M X τ(gcd(n,bd)).

Here τ counts positive divisors. For actual solutions ax+by=cx+dz=n, fixing x,a,c,b,d determines y,z. Restrictions on y,z and an off-diagonal condition can only reduce this unsigned count. [Exact statement](W64_DENOMINATOR_PAIRS.statement) · [Lean proof](../lean/Goldbach/CofactorDenominatorPairs.lean)

Write u=gcd(b,x) and v=gcd(d,x). Dividing out u puts all possible a in one residue class modulo b/u, giving at most Lu choices. There are at most Mv choices for c. On an occupied row, coprimality gives uv dividing x, n and bd. Charge its mass to t=uv. For each t dividing gcd(n,bd), its total charge divided by LM is at most t floor(X/t) ≤ X. This accounts for shared factors of x and n without assuming that x is invertible.

## Physical rows on a sparse set of pairs

Take a,c in [A,2A), b,d in [B,2B), A ≥ B ≥ 1, and x of size X with AX comparable to n. The finite theorem applies using L=ceil(2A/b), M=ceil(2A/d) and an upper cutoff comparable to X. Any set E of ordered coprime pairs contributes at most

    O(X (A/B)² |E| τ(n)).

The physical normalization is n²/X, comparable to A²X. Point weights bounded by n^o(1) cost a further factor n^o(1), so the normalized bound is (|E|/B²) n^o(1). The elementary divisor bound gives τ(n)=n^o(1). The conclusion allows E to depend on n and includes arbitrary additional row restrictions. It does not establish which denominator pairs carry a signed bias.

## Highest frequencies of the separated product

This is a paper deduction for the separated exponential sums of [Wave 57](B012_W57_COFACTOR_CRT_PARSEVAL_BAND.md). Take any interval of H consecutive integer frequencies with H ≥ B. For q in [B,2B), a unit u modulo q, and |α_a| ≤ 1, let

    S(q,u,h) = Σ_{A≤a<2A, (a,q)=1} α_a e(n h (au)⁻¹/q),
    e(z) = exp(2πiz),    g_q = gcd(q,n).

Over one complete period q, orthogonality pairs a and c exactly when a ≡ c (mod q/g_q). Indeed inverse residues are units modulo q/g_q, so their equality there is equivalent to equality of the original residues. Each such class occurs at most ceil(A g_q/q) times. The squared sum of weights within each class is at most that multiplicity times the sum of squared moduli. A frequency interval is covered by ceil(H/q) blocks of length q. Therefore

    Σ_h |S(q,u,h)|² ≤ ceil(H/q) q ceil(A g_q/q) Σ_a |α_a|²
                    ≤ 6 H A² g_q / B.

For an ordered set E of coprime pairs assume both the incoming and outgoing number of partners of each denominator are at most K. Cauchy–Schwarz in h costs at most (6HA²/B) sqrt(g_b g_d) per pair, also for different bounded coefficients in the two sums. Summing the inequality 2 sqrt(g_b g_d) ≤ g_b + g_d costs at most K Σ_{B≤q<2B} g_q. This last sum is at most 2 B τ(n), by summing t floor(2B/t) over t dividing n. Including any Fourier cutoff of modulus at most X/(bd) gives

    Σ_{(b,d)∈E} Σ_h (X/(bd)) |S(b,d,h) S(d,b,h)|
      ≤ 12 X H A² K τ(n) / B².

Thus at the natural length H comparable to B²/X with H ≥ B, the ratio to A²X is O(K τ(n)/X). At the balanced corner, A and B have size n^(3/5) and X has size n^(2/5). Any a priori restriction giving K ≤ n^(2/5−δ) saves a power even at H of size n^(4/5). For example, restricting |b−d| ≤ n^(2/5−δ) meets the condition up to a constant. The estimate permits arbitrary bounded factors outside the separated sums and n^o(1) losses for logarithmic coefficients. A cutoff coupling the two inner variables needs its own separation argument. With all pairs, K has size B and the resulting ratio at the corner is of order n^(1/5+o(1)) in this upper bound. This method alone provides no saving there.

## Numerical check

Run `python3 attack/src/check_cofactor_denominator_pairs.py`. The test enumerates both complete congruence boxes at every coprime (b,d) in each range and checks the finite bound. It also enumerates positive-remainder off-diagonal rows with a,c in [A,2A). On the subset |b−d| ≤ 2 it computes signed totals for the weights w(a)w(b)w(c)w(d), where w is μ, 1+λ or 1−λ. A separate test uses w(y)w(z). The Fourier test compares direct exponential sums on [H,2H) to the collision bound independently for each pair and each model, with H=max(B,floor(B²/X)). The counts are exact. The Fourier calculation uses floating point.

| n | A | B | X | All off-diagonal rows | Rows with close denominators | μ | 1+λ | 1−λ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 360 | 16 | 12 | 9 | 1,356 | 552 | 4 | 256 | 800 |
| 1,024 | 29 | 19 | 16 | 5,010 | 1,104 | 12 | 864 | 2,080 |
| 2,310 | 42 | 27 | 19 | 20,592 | 4,060 | 40 | 2,048 | 10,496 |
| 8,192 | 60 | 36 | 24 | 30,352 | 3,684 | 20 | 1,952 | 5,664 |

The numerical examples compare coefficient models on a restricted set. They give no uniform strict domination on the complete support requested in issue 9.

## Verification

The pinned Lean 4.36.0 build passed. An independent `#print axioms` listed propext, Classical.choice and Quot.sound. The source scan passed in run `a250603e36e84068a61da7de99549538`. Strict run `858ffa4f0d304d9586b59f140f35313a` accepted the exact recorded type and replayed three declarations. The accepted source SHA-256 is `1a7436912d97d685f50fadb767858789b3599e6a0c53dafc20677f0362bf9a37`. The submission ID is `3707cd90e2704c11851c7f7cd72f2de1`. The finite counting theorem is the checked claim. The asymptotic and Fourier consequences above are paper deductions.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/CofactorDenominatorPairs.lean \
  attack/audit/W64_DENOMINATOR_PAIRS.statement --statement-import Init \
  --statement-import Mathlib.NumberTheory.Divisors --statement-import Mathlib.Data.Nat.ModEq \
  --statement-import Mathlib.Order.Interval.Finset.Nat \
  --statement-import Mathlib.Algebra.BigOperators.Ring.Finset --statement-import Mathlib.Tactic.Ring
```

The result and the dense-support obstruction were [posted to issue 9](https://github.com/nisbenz/goldbach-grh-lean/issues/9#issuecomment-7245684868).
