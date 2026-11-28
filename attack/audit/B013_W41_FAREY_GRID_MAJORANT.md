# Wave 41. Frequency required by a pointwise interval majorant

Consider the coprime part of the Wave 38 discrepancy in a dyadic box. Write δ = n/(ab), with a in (D₁,2D₁] and b in (D₂,2D₂]. To replace the interval indicator by a pointwise trigonometric majorant of degree H, put q=H+1. Its constant coefficient c satisfies c−δ ≥ 1/q−δ. Consequently a degree much smaller than D₁D₂/n cannot pay for an absolute-value estimate of the constant-term excess. The signed bilinear error remains open.

## Exact finite statement

Sample a real trigonometric polynomial on the q-th roots of unity. Every nonconstant mode of degree at most H has nonzero residue modulo q, including negative modes. Combine equal residues into a single complex coefficient. Summing on the grid annihilates each such mode and leaves q c. The samples are nonnegative, and the sample at zero is at least one because zero belongs to [0,δ). Hence q c ≥ 1.

The Lean theorem accepts arbitrary coefficients on the nonzero residues, a primitive q-th root, and the actual sample values. It proves the inequality from these hypotheses, including the orthogonality calculation. The constant 1 is sharp for grid data: the samples of |1+z+⋯+z^(q−1)|²/q² are exactly 1 at z=1 and 0 at the other roots. For intervals with qδ tending to zero, center this polynomial at the midpoint and divide by its minimum on the interval. The squared sine ratio there tends uniformly to one, so c=(1+o(1))/q is attainable. [Recorded theorem](W41_GRID_MAJORANT.statement)

## Consequence for genuine Möbius weights

On a coprime pair the modular inverse used in Strike 2 exists. Since δ ≤ n/(D₁D₂), paying each zero-mode excess in absolute value costs at least

    (1/q − n/(D₁D₂)) Σ |μ(a)μ(b)|,

where the sum is over coprime pairs in the box and the bound is used when the parenthesis is positive. For fixed positive dyadic power exponents the sum is asymptotic to ρ D₁D₂, with ρ=∏p (1−3/p²+2/p³)>0. To see this, first impose squarefreeness and coprimality only at p≤Y. The Chinese remainder theorem gives the finite product density in the limit. For the omitted square divisors the fraction lost is O(1/Y + D₁^(−1/2) + D₂^(−1/2)). For common primes above Y, sum (D₁/p+1)(D₂/p+1) up to 2 min(D₁,D₂). Dividing by D₁D₂ gives O(1/Y + (1/D₁+1/D₂) log n). Let Y grow after the box limit.

Thus q=o(D₁D₂/n) incurs an unsigned cost of order at least D₁D₂/q, larger than n. The log weights in Strike 2 only increase this unsigned cost for large boxes. The argument concerns the constant coefficient of continuous pointwise majorants. It leaves opportunities for approximants tailored to the sampled residues, for cancellation in the signed smoothing error, and for estimates of the required high frequencies. The asymptotic density and the continuous interpretation are paper deductions from the finite theorem.

## Numerical stress test

Run `python3 attack/src/check_farey_grid_majorant.py`. It tests every nonzero Fourier mode on grids of orders 2,4,8,16 and checks the extremizing samples. It enumerates all coprime pairs in three boxes, using the exact inverse modulo b, keeping n fixed. The masses in each triple use |μ|, 1+λ and 1−λ in that order. The signed discrepancies omit logarithms. The lower bounds are for the absolute Möbius-weighted zero-mode cost.

| n | D₁=D₂ | q | Weight masses | Lower bound | Actual signed Möbius discrepancy |
|---:|---:|---:|---|---:|---:|
| 1024 | 96 | 4 | 2494, 3720, 7904 | 12769280/36864 | 4.6109 |
| 4096 | 250 | 8 | 18162, 31576, 45040 | 539992584/500000 | −23.3355 |
| 10000 | 512 | 8 | 74528, 147768, 170088 | 13574828032/2097152 | 40.2086 |

## Verification

The exact source type matches the recorded statement. In the pinned attack project, `lake env lean Goldbach/FareyGridMajorant.lean` exited 0. A separate import of the compiled module reported `[propext, Classical.choice, Quot.sound]` for `#print axioms Goldbach.FareyGridMajorant`. The quick source scan passed in run addabe9f379946c2bad207d1b73fffa6. The strict verdict is recorded below.

## Strict project verdict

Run `c4ac354f593e4bd0b61d39a58593e2b0` accepted the recorded finite theorem. The source digest is `f7f49bb0019de6b14e43dfc8025547932fc89a9ca5c427ec7c43fcd73a7ed52e`.

```text
ACCEPTED (check): Goldbach.FareyGridMajorant; axioms [propext, Classical.choice, Quot.sound]; kernel re-checked 2 constants of [Goldbach.FareyGridMajorant]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/FareyGridMajorant.lean attack/audit/W41_GRID_MAJORANT.statement --statement-import Init --statement-import Mathlib.Basic.Complex.BigOperators --statement-import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots --statement-import Mathlib.Algebra.Field.GeomSum
```
