# Wave 39. Length after imposing the three divisor intervals

The proposed lower bound for every off-diagonal row fails after imposing both right-divisor intervals. Short rows nevertheless cost a power saving in the region A + 2B > 2, for unit-bounded coefficients. The signed sum over the long rows is open. B-012 and binary Goldbach remain open.

## An off-diagonal row of length one

Take a prime p > 3, an even integer k > 0, n = 5kp and cofactors (2k,3k,k,k). Write x for the common divisor variable, and y,z for the other two divisors. Use p−1 < x ≤ 2p−2 and 2p−1 < y,z ≤ 4p−2. Both congruences on x hold for every integer. Their lattice modulus is one. The two equations reduce to 2x+y = 5p and 3x+z = 5p. Since x ≥ p and z ≥ 2p, both must attain equality. The unique triple is (p,3p,2p).

There are p−1 points before imposing the y,z intervals. Choosing k of order p^θ makes A and B tend to 1/(1+θ). Taking θ = 2/5 puts this example at limiting exponents (5/7,5/7), strictly inside both A+2B > 2 and A+B < 3/2. The example with θ = 1/3 tends to (3/4,3/4). The earlier Lean theorem counts residue classes in x and remains valid as stated.

The two Möbius coefficients at the surviving point are both +1. The products for the two models with coefficient 1+λ and 1−λ are respectively 4 and 0. Thus a uniform rowwise relative saving for Möbius coefficients already fails on this family.

## Short rows in aggregate

Let K₁ and K₂ bound the positive cofactors, D₁ and D₂ be the left endpoints of the dyadic divisor intervals, and L be a cutoff in number of admissible triples. There are at most K₁(K₁−1)K₂² ordered off-diagonal rows. If the absolute product weight of each triple is at most W, rows of length at most L contribute at most W L K₁(K₁−1)K₂² in absolute value. This follows by summing L W per row. The second Lean lemma proves the finite counting inequality for natural majorants. Triangle inequality gives the signed-weight corollary, including W = 1 for Möbius and W = 4 for the two parity tests.

In a box with D₁ comparable to n^A and D₂ comparable to n^B, positivity gives Kᵢ ≤ n/Dᵢ. After the Cauchy–Schwarz factor D₁ and division by n², the bound is O(W L n^(2−A−2B)). Set L = floor(n^η) with 0 < η < A+2B−2. At fixed exponents, any fixed power of log n in W still leaves a power saving. Reversing the roles of the divisors gives the same conclusion for 2A+B > 2 with the other orientation. At the boundary the estimate gives no positive η. This argument handles short rows, irrespective of the signs of the coefficients. A bound for the remaining signed correlations requires further input.

## Reproduction and verification

Run `python3 attack/src/check_clipped_cofactor_rows.py`. The singleton tests used (n,p,k) equal to (170,17,2), (2020,101,4), (50450,1009,10) and (1100770,10007,22). At cutoff three, full enumeration with all positive cofactors in range gave these integer totals.

| n | D₁ | D₂ | Nonempty rows | Short rows | Short-row terms | Möbius sum | Plus sum | Minus sum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2020 | 100 | 201 | 2324 | 1250 | 2272 | 218 | 3616 | 1320 |
| 12000 | 500 | 700 | 13500 | 3852 | 7320 | 4 | 7544 | 7016 |
| 50450 | 1008 | 2017 | 85308 | 30552 | 58254 | 1502 | 66848 | 53104 |

In `attack/lean`, `lake env lean Goldbach/ClippedCofactorRows.lean` passed with the pinned Lean 4.36.0. The module was compiled to a temporary olean and replayed with `leanchecker -v Goldbach.ClippedCofactorRows` (exit 0). A separate Lean input imported the compiled module and assigned the combined theorem to the type in `W39_CLIPPED_ROWS.statement`. This also passed. The three axiom reports were:

- Singleton and combined theorem each used propext, Classical.choice and Quot.sound.
- Short-row bound used propext and Quot.sound.

The quick banned-token check passed in run 7817a9c4be044e848c20dd73333fbb7d. The protocol's strict run 4ff39165c4224231a7debf70da19f476 returned `REJECTED (not-a-project-module)` before checking the proof. The vendored JavaScript accepts only PEqualNP and CheckerSuite. The first submission stalled at this point. The adapted verifier subsequently accepted it, as recorded below. Source SHA-256 is 0803c9d18e52feb154f58cc2ff228d3744a1bcfa245323408448c07ecc4df8c9.

The two arXiv monitor queries succeeded and added zero entries. Issue 9 was open when leased. Its remote update awaits authenticated GitHub access.

## Strict project verdict

Run `79fd3b9e0a1940c5bdacd14f6ab5d1c7` accepted the recorded finite theorem. The source digest is `0803c9d18e52feb154f58cc2ff228d3744a1bcfa245323408448c07ecc4df8c9`.

```text
ACCEPTED (check): Goldbach.ClippedCofactorRows; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 10 constants of [Goldbach.ClippedCofactorRows]
```

Reproduce from the repository root.

```sh
python3 attack/checker/strict_check.py attack/lean/Goldbach/ClippedCofactorRows.lean attack/audit/W39_CLIPPED_ROWS.statement --statement-import Init --statement-import Std
```
