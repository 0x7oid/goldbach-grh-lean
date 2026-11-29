# Cross-modulus tests of a reflected quadratic character

The critical prime cells of the signed margin 7P−S have a centered covariance p Σ_t U(t)V(n−t). The earlier single-modulus example made this strongly negative using f_p(t)=(2t−n | p), set to zero at 0 and n, where p≡3 mod 4 and p∤n. For a common integer sequence, this particular direction admits a cross-modulus restriction. Its contribution with a small squarefree part on either input is o(n/log n) on paper, uniformly in the even target. The projection onto the remaining directions still has no pointwise sign bound. [Exact definition of the cells and both inputs](B012_ROUGH_MAJOR_ARCS.md)

Take ceil(√n)/2≤p≤ceil(√n), p>3 satisfying the conditions above, and |β|≤1/(2p ceil(√n)). The two inputs A are L_n(j)=Λ(j)1_{(j,n)=1} and the signed detector D_z(j) that is 7 on primes above the strict cube-root cutoff and −1 on products of two primes above it, squares counted once. Use the truncations 0≤j≤n from the preceding audit. Give each array the phase e((j−n/2)β). Both signs of β are integrated and the product has exactly the original target phase. Write

    T_p(A,β) = Σ_j A(j)e((j−n/2)β) f_p(j).

Because f_p is mean zero on the units and zero at 0, unit centering does not alter T_p. Reflection acts as −1 on f_p and its squared norm is p−3. Hence this direction contributes exactly −p T_p(L_n,β) T_p(D_z,β)/(p−3). There is no complex conjugate in this formula. Its complement is the covariance of the two arrays with their respective f_p projections subtracted.

## The common integer in different moduli

Write |2j−n|=d u² for 2j≠n with d positive and squarefree. Define C_d(A,β) to be the sum over admissible u of the phased A((n+d u²)/2) minus the corresponding phased A((n−d u²)/2). Only integral arguments in [0,n] occur. The term at 2j=n has character value zero. With the bare Legendre symbol the transform would equal Σ_d (d|p) C_d after deleting terms p|u, because (−1|p)=−1. At p≈√n the deletion costs O(||A||∞) per p since d u²≤n allows only boundedly many pairs with p|u. To recover f_p, also subtract (n|p) times the phased mass in class n minus the phased mass in class 0. This correction is O(√n ||A||∞). The same bounds hold if d is restricted to any common subset. Dropping the square factor of 2j−n without checking p|u would change the projections.

For d∼D the sum of |C_d|² is O(n ||A||∞²), since each d has O(√(n/D)) eligible u. On d≤D the quadratic large sieve therefore bounds the sum of squared projections over the prime moduli by

    ≪_ε n^ε [(√n+D)n+n^(3/2)] ||A||∞².

The last term includes both endpoint and p|u corrections by their squared bounds. To apply the odd squarefree form of the large sieve, split off a possible factor 2 in d, absorbing (2|p) on each prime row. All bounds are uniform for a fixed common β, and restricting the prime set to the cells active at that β only decreases a squared norm. [Heath-Brown, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf)

For fixed 0<δ≤1/2, take D=n^(1−δ) on one input and D=n on the other. Cauchy over the common primes and integration over an interval of length O(1/n) bound all terms with at least one small d by O_ε(n^(1−δ/2+ε)), after allowing log weights. The same holds for either original parity control as reflected input, since the product of the distinct local factors in w(m) is n^o(1), and its omitted common normalization is n^o(1) as well. This restriction uses a common global support; it does not yet use the distinction between true primes and the parity controls.

The matching-d part of the expanded bare product contributes O_ε(n^(1/2+ε)) after cell integration, by Σ_d |C_d(L)C_d(D)|≪n log^C n, at most O(√n) primes, and the width O(1/n). The full endpoint corrections paired with a full transform cost O_ε(n^(3/4+ε)) by the two squared-norm bounds. The unresolved part of this single direction thus has *different* large squarefree parts on the two inputs. Bounding everything just by the full quadratic large sieve gives O_ε(n^(1+ε)), above the scale n/log n required for the pointwise margin.

## Finite checks

Run `python3 attack/src/check_rough_quadratic_projection.py`. For each pair of primes it tests the cross product of the two residue characters against the Jacobi symbol at modulus pq on the common integer 2j−n, with both endpoint masks. It also tests the signed squarefree decomposition separately for the two margin inputs and the two matched issue controls. The integration independently computes the contribution orthogonal to f_p on every quadrature node. The largest per-component change on doubling the Simpson subdivisions from 8 to 16 was below 0.002 for these runs, an observed numerical difference.

| n | Primes | Genuine full covariance on these primes | One quadratic direction | Both squarefree parts > n^(3/4), same direction | Direction for plus / minus inputs |
|---:|---:|---:|---:|---:|---:|
| 4,096 | 3 | −6.961 | +1.384 | +3.126 | −2.074 / +1.754 |
| 16,384 | 7 | −161.190 | −6.830 | −16.122 | −3.757 / +3.873 |
| 30,030 | 8 | +136.943 | +1.838 | +6.450 | −7.156 / +8.460 |

The largest absolute off-diagonal Gram entry divided by the input mass at n=30,030 was 0.0640 for L_n, 0.0714 and 0.0634 for the control inputs. The original target ratios on this n were −0.42424, +1 and −1. A favorable covariance on this prime subset leaves every other reflection direction and the composite moduli in the issue's signed complement.
