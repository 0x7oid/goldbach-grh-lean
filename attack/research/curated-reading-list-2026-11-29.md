# Curated workspace reading list (user-supplied, 2026-11-29)

Source: user message in this session. Verbatim copy. **Honesty label:** external research,
unverified by us; no claim is promoted to `checked`. arXiv IDs were re-verified by download +
first-page title match on 2026-11-29 where vendoring was applied (`papers/`); repository
existence was re-verified by `git ls-remote`; *contents* are not re-verified. Notes in the source
list itself are preserved (including e.g. Lichtman–Pascadi's caveat that their sieve gives
nothing new for Goldbach, `sthubbar/goldbach-lean` recording gaps, `goldbach-horizon` exposing
named obligations). Applied findings: see `curated-reading-list-2026-11-29-applied.md`.

---

These papers show you exactly how the minor/major arc machinery works, where the error term explodes for binary Goldbach, and what GRH buys you.

### Papers

| # | Paper | ArXiv / Link | Why You Need It |
|---|-------|-------------|-----------------|
| 1 | **Helfgott — "The ternary Goldbach conjecture is true"** | `arXiv:1312.7748` | The paper that proved every odd integer greater than 5 can be expressed as the sum of three primes. Study it line by line to understand where the third prime saves you on minor arcs. |
| 2 | **Helfgott — "Major arcs for Goldbach's problem"** | `arXiv:1305.2897` | Major arc estimates for the ternary Goldbach problem. Shows how smooth weight functions tame the singular series. |
| 3 | **Helfgott — "Minor arcs for Goldbach's problem"** | `arXiv:1205.5252` | Gives new bounds on minor arcs and tails of major arcs, presenting a general method for reducing the cost of Vaughan's identity and exploiting tails of minor arcs in the context of the large sieve. This is the technical core. |
| 4 | **Helfgott — "The ternary Goldbach problem" (book)** | `arXiv:1501.05438` | The purpose of this book is to give the first full proof of this conjecture. The expanded, self-contained textbook version. Best for learning the method from scratch. |

---

## ROUTE 2: SIEVES & THE PARITY BARRIER (The wall at Chen's theorem)

This is where you are probably closest to needing breakthroughs. Sieve methods stall at Chen's theorem—a prime plus a product of at most two primes—blocked by the parity problem.

### Papers

| # | Paper | ArXiv / Link | Why You Need It |
|---|-------|-------------|-----------------|
| 5 | **Li & Liu — "Theorem (1+1.9) on the Goldbach Conjecture"** (2026) | `arXiv:2606.05224` | **Brand new.** For six decades, a substantial theoretical divide has persisted between Propositions (1+2) and (1+1). By constructing new weighted sieves and adopting new analytic tools, this paper establishes a connecting pathway between them and achieves breakthroughs. This is the current state of the art—the strongest sieve result since Chen. |
| 6 | **Runbo Li — "On Chen's theorem, Goldbach's conjecture and almost prime twins II"** (2024–2025) | `arXiv:2405.05727` | The proof combines various techniques in sieve methods, such as weighted sieve, Chen's switching principle, new distribution levels proved by Lichtman and Pascadi, Chen's double sieve and Harman's sieve. Shows you every modern sieve trick in one paper. |
| 7 | **Bordignon, Johnston & Starichkova — "An explicit version of Chen's theorem and the linear sieve"** | `arXiv:2207.09452` | An effective and explicit version of Chen's theorem. Makes all constants computable—essential if you want to combine with numerical verification. |
| 8 | **Ford & Maynard — "On the theory of prime producing sieves"** (2024) | `arXiv:2407.14368` | In 2024, Ford and Maynard considered a series of general problems on prime-producing sieves. The most general modern framework for understanding what sieves can and cannot do. |
| 9 | **Lichtman & Pascadi — modified linear sieve** | `arXiv:2109.02851` | Introduces a modification of the linear sieve whose weights satisfy strong factorization properties, and consequently equidistribute primes up to size x in arithmetic progressions to moduli up to x^{10/17}. As an application, obtains a new upper bound on the count of twin primes. However, the quantitative upper bounds for twin primes are much stronger than those of the Goldbach problem. As such their methods have nothing new to say for the Goldbach problem—you need to understand *why* to find the gap. |
| 10 | **Bhowmik & Grimmelt — "The exceptional set of the Goldbach problem"** (2026) | `arXiv:2607.27282` | The latest result on how many even numbers can fail Goldbach (almost none). Useful for conditional approaches. |
| 11 | **Kumchev & Tolev — "An invitation to additive prime number theory"** | Serdica Math. J. 31 (2005) | A survey of additive prime number theory. The best textbook-style survey of circle method + sieve methods for Goldbach. Download from the journal or find it on the authors' pages. |

---

## ROUTE 3: ADDITIVE COMBINATORICS & TRANSFERENCE

These show how to treat primes as a pseudorandom set and transfer density results.

### Papers

| # | Paper | ArXiv / Link | Why You Need It |
|---|-------|-------------|-----------------|
| 12 | **Green & Tao — "The primes contain arbitrarily long arithmetic progressions"** | `arXiv:math/0404188` | The original transference principle. Green and Tao famously proved that the primes contain arbitrarily long arithmetic progressions. You need to internalize this to understand why binary sums (p+q=N) are harder than k-term APs. |
| 13 | **Conlon, Fox & Zhao — "The Green-Tao theorem: an exposition"** | `arXiv:1403.2957` | To prove the Green-Tao theorem, it suffices to show that there is a set of "almost primes" containing, but not much larger than, the primes which satisfies the required pseudorandomness conditions. The celebrated Green-Tao theorem states that the prime numbers contain arbitrarily long arithmetic progressions. The clearest exposition of the full proof. |
| 14 | **Bienvenu, Lê & Shao — "A transference principle for systems of linear equations, and applications to almost twin primes"** | `arXiv:2106.09001` | The transference principle of Green and Tao enabled various authors to transfer Szemerédi's theorem to various sparse sets. This paper provides a transference principle which applies to general affine-linear configurations of finite complexity. Shows you the most general modern transference machinery. |
| 15 | **Tao & Ziegler — "The primes contain arbitrarily long polynomial progressions"** | `arXiv:math/0610050` | Green and Tao discovered a transference principle which allowed one to reduce questions about configurations in special sets of zero density to dense sets. Applying this transference principle to Szemerédi's theorem, Green and Tao showed that there are arbitrarily long arithmetic progressions in primes. Extends the transference to polynomial configurations—you want these techniques for non-linear sums. |
| 16 | **Green & Tao — "Restriction theory of the Selberg sieve, with applications"** | `arXiv:math/0405581` | Deduces from Chen's theorem, Roth's theorem, and a transference principle that there are infinitely many arithmetic progressions of primes where each shifted value is either prime or almost prime. Uses a much simpler harmonic analysis argument to prove the transference principle. The simplest version of the transference principle—good starting point. |

---

## ROUTE 4: LEAN 4 FORMALIZATIONS & COMPUTATIONAL REPOS

If you want machine-checked building blocks.

### GitHub Repositories

| # | Repo | Link | What It Contains |
|---|------|------|-----------------|
| 17 | **goldbach-lean** (subfish-zhou / JesseJShaffer) | `github.com/subfish-zhou/goldbach-lean` | A Lean 4 project formalizing progress toward Goldbach's conjecture and building reusable analytic number theory, with Chen's 1+2 theorem and Li–Liu's 1+1.9 theorem formalized. **This is the most mature Goldbach Lean repo.** |
| 18 | **ternary-goldbach** (calr3) | `github.com/calr3/ternary-goldbach` | A formalization of Helfgott's proof of the ternary Goldbach conjecture in Lean 4 and Mathlib. A Lean proof of the ternary Goldbach conjecture, following Helfgott, relative to these hypotheses. |
| 19 | **goldbach-grh-lean4** (addq0320-alt) | `github.com/addq0320-alt/goldbach-grh-lean4` | Contains the LaTeX manuscript and the Lean 4 formalization of a conditional proof for the Binary Goldbach Conjecture (for sufficiently large even integers). The core contribution is the independent formalization and verification of the logical framework in Lean 4. |
| 20 | **goldbach-grh-lean** (nisbenz) | `github.com/nisbenz/goldbach-grh-lean` | Explicit GRH-conditional proofs, sorry-free Lean 4 formalizations, independent 60-digit interval-arithmetic and computational verifiers, and a systematic Strong Goldbach audit framework. Includes an audit of what's left to prove. |
| 21 | **goldbach-lean** (sthubbar) | `github.com/sthubbar/goldbach-lean` | The project formalizes published results about Goldbach's problem and its relatives, checks their proofs and constants, and records the gaps it finds. Good for finding where existing proofs have weaknesses. |
| 22 | **GoldbachPsido** (eospino12) | `github.com/eospino12/GoldbachPsido` | Lean 4 + Mathlib formalization of lemmas from a paper on the Goldbach conjecture and pseudodifferential operators on the torus. An unconventional angle using pseudodifferential calculus. |
| 23 | **goldbach-horizon** (seisner1967-hash) | `github.com/seisner1967-hash/goldbach-horizon` | Does not claim an unconditional proof of Goldbach. Its goal is to decompose the proof architecture into Lean-checked modules, prove the finite/combinatorial layer, and expose the remaining analytic work as named local infrastructure obligations. Shows you the exact "proof architecture" and where the holes are. |

---

## BONUS: THE PARITY PROBLEM ITSELF

The single most important conceptual paper to understand *why* Goldbach is stuck:

| # | Paper | ArXiv / Link | Why You Need It |
|---|-------|-------------|-----------------|
| 24 | **Mapping Mathematical Hardness** (2026) | `arXiv:2606.14804` | The unresolved parity problem is still the fundamental barrier preventing a proof of the twin prime conjecture or Goldbach's conjecture. If A is a set whose elements are all products of an odd number of primes (or are all products of an even number of primes), then sieve theory is unable to provide non-trivial lower bounds on the size of A. Formalizes the parity barrier quantitatively for the first time. |

---

## RECOMMENDED DOWNLOAD ORDER

**Start here (understand the landscape):**
1. Kumchev & Tolev survey (paper 11) — full Goldbach landscape
2. Conlon–Fox–Zhao exposition (paper 13) — Green-Tao made readable
3. Helfgott's book (paper 4) — circle method mastery

**Then the cutting edge:**
4. Li & Liu (1+1.9) (paper 5) — the 2026 sieve breakthrough
5. Runbo Li (paper 6) — every modern sieve trick combined
6. Ford & Maynard (paper 8) — what sieves can theoretically do

**Then the formalized infrastructure:**
7. `subfish-zhou/goldbach-lean` (repo 17) — Chen's theorem in Lean 4
8. `goldbach-horizon` (repo 23) — the proof architecture with holes marked

**Then the transference toolkit:**
9. Green & Tao restriction theory (paper 16) — simplest transference
10. Bienvenu–Lê–Shao (paper 14) — most general transference
