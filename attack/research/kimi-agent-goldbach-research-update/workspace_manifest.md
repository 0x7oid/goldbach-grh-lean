# Workspace Manifest — Strong Goldbach Research Environment

**Companion to `Goldbach_Deep_Research_Report.md` — 30 November 2026**
Everything below was verified live against arXiv listings and GitHub during this research. IDs and repo paths are exact.

---

## 1. Repositories (14)

| # | Repo | URL | Tier | Role |
|---|---|---|---|---|
| 1 | subfish-zhou/conditional-goldbach-lean | https://github.com/subfish-zhou/conditional-goldbach-lean | 1 | Sister project: conditional Goldbach under GRH + spectral assumptions, TeX/comparator audits; consortium partner for M0/M4 |
| 2 | lsernau/grh-lean | https://github.com/lsernau/grh-lean | 1 | The proved GRH (readable edition, Apache-2.0); discharges the repo's 5 GRH axioms |
| 3 | calr3/ternary-goldbach | https://github.com/calr3/ternary-goldbach | 1 | Complete Helfgott formalization; source-checked BinaryGoldbachInput + kernel-checked 2.5×10⁸ Proth ladder; documented errata for Helfgott's book |
| 4 | subfish-zhou/goldbach-lean | https://github.com/subfish-zhou/goldbach-lean | 1 | Chen 1+2 + Li–Liu 1+1.9 formalized; Wu04/Wu08 1+1.8938 development; closes B-015; M3 sieve scaffold |
| 5 | AlexKontorovich/PrimeNumberTheoremAnd | https://github.com/AlexKontorovich/PrimeNumberTheoremAnd | 1 | PNT + zero-density tracks; feeds B-010/B-011 |
| 6 | leanprover-community/riemann-hypothesis | https://github.com/leanprover-community/riemann-hypothesis | 2 | Community-cleaned GRH proof + verification provenance (main branch tracks the grh-lean readable edition) |
| 7 | Garald1/RSBounds | https://github.com/Garald1/RSBounds | 2 | Helfgott's Riemann–Siegel bounds (Apache-2.0); explicit-zeta machinery |
| 8 | gersh/ternary-goldbach-lean | https://github.com/gersh/ternary-goldbach-lean | 2 | Bialer's trust-boundary-engineered ternary-Goldbach formalization; native certificates |
| 9 | leanprover-community/mathlib4 | https://github.com/leanprover-community/mathlib4 | 2 | Base library |
| 10 | openai/math | https://github.com/openai/math | 2 | Formalized classics incl. Ostmann inverse Goldbach |
| 11 | rwst/Antihydra-Basics | https://github.com/rwst/Antihydra-Basics | 3 | Antihydra config lemmas (early stage); Π⁰₁ watchdog seed |
| 12 | bbchallenge/Coq-BB5 | https://github.com/bbchallenge/Coq-BB5 | 3 | Busy Beaver formalization program (Coq/Rocq; partial BB(6) in progress); home of the 25-state Goldbach machine culture |
| 13 | nisbenz/goldbach-grh-lean | https://github.com/nisbenz/goldbach-grh-lean | 3 | Your repo — keep pristine `upstream` remote |
| 14 | leanprover-community/riemann-hypothesis-original | — (see repo 6's README for the prebuilt-cache mirror) | 3 | Unmodified original 17M-line proof, prebuilt, for archaeology only |

## 2. Papers (23 arXiv + 3 books)

| # | ID | Title (short) | Role |
|---|---|---|---|
| 1 | 2610.15559 | Pintz–Althöfer, Goldbach exceptional set 7/12 + conditional refinement (g(θ) formula) | E(X) context; quasi-RH pipeline |
| 2 | 2610.26756 | Li–Liu, fourth moments of prime exponential sums; E(X) ≪ X^{1/2+ε} | The L² wall B-010 must beat or use |
| 3 | 1804.05561 | Pintz, explicit formula I | Waves 58–63 layer |
| 4 | 1804.09084 | Pintz, explicit formula II (E(X) < X^{0.72}) | 2018 record |
| 5 | 2608.14777 | Maynard–Pandey–Radziwiłł, exponential sums over primes (19/24) | Fresh minor-arc input |
| 6 | 2405.20552 | Guth–Maynard, large value estimates (N(σ,T) ≪ T^{30/13(1−σ)}) | B-010 gap recomputation |
| 7 | 2610.20242 | Lü–Wang–Wu, HL–Chowla: Σμ(p+2) = o(π(x)) | Wave-5 model-case calibration |
| 8 | 2611.28392 | Lichtman, binary Chowla-type bounds | Semiprime correlations |
| 9 | 2511.08445 | Pascadi, Kloosterman with semiprime moduli (c^{−1/12}) | Kite (B-009) |
| 10 | 2607.24311 | Blomer–Pascadi (c^{−1/32}) | Kite refinement |
| 11 | 2611.34917 | Pascadi, N^{1/12}A^{1/3} + twisted zeta moment T^{0.532} | Newest kite input |
| 12 | 2610.32672 | Lee, prime pairs from uniform zeta ratios (ϑ < 0.803) | Ratios route |
| 13 | 2611.18825 | GWX, Landau's problems via L-ratios; function-field Goldbach | B-004/B-014 barrier; ϑ < 1−2η |
| 14 | 2610.29470 | Perelli–Pintz, exceptional set among squares (X^{19/24}) | Adjacent calibration |
| 15 | 2607.27282 | Bhowmik–Grimmelt, Pintz survey; sparse HL ⇒ no Siegel zeros | Field map |
| 16 | 2609.02882 | Lamzouri, zero simplicity / pair correlation state | B-011 residual inputs |
| 17 | 1501.05438 | Helfgott, The ternary Goldbach problem | calr3 target |
| 18 | 1312.7748 | Helfgott, The ternary Goldbach conjecture is true | Annals version |
| 19 | 1205.5252 | Helfgott, minor arcs for Goldbach | Component |
| 20 | 1305.2897 | Helfgott, major arcs for Goldbach | Component |
| 21 | 2606.05224 | Li–Liu 1+1.9 (as cited in repo B-015) | Verify against subfish-zhou's formalized statement |
| 22 | 2610.15784 | "6 powers of 2" (Linnik–Goldbach line) | Adjacent additive scaffold |
| 23 | 2511.05631 | Zhao, E(X) ≪ X^{0.709} | Pre-2026 record chain |
| B1 | — | Friedlander–Iwaniec, *Opera de Cribro* (AMS) | Sieve bible |
| B2 | — | Iwaniec–Kowalski, *Analytic Number Theory* (AMS 53) | Analytic layer |
| B3 | — | Vaughan, *The Hardy–Littlewood Method* (CUP) | Circle-method reference |

## 3. Verification dashboards (bookmark, not clone)

- Andrew Sutherland (MIT): https://math.mit.edu/~drew/grh/ — GRH/GRH-short verification files; con-leche accepted 1,468,418 declarations in `--verified` mode
- Michael Rubinstein (Waterloo): https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/ — verification index incl. shortened-proof checks (Sutherland, Arledge, Naskręcki dashboard)
- Left to Solve: https://lefttosolve.com — 57,410 Lean-4-stated open problems; register the stable Goldbach statement layer here at M4
- bbchallenge wiki: https://wiki.bbchallenge.org — Antihydra holdout status (608 holdouts to equivalence, simulated to 10^13, as of 30 Oct 2026)

## 4. One-shot setup script

```bash
#!/usr/bin/env bash
# setup_goldbach_workspace.sh — run from the workspace root
set -euo pipefail
mkdir -p repos papers heuristics notes
cd repos
git clone https://github.com/subfish-zhou/conditional-goldbach-lean.git
git clone https://github.com/lsernau/grh-lean.git
git clone https://github.com/calr3/ternary-goldbach.git
git clone https://github.com/subfish-zhou/goldbach-lean.git
git clone https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git
git clone https://github.com/leanprover-community/riemann-hypothesis.git
git clone https://github.com/Garald1/RSBounds.git
git clone https://github.com/gersh/ternary-goldbach-lean.git
git clone https://github.com/leanprover-community/mathlib4.git
git clone https://github.com/openai/math.git
git clone https://github.com/rwst/Antihydra-Basics.git
git clone https://github.com/bbchallenge/Coq-BB5.git
git clone https://github.com/nisbenz/goldbach-grh-lean.git
cd ../papers
for id in 2610.15559 2610.26756 1804.05561 1804.09084 2608.14777 2405.20552 \
          2610.20242 2611.28392 2511.08445 2607.24311 2611.34917 2610.32672 \
          2611.18825 2610.29470 2607.27282 2609.02882 1501.05438 1312.7748 \
          1205.5252 1305.2897 2606.05224 2610.15784 2511.05631; do
  curl -fL --retry 3 "https://arxiv.org/pdf/${id}" -o "${id}.pdf" && sleep 2
done
cd ..
echo '# Toolchain pins (fill in after first builds)' > TOOLS.md
for r in repos/*/; do
  [ -f "${r}lean-toolchain" ] && echo "${r}lean-toolchain): $(cat "${r}lean-toolchain")" >> TOOLS.md
done
echo "Done. Build notes: use 'lake exe cache get' before first build in each Lean repo; see each repo's README."
```

## 5. Reading order (first two weeks)

1. `2610.15559` (Pintz–Althöfer) — one sitting; this is your E(X) bound's new home.
2. `2608.14777` (Maynard–Pandey–Radziwill) — the input everything else now routes through.
3. `2611.18825` (GWX) — read §1–§3 only, then jump to the function-field Goldbach statement.
4. calr3/ternary-goldbach `HYPOTHESES.md` — how a finished formalization documents its trust boundary; copy this pattern.
5. subfish-zhou/conditional-goldbach-lean README + verification records — your closest sibling; decide the consortium question (M4) early.
6. `2611.34917` (Pascadi) — with your Waves 58–63 audit open side by side.
