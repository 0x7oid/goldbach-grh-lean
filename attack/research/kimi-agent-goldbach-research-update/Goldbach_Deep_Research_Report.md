# Strong Goldbach: State of Play, the Relation Web, and a Concrete Attack Program

**Research report — 30 November 2026**
**Scope:** the binary (strong) Goldbach conjecture, its genuine mathematical relations, an audit of the working repository [nisbenz/goldbach-grh-lean](https://github.com/nisbenz/goldbach-grh-lean), and a workspace manifest of repos and papers to clone/download.

---

## 1. Executive Summary

The single most important fact for this program is that **the Generalized Riemann Hypothesis for Dirichlet L-functions was proved on 20 November 2026** by Levent Alpöge with Claude, in Lean 4, and the proof has been independently verified — Andrew Sutherland's MIT checks accepted all 1,468,418 declarations of the exported proof in `--verified` mode, and the shortened 25 November rewrite passed `lake comparator --paranoid` on two machines ([Sutherland](https://math.mit.edu/~drew/grh/), [Rubinstein](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/), [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)). For your repo this is transformative: every theorem you state under GRH axioms — the explicit exceptional-set bound **E(X) ≤ 2,000,000·√X·(log X)³**, the density-one result, the weak Goldbach development — can in principle be made **unconditional** by importing [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache-2.0) and discharging the five analytic GRH axioms. Historically, Hardy–Littlewood's 1924 result E(X) ≪_ε X^{1/2+ε} was conditional on GRH; as of 20 November 2026 it is **unconditional**, and it was matched this autumn by Li–Liu's fourth-moment method ([arXiv:2610.26756](https://arxiv.org/abs/2610.26756)).

And yet the headline of this report is a wall, not a door: **pointwise binary Goldbach remains open even under GRH** — your own audits established this, and nothing in the November events changes it. What the GRH proof changes is the *epistemic status of your conditional theorems* (they are now theorems, not conjecture-conditional artifacts) and the *supply of usable machinery* (the entire Alpöge–Claude explicit-formula apparatus, ~300k lines of community-cleaned Lean, is now a library). The decisive open targets in your repo are unchanged: the **liminf P_N° > −1/3** scalar criterion on ultra-low zeros (checkpoint B-011 territory), the **signed Type II bilinear estimate on [N^0.43835, √N]** (Wave 4), and the cofactor-kite/Kloosterman skeleton walls (B-009/B-010 territory). This report maps seven relation bridges to these walls, grades each bridge by honesty (rigorous / conditional / heuristic / philosophical), and closes with a 6-milestone attack program, a repo/paper manifest, and falsification criteria.

**Direct answers to the two questions posed:**

1. **"Attack or find relations"** — the seven bridges in §4. The two strongest are (a) the newly-proved GRH itself, which does not solve pointwise Goldbach but collapses your axiom base and sharpens the minor-arc majorant inputs (Maynard–Pandey–Radziwiłł's 19/24 exponential-sum theorem, [arXiv:2608.14777](https://arxiv.org/abs/2608.14777), is the other fresh input); and (b) the Π⁰₁ **structural analogy with Antihydra** — shared logic (independence ⇒ truth), shared "2-vs-3 mixing" obstruction, but **zero known implication**; treat it as motivational, not transferable technique.
2. **"Repos/papers to download"** — §6–§8. Fourteen repos and twenty papers, with a copy-paste setup script. The three highest-value clones beyond your own: [subfish-zhou/conditional-goldbach-lean](https://github.com/subfish-zhou/conditional-goldbach-lean) (a sister formalization of conditional Goldbach under GRH and spectral assumptions — the closest existing project to yours), [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach) (complete Helfgott formalization with a kernel-checked 2.5×10⁸ Proth-prime ladder), and [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (the proved GRH, as a dependency).

---

## 2. State of Play After the GRH Proof

### 2.1 What actually changed in November 2026

Three events compound. First, on 30 September 2026, OpenAI's math release family 003 announced a **uniform zero-free half-plane Re s > 7/8 for all Dirichlet L-functions** (the "quasi-Riemann Hypothesis"), with a documented Lean-formalization scope note; Pintz–Althöfer immediately used it to prove **E(X) ≪_ε X^{7/12+ε}** ([arXiv:2610.15559](https://arxiv.org/abs/2610.15559)). Second, on 20 November 2026, Alpöge–Claude released the full **GRH Lean proof** — 17.37M lines, 175,187 files in the original, verified independently by Sutherland, Rubinstein (nanoda), and others; the community cleanup at [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) and the readable rewrite at [lsernau/grh-lean](https://github.com/lsernau/grh-lean) brought it to ~300k lines ([verification dashboard](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)). Third, Maynard–Pandey–Radziwiłł proved the new exponential-sum estimate over primes with exponent **19/24 in place of 4/5** ([arXiv:2608.14777](https://arxiv.org/abs/2608.14777)), which is the input that converts a fixed zero-free half-plane into the 7/12 exceptional-set exponent — and, combined with the now-proved GRH, yields the classical E(X) ≪_ε X^{1/2+ε} of Hardy–Littlewood 1924 unconditionally, as Pintz–Althöfer's conditional formula g(θ) = θ(5−4θ)/(2(2−θ)) with θ = 1/2 confirms ([arXiv:2610.15559](https://arxiv.org/abs/2610.15559)).

The frontier moved twice more this autumn: Li–Liu proved **E(X) ≪_ε X^{1/2+ε}** via fourth moments of prime exponential sums ([arXiv:2610.26756](https://arxiv.org/abs/2610.26756), as cited in [arXiv:2611.09386](https://arxiv.org/abs/2611.09386)), and Perelli–Pintz proved the exceptional set among squares n = 2m² is at most X^{19/24+o(1)} ([arXiv:2610.29470](https://arxiv.org/abs/2610.29470)). The pre-2026 record chain — Montgomery–Vaughan 1975 (E(X) ≪ X^{1−δ}), Pintz 2018 (X^{0.72}, [arXiv:1804.09084](https://arxiv.org/abs/1804.09084)), Zhao 2025 (X^{0.709}, [arXiv:2511.05631](https://arxiv.org/abs/2511.05631)) — is now historical context. Your repo's explicit **E(X) ≤ 2,000,000·√X·(log X)³** has the same exponent as the best known, with an explicit constant, and — after the GRH proof — a dischargeable hypothesis.

![Exceptional-set exponent frontier, 1924–2026](assets/fig_frontier.png)

The figure above tells the strategic story. Exponent 1/2 is a **wall with structure**: E(X) ≪ √X·polylog is exactly what the circle method delivers when the major arcs are fully controlled and the minor arcs are bounded in mean square; every further push toward pointwise truth has to beat the L² budget, not just the zero-free region. This is precisely your Wave-63 bottleneck: the **P_N° scalar criterion liminf > −1/3** at Q = ⌊N^{2/3}⌋ encodes whether ultra-low zeros can be excluded from swamping the pointwise major-arc main term, and B-011's zero-pair T^{3/2}log²T block is a resonance phenomenon that survives ERH and even the GL₂ Grand RH. In plain terms: GRH settles the *average* behavior of the exceptional set, and your repo's remaining problem is the *supremum*. The next section assesses how close the repo is to that supremum.

### 2.2 Why pointwise binary Goldbach is still open under GRH

The obstruction is not a lack of zero-free information but the **L²–supremum gap**: the circle method controls ∫|S(α)|²dα trivially (Parseval gives X·log X) while pointwise cancellation on minor arcs would require sup-norm control of S(α) near rational points with denominators in the kite region |h| ∈ (N^{3/5−δ}, N^{4/5}], where the explicit formula's zero-sum has no unconditional pointwise bound even under GRH — GRH gives the *count* and *distribution* of zeros, but the pointwise major-arc formula still sums μ(q)/φ(q)·x/ρ²-type terms whose off-diagonal (zero-pair) contributions can align in phase. Your Wave 63 reduced this to the liminf of a scalar sequence P_N° of singular-series-weighted zero-pair phases, and the decisive question is whether that liminf exceeds −1/3. This is a concrete, falsifiable, numerically attackable criterion — it is one of the two load-bearing walls identified in this report, and §5 assigns it milestone M2.

The second wall is sieve-theoretic: the **parity problem of Selberg**. Chen's 1+2 (every large even N = p + q with q prime or semiprime) has stood since 1973, and Li–Liu's 1+1.9 — every large even N = p + r·q with r = 1 or prime, r^{10} ≤ q^9 — is the current frontier ([arXiv:2606.05224](https://arxiv.org/abs/2606.05224), formalized in [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean)). The switched-sieve parity conservation law M(β, 1⁻) = −2I_3(1/β) ≤ 0, audited in your Wave 5, shows any pure sieve proof of 1+1 is impossible; only a genuinely non-sieve input (bilinear forms with sign cancellation, or the scalar zero-phase criterion) can cross it. The relation web in §4 grades every known bridge against these two walls.

---

## 3. Your Repository, Assessed

### 3.1 What is genuinely strong

[nisbenz/goldbach-grh-lean](https://github.com/nisbenz/goldbach-grh-lean) is, as far as this research could determine, the most extensive **claims-mapped, axiom-audited** attack on the binary Goldbach problem in existence: 63 waves of work orchestrated by multi-agent programs, 79 checked claims, 464 verified Lean declarations with **zero `sorry`** and axioms limited to Lean's standard trio (`propext`, `Classical.choice`, `Quot.sound`), a kernel-verified `BinaryGoldbachUpTo 50000` in 40.3 s, independent Python/C++ verifiers, and a disciplined audit trail (`map/claims.json`, `map/blockers.json`, 60+ wave audit files). The explicit exceptional-set theorem **E(X) ≤ 2,000,000·√X·(log X)³** and the density-one corollary are real, machine-checked mathematics, and the repo's own honesty about its status is exemplary: the README states in bold that **pointwise Strong Goldbach is OPEN, including under ERH, prime EH, and the GL₂ Grand RH** — a claim this report's external verification confirms. Few research programs publish their own walls this precisely.

The repo's second genuine strength is its **problem reduction discipline**: three generations of attack plans (DECISIVE_ATTACK_PLAN, FINAL_SPRINT_PLAN, NEW_FRONTIERS_PLAN) progressively converted an unbounded conjecture into two scalar inequalities — liminf P_N° > −1/3 and the signed Type II bilinear bound on [N^0.43835, √N] — plus a precisely located cofactor-kite region. This is the correct shape of progress: every external input the repo currently imports as an unproved axiom (PNT for μ, Bombieri–Vinogradov, BFI 4/7, Maynard's II(3/5), Pascadi's bilinear bounds) is itself either proved in the literature or formalized elsewhere, so the repo's conditional theorems have a complete chain back to standard axioms.

### 3.2 Gap analysis mapped to your open issues

The table below maps the repo's eleven open GitHub issues (#2–#12) to external developments and to concrete actions. Two cross-cutting corrections emerged from this research. First, **B-004's barrier reference is now resolvable**: the GWX ratios paper ([arXiv:2611.18825](https://arxiv.org/abs/2611.18825)) requires ϑ < 1−2η strictly, and the repo's audit correctly flagged the gap; the paper's PDF should be vendored into the repo (the issue notes it is not currently present) and B-004 merged with B-014, which tracks the same conductor barrier. Second, **B-007's sole external citation (the 4·10^18 computation) now has a formalized alternative**: [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach) states binary Goldbach up to 4·10^18 as an explicit, source-checked hypothesis (`BinaryGoldbachInput`, documented in HYPOTHESES.md) and bridges it to 10^27 with a kernel-checked ladder of 2.5×10⁸ Proth primes — a drop-in, independently replayable substitute for re-verifying the OeSHP14 computation from scratch.

| Issue | Content (verbatim summary) | External development since | Recommended action |
|---|---|---|---|
| #2 / B-002 | Analytic path beyond the exceptional set under GRH | GRH now **proved** ([lsernau/grh-lean](https://github.com/lsernau/grh-lean)); HL 1924 E ≪ X^{1/2+ε} unconditional | Import grh-lean as a Lake dependency; discharge the 5 GRH axioms; re-export theorems as unconditional. Highest-leverage action available. |
| #3 / B-003 | Parity obstruction at level < 1; synthetic sequence with 0 primes passes divisor tests at θ = 0.6 | LWW proved the model HL–Chowla case Σ_{p≤x} μ(p+2) = o(π(x)) ([arXiv:2610.20242](https://arxiv.org/abs/2610.20242)); Lichtman binary Chowla bounds ([arXiv:2611.28392](https://arxiv.org/abs/2611.28392)) | Keep B-003 open as the **honesty guard**: your Wave-5 audit shows LWW's weighting assigns zero mass to semiprimes, so it cannot cross the parity barrier for genuine Λ. Cite LWW as "model case solved," not as progress on 1+1. |
| #4 / B-004 | GWX ratios barrier q^{1−2η}; 2611.18825v1 PDF not in repo | Paper verified extant; barrier confirmed at ϑ < 1−2η | Vendor the PDF under `papers/`; add a Lean statement of the required ratios hypothesis; **merge with B-014**. |
| #5 / B-005 | Automorphic-RH parity survival | GL₂ Grand RH still open; GRH (classical) proved | Re-scope: the automorphic input is now the *only* open hypothesis in that branch; document that classical GRH does not suffice for B-005's route. |
| #7 / B-007 | Re-verify 4·10^18, the sole remaining citation | calr3's `BinaryGoldbachInput` + kernel-checked Proth ladder to 10^27 ([calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach)) | Adopt the ladder as the checked input; start the repo's own re-verification small (10^6) then scale; do not block M0 on this. |
| #9 | Cofactor kite top band n^{3/5−δ} < \|h\| ≤ n^{4/5} | Pascadi's c^{−1/12} semiprime-modulus bound ([arXiv:2511.08445](https://arxiv.org/abs/2511.08445)) and N^{1/12}A^{1/3}+T^{0.532} twisted moment ([arXiv:2611.34917](https://arxiv.org/abs/2611.34917)) | Feed 2611.34917 into Waves 58–63 kite estimates; the T^{0.532} moment is the sharpest tool the repo has not yet absorbed. |
| #10 | prime×prime / prime×semiprime skeleton; Ω(q)=3 escape pockets | Blomer–Pascadi c^{−1/32} ([arXiv:2607.24311](https://arxiv.org/abs/2607.24311)); ProofAtlas Goldbach "multiplier-collar" task prepared | Adopt the collar formalization task as the Lean wrapper for the skeleton; pockets remain the live mathematical risk (see §9). |
| #11 / B-010 | L²-mean-square gap of 1/4 (need α < 2 vs 5/2) | Guth–Maynard zero-density N(σ,T) ≪ T^{30/13(1−σ)+o(1)} ([arXiv:2405.20552](https://arxiv.org/abs/2405.20552)); PrimeNumberTheoremAnd active zero-density tracks | Recompute the 1/4 gap against the Guth–Maynard density; the PNTAnd zero-density work is the natural Lean home for this. |
| #12 / B-011 | Zero-pair T^{3/2}log²T block survives ERH/Grand RH; need signed two-input estimate retaining common phase N^{i(γ+γ′)} | Lamzouri: simplicity/pair correlation still open ([arXiv:2609.02882](https://arxiv.org/abs/2609.02882)); Pascadi twisted zeta moment T^{0.532} ([arXiv:2611.34917](https://arxiv.org/abs/2611.34917)) | This is the **M2 wall**. Numerically probe liminf P_N° at increasing N while attempting a signed two-zero majorant; if the liminf is provably ≤ −1/3, the criterion route dies and the program pivots fully to M3. |
| (Wave 4) | Signed Type II on [N^0.43835, √N]; obstruction at 0.47560; prime EH ⇒ any c < 2 on the central band | Repo narrowing confirmed; prime EH not formalized anywhere | Keep as the **M3 wall**. If M2 stalls 6+ months, pivot: the bilinear route is the only other door, and subfish-zhou's sieve library is its natural Lean substrate. |
| #12/B-012–B-015 | Bilinear test B/U ≤ 1−c; Fourier reflection hole (Z/32Z kernel-checked); B-015 Li–Liu narrowing unverified | Li–Liu 1+1.9 formalized in [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean); LWW model case as above | Close B-015 by importing subfish-zhou's checked Li–Liu (1.8999998 uncond / 1.39998 under EH in your own narrowing); keep B-013's Fourier-smallness claim open with the Z/32Z witness as the regression test. |

The one structural recommendation that does not fit a single issue: **publish a v2.0 release note** stating which theorems became unconditional on 20 November 2026. The repo's README currently sells itself as "under GRH"; that framing expired two weeks ago, and the update is pure reputational gain at zero mathematical cost.

### 3.3 What the repo should *not* do

Do not re-prove GRH inside the repo, and do not attempt to port the 17M-line original — the readable edition at [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache-2.0, ~76k compact/~300k readable lines, toolchain-pinned) exists precisely so that downstream projects can depend on it. Do not spend effort formalizing PNT-for-μ or Bombieri–Vinogradov from scratch: both are already formalized in the [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) ecosystem that subfish-zhou's work builds on, and the correct move is a Lake dependency, not a rewrite. And do not pursue the "probvious" heuristics route (large-scale r₂(N) statistics, Monte-Carlo zero-phase searches) as anything more than **falsification guidance**: the data are useful for killing bad conjectures quickly, but no amount of comet data proves a pointwise statement — the 25-state and 6-state Busy Beaver results discussed in §4.6 show exactly how far pure simulation gets you on Π⁰₁ problems (all holdouts simulated to 10^13 steps without settling Antihydra).

---

## 4. The Relation Web: Seven Bridges, Graded by Honesty

The user's working notes ask, in effect, which of the four classical routes — circle method, sieve parity barrier, additive combinatorics/ergodic, function-field analogues — connects to what, and where Antihydra, Mahler's 3/2 problem, and Collatz fit. This section answers with a strict honesty grading: **[RIGOROUS]** means theorem-to-theorem implication known; **[CONDITIONAL]** means a named hypothesis bridges them; **[HEURISTIC]** means shared mechanism, no implication; **[PHILOSOPHICAL]** means shared logic only. The map below fixes the geography; the subsections give the substance; §4.8 compresses everything into one table.

![Relation web: Strong Goldbach and its seven bridges](assets/fig_bridges.png)

### 4.1 Bridge one: GRH and the spectral world [RIGOROUS, now unconditional]

This is the only bridge that changed category this month. Before 20 November 2026 it was [CONDITIONAL]; GRH is now a theorem, so every implication that ran "GRH ⇒ statement about Goldbach" is a proved conditional — including your repo's entire exceptional-set development and the Hardy–Littlewood E(X) ≪ X^{1/2+ε} bound ([arXiv:2610.15559](https://arxiv.org/abs/2610.15559), applying g(1/2) = 1/2). What GRH does **not** give is pointwise binary Goldbach, because the explicit-formula major-arc term still carries zero-pair oscillations that GRH controls in mean but not in sup — your B-011 is exactly this residue. The supplementary spectral inputs (zero simplicity, pair correlation conjecture) remain open; Lamzouri's autumn 2026 note records the state of play ([arXiv:2609.02882](https://arxiv.org/abs/2609.02882)).

The practical content of this bridge for the program: (i) discharge the repo's GRH axioms via grh-lean (M0); (ii) absorb the Maynard–Pandey–Radziwiłł 19/24 exponential-sum theorem as the new minor-arc majorant — it is the reason the 7/12 exponent exists and the natural next input to try against the 1/4 mean-square gap of B-010; (iii) treat the explicit-formula machinery inside the Alpöge–Claude development as a library of proved singularity-sum manipulations, which is precisely the technical layer your Waves 58–63 kite estimates re-derive by hand.

### 4.2 Bridge two: Kloosterman sums, bilinear forms, and zeta ratios [CONDITIONAL — the load-bearing bridge]

This is the repo's active attack surface and the bridge with the most fresh external inputs. The modern chain runs: Duke–Friedlander–Iwaniec and Bettin–Chandee (N^{1/20}A^{3/20}) → Dong–Robles–Zeindler (N^{1/16}A^{1/8}) → Pascadi's semiprime-modulus c^{−1/12} bound ([arXiv:2511.08445](https://arxiv.org/abs/2511.08445)) → Blomer–Pascadi c^{−1/32} ([arXiv:2607.24311](https://arxiv.org/abs/2607.24311)) → Pascadi's November 2026 N^{1/12}A^{1/3} + twisted zeta moment T^{0.532} ([arXiv:2611.34917](https://arxiv.org/abs/2611.34917)). On the ratios side, Conrey–Snaith 2/2 ratios → Lee's prime-pair theorem with ϑ < (39−√177)/32 ≈ 0.803 ([arXiv:2610.32672](https://arxiv.org/abs/2610.32672)) → GWX's Landau-program paper, which derives binary Goldbach-type results from uniform L-function ratios and proves the function-field analogue unconditionally ([arXiv:2611.18825](https://arxiv.org/abs/2611.18825)).

Honesty requirements: every one of these is [CONDITIONAL] as a bridge to pointwise Goldbach. The ratios route needs ϑ < 1−2η strictly (the repo's B-004/B-014 barrier) — not known for the relevant shifts; Lee's ϑ ≈ 0.803 does not meet it. The bilinear route needs a **signed** Type II estimate on [N^0.43835, √N] that existing bounds, being unsigned, cannot deliver; the repo's Wave-4 audit located the exact obstruction at exponent 0.47560, and prime EH would push any c < 2 across the central semiprime band. Neither Pascadi's bounds nor GWX's ratios are formalized in Lean — importing them as axioms, as the repo does, is legitimate, but the manifest in §8 places their PDFs in the workspace precisely so the axiom statements can be checked against the sources.

### 4.3 Bridge three: the sieve world and the parity problem [RIGOROUS obstruction]

The parity problem is the only bridge in this report that is a **proved barrier** rather than a proved connection: Selberg's switched-sieve analysis shows any sieve of the standard type cannot distinguish primes from semiprimes, and your Wave-5 audit's parity conservation law M(β, 1⁻) = −2I_3(1/β) ≤ 0 quantifies it. The frontier inside this world is Chen's 1+2 (1973), Li–Liu's 1+1.9 with r^{10} ≤ q^9 ([arXiv:2606.05224](https://arxiv.org/abs/2606.05224)), and the conditional 1+1.4 under EH — all three now formalized in [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean), which derives 1+1.8938 in a separate development. This autumn's LWW theorem, Σ_{p≤x} μ(p+2) = o(π(x)) ([arXiv:2610.20242](https://arxiv.org/abs/2610.20242)), solved the Hardy–Littlewood–Chowla model case exactly as Selberg's parity framework predicts a model case *can* be solved — and your audit's finding that its weighting kills semiprime mass is the correct caution against reading it as 1+1 progress. Lichtman's binary Chowla-type bounds ([arXiv:2611.28392](https://arxiv.org/abs/2611.28392)) are the right adjacent tool for semiprime correlations.

The strategic reading: the sieve world supplies the **lower-bound scaffold** (Chen/Li–Liu certify a dense set of representations N = p + P₂) and the **impossibility certificate** (no pure-sieve 1+1). Whatever crosses from 1+1.9 to 1+1 must come from outside this world — which is why bridges 4.2 and 4.4 are the load-bearing ones, and why the repo's Wave-4 signed-Type-II target is stated on a sieve scaffold but requires a non-sieve estimate to close.

### 4.4 Bridge four: additive combinatorics and transference [HEURISTIC — the open bridge]

Green–Tao transference turns a dense set with linear structure into a dense model inside which Szemerédi-type theorems apply; applied to the primes (via the Green–Tao theorem or Maynard-type density results) it proves patterned configurations in primes but has never produced a *binary* Goldbach statement, because transference needs a majorant whose correlation structure is controlled, and the von Mangoldt majorant's binary correlations are precisely the Hardy–Littlewood singular series — circular for this problem. The sharpest known negative fact is Ostmann's inverse Goldbach theorem, formalized in [openai/math](https://github.com/openai/math): the primes are **additively indecomposable**, meaning no decomposition 𝒫 = A + B up to finite symmetric difference exists — so the additive-combinatorics dream "primes = a sumset" is not merely unproved but refuted, and the only remaining transference route is through a dense *model* (pseudorandom majorant), which is exactly the ratios machinery of bridge 4.2.

Honesty grade [HEURISTIC], trending [CONDITIONAL]: if the GWX ratios hypothesis (or Lee's ϑ-range) is ever proved in the needed range, the transference route becomes a theorem pipeline; until then this bridge contributes vocabulary (dense models, linear forms conditions) rather than theorems. For the workspace, the relevant downloads are the GWX and Lee papers plus Friedlander–Iwaniec's *Opera de Cribro* as the sieve counterpart — see §7.

### 4.5 Bridge five: function fields [RIGOROUS on one side, blocked transfer]

Goldbach in 𝔽_q[t] is solved: Hayes 1965 for ℤ[x]-analogues, and in the current generation GWX prove an unconditional binary Goldbach theorem in 𝔽_q[t] for large q ([arXiv:2611.18825](https://arxiv.org/abs/2611.18825)). The function-field circle method works because the "minor arcs" can be handled by algebraic geometry (Weil/Deligne bounds on exponential sums) rather than by zero-free regions — the analogue of GRH in the function field is a theorem. The transfer to ℤ fails at exactly one place: the archimedean prime, where the analogous exponential-sum bounds (the 19/24 theorem and its hoped-for descendants) are analytic rather than algebro-geometric. Grade: [RIGOROUS] as mathematics, [HEURISTIC] as a bridge — every function-field solution so far has required re-proving its analytic inputs over ℤ, and there is no known dictionary that imports the archimedean minor-arc estimate from the finite-place one. Its real value to this program is psychological and strategic: the problem is not "unknowable," and the explicit-constant culture of the function-field proofs is the culture your repo's 2,000,000·√X bound belongs to.

### 4.6 Bridge six: Antihydra, Mahler's 3/2, Collatz — the Π⁰₁ family [PHILOSOPHICAL]

This is the relation the user's notes keep circling, and it deserves the most careful honesty. Antihydra (the 6-state machine 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA, a BB(6) holdout; all 608 holdouts reduced to equivalence classes by 30 October 2026 and simulated to 10^13 steps) halts iff the odd-count along its trajectory exceeds twice the even-count; Mahler's 3/2 problem asks whether fractional parts of ξ(3/2)^n can stay in [0, 1/2); Collatz is the canonical map. Goldbach sits with them in one precise sense: all are **Π⁰₁ statements** — falsifiable by a finite witness, provable only by an argument — so for all of them, independence from ZFC (or PA) would *imply truth*, since a counterexample (a non-Goldbach even number, a halting trace) would itself be a proof of falsity. This is the rigorous content of the analogy, and it is real: a machine-checked 25-state Goldbach-Turing machine (down from 43, then 27) and a 120-state RH machine exist as Lean-verified landmarks, and the same Busy Beaver program that hunts Antihydra's 6-state holdouts is, in effect, hunting Π⁰₁ hardness across the board ([bbchallenge](https://wiki.bbchallenge.org), [rwst/Antihydra-Basics](https://github.com/rwst/Antihydra-Basics)).

Everything beyond that shared Π⁰₁ logic is [PHILOSOPHICAL]. The "2-vs-3 mixing" obstruction — Goldbach needs one more prime than the sieve can certify (2 vs 3 prime factors), Antihydra needs one more odd cell than its recurrence can shed (2 vs 3 in ⌊3x/2⌋) — is a genuine structural rhyme, and the "probvious" epistemics (every experimental trace supports the claim; no proof is known) are shared. But there is **zero technique overlap**: bbchallenge's deciders are symbolic simulation and closed-set arguments, while Goldbach's walls are L² budgets and parity conservation, and no implication in either direction is known. Mahler's 3/2 problem, despite the shared (3/2)^n theme, has no known implication for Antihydra's halting. Recommendation: keep this bridge in the program as the **falsification-and-independence watchdog** (§9), not as a source of lemmas; its practical gift is the 25-state machine, which certifies that "Goldbach is hard for short propositional proofs" in a way the program can cite.

### 4.7 Bridge seven: the Lean/AI verification substrate [RIGOROUS infrastructure]

The substrate changed more than the mathematics this autumn. Available now, all machine-checked: mathlib4 (the base library); [lsernau/grh-lean](https://github.com/lsernau/grh-lean) + [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (GRH, verified by Sutherland/Rubinstein/Arledge); [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach) (complete Helfgott formalization — and its HYPOTHESES.md documents **actual errors found in Helfgott's published book**, e.g. (5.32)/(5.36) false at v = 2, repaired in Lean, which is a standing lesson: even Annals-level explicit proofs need machine audit); [gersh/ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean) (Bialer's trust-boundary-engineered alternative with native certificates); [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean) (Chen 1+2 + Li–Liu 1+1.9 + Wu 1+1.8938); [subfish-zhou/conditional-goldbach-lean](https://github.com/subfish-zhou/conditional-goldbach-lean) (conditional Goldbach under GRH and spectral assumptions — the closest sibling to your repo and the natural merger/consortium partner); [Garald1/RSBounds](https://github.com/Garald1/RSBounds) (Helfgott's Riemann–Siegel bounds, Apache-2.0, pinned by calr3); [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) (PNT + zero-density tracks feeding B-010/B-011); [openai/math](https://github.com/openai/math) (Ostmann inverse Goldbach and other formalized classics); and the [Left to Solve](https://lefttosolve.com) registry of 57,410 Lean-4-stated open problems, where a Goldbach entry can live once the statement layer stabilizes.

### 4.8 The web in one table

| # | Bridge | Grade | What it gives the program | What it cannot give |
|---|---|---|---|---|
| 1 | GRH / spectral (Alpöge–Claude; Maynard–Pandey–Radziwiłł 19/24) | RIGOROUS (unconditional inputs) | Exceptional-set theorems now unconditional; discharge of repo axioms; new minor-arc majorant | Pointwise binary Goldbach (B-011 zero-pair wall survives GRH) |
| 2 | Kloosterman / bilinear / zeta ratios (Pascadi; Lee; GWX) | CONDITIONAL | The two live attack surfaces: signed Type II; ratios ϑ < 1−2η | Any unconditional 1+1 today; unformalized inputs |
| 3 | Sieve world (Chen; Li–Liu; LWW; Lichtman) | RIGOROUS obstruction | Lower-bound scaffold 1+1.9; proved parity barrier; model-case calibration | A pure-sieve 1+1 (proved impossible) |
| 4 | Additive combinatorics (Green–Tao; Ostmann) | HEURISTIC | Vocabulary of dense models; negative certainty (Ostmann) | Sumset structure of primes (refuted by Ostmann) |
| 5 | Function fields (Hayes; GWX 𝔽_q[t]) | RIGOROUS there, blocked transfer | Proof the problem is solvable; explicit-constant culture | Archimedean minor-arc estimates |
| 6 | Π⁰₁ dynamics (Antihydra; Mahler; Collatz) | PHILOSOPHICAL | Independence⇒truth logic; 25-state hardness landmark; falsification culture | Zero lemmas, zero implications, zero technique overlap |
| 7 | Lean/AI substrate | RIGOROUS infrastructure | All heavy theorems as dependencies; audit of published errors (Helfgott book) | — |

---

## 5. The Attack Program: Milestones M0–M5

The program below is sequenced by leverage-per-effort and by falsifiability. M0 is bookkeeping with a large reputational return; M1 closes the repo's only "supplied but unverified" citation; M2 and M3 are the two live mathematical walls, run in parallel with an explicit pivot rule; M4 consolidates; M5 is the only step that would actually settle pointwise binary Goldbach, and the program treats it as a **multi-year wager**, not a plan. Each milestone carries its own kill criterion — the program prefers a dead wall documented to a live wall vague.

| Milestone | Content | Depends on | Success criterion | Kill / pivot criterion |
|---|---|---|---|---|
| **M0** | Import grh-lean; discharge the 5 GRH axioms; publish v2.0 "unconditional" release note; vendor the six cited arXiv PDFs; merge B-004/B-014 | None (pure engineering) | `#print axioms` on the exceptional-set theorem shows only Lean's base trio | — (cannot fail; worst case is dependency friction) |
| **M1** | Adopt calr3's `BinaryGoldbachInput` + kernel-checked Proth ladder (10^27) in place of the bare 4·10^18 citation; begin independent small-scale re-verification (10^6 → 10^9 → …) | M0 | Repo has a replayable finite-verification path documented alongside the citation | If ladder-adoption proves too heavy, keep OeSHP14 citation but state it as an explicit hypothesis like calr3 does — this is already an improvement |
| **M2** | **The zero-phase wall:** numerically probe liminf P_N° at Q = ⌊N^{2/3}⌋ for N up to computationally reachable ranges; attempt a signed two-zero majorant retaining the common phase N^{i(γ+γ′)}; absorb Pascadi's T^{0.532} twisted moment and the 19/24 exponential sum | M0 | Either a proof that liminf > −1/3 (which, per Wave 63's reduction, closes pointwise Goldbach), or a proved upper bound liminf ≤ −1/3 killing the criterion | If liminf ≤ −1/3 is proved, or no numerical signal of positivity emerges by N ≈ 10^12-equivalent scale: criterion route dead → full pivot to M3 |
| **M3** | **The bilinear wall:** prove the signed Type II estimate on [N^0.43835, √N]; exploit prime EH ⇒ c < 2 on the central band; import subfish-zhou's sieve scaffold; attack the 0.47560 obstruction and the prime×prime / prime×semiprime skeleton with Pascadi's c^{−1/12} / c^{−1/32} bounds | M0, M1 | Signed Type II with total mass exceeding the parity-conservation deficit (B-012's B/U ≤ 1−c with c > 0 on support) | If Maynard-type II(3/5) plus every published bilinear bound provably cannot reach 0.43835 (a definable "saturated scaffold" state), pivot to M5-style axiom exploration |
| **M4** | Consolidate: formalize Pascadi 2611.34917's input statements as repo axioms with vendored PDFs; register the stable statement layer on Left to Solve; consortium contact with subfish-zhou (conditional-goldbach-lean) and calr3 to avoid duplicate formalization of shared inputs | M0–M1 | claims.json shows every external input either proved-in-repo, imported, or vendored-and-axiomatized with PDF checksums | — |
| **M5** | Long-game exploration: ratios conjecture in the needed ϑ-range (via function-field analogues or new spectral ideas); zero simplicity + pair correlation as an explicit hypothesis package; independence-watchdog liaison with the bbchallenge program (25-state Goldbach machine as the cited hardness certificate) | M2/M3 outcome | New theorem, or a precisely-stated conditional package the field can attack | Standing; reviewed quarterly against §9's falsification list |

Two program-level rules deserve explicit statement. First, **M2 and M3 run in parallel, not in sequence**, with a single pivot trigger: the moment M2's kill criterion is met, M3 absorbs all analytic effort, and vice versa; the Wave-63 reduction guarantees these are the only two doors, so the program should never fund a third door informally. Second, every heuristic artifact (comet data, zero-phase numerics, Monte-Carlo bilinear statistics) lives in a `heuristics/` directory with a README stating that nothing there is evidence of a theorem; the Goldbach comet figure below — computed fresh for this report, r₂(N) up to N = 100,000 with the mod-3 banding visible — is the canonical example of data that guides conjecture and settles nothing.

![The Goldbach comet: r₂(N) for even N ≤ 100,000](assets/fig_comet.png)

---

## 6. Recommended Repos to Clone

Priority is ordered by leverage for this program. "Tier 1" items are load-bearing for the next 6 months; "Tier 2" are dependencies or comparators; "Tier 3" are context and culture.

| Tier | Repo | Why | Clone command |
|---|---|---|---|
| 1 | [subfish-zhou/conditional-goldbach-lean](https://github.com/subfish-zhou/conditional-goldbach-lean) | Sister project: conditional Goldbach under GRH + spectral assumptions, with TeX and comparator audits — the natural consortium partner and the Lean home for your conditional branches | `git clone https://github.com/subfish-zhou/conditional-goldbach-lean.git` |
| 1 | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) | The proved GRH, readable edition, Apache-2.0, toolchain-pinned; discharges your 5 GRH axioms | `git clone https://github.com/lsernau/grh-lean.git` |
| 1 | [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach) | Complete Helfgott formalization; source-checked `BinaryGoldbachInput` + kernel-checked 2.5×10⁸ Proth ladder; documented errata for Helfgott's book — your M1 dependency and your audit methodology template | `git clone https://github.com/calr3/ternary-goldbach.git` |
| 1 | [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean) | Chen 1+2 + Li–Liu 1+1.9 formalized (and Wu 1+1.8938 development); closes B-015 by import; the sieve scaffold for M3 | `git clone https://github.com/subfish-zhou/goldbach-lean.git` |
| 1 | [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | PNT and active zero-density formalization tracks; feeds B-010/B-011 | `git clone https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git` |
| 2 | [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) | Community-cleaned GRH proof (main branch based on grh-lean readable edition); verification provenance and CI | `git clone https://github.com/leanprover-community/riemann-hypothesis.git` |
| 2 | [Garald1/RSBounds](https://github.com/Garald1/RSBounds) | Helfgott's Riemann–Siegel bounds (Apache-2.0); Lake-pinned by calr3; reusable explicit-zeta machinery | `git clone https://github.com/Garald1/RSBounds.git` |
| 2 | [gersh/ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean) | Alternative ternary-Goldbach formalization with explicit trust boundary and native certificates; different engineering choices worth studying before M4 | `git clone https://github.com/gersh/ternary-goldbach-lean.git` |
| 2 | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | Base library; pin to the same toolchain as the projects above | `git clone https://github.com/leanprover-community/mathlib4.git` |
| 2 | [openai/math](https://github.com/openai/math) | Formalized classics incl. Ostmann inverse Goldbach — the additive-indecomposability certificate behind §4.4 | `git clone https://github.com/openai/math.git` |
| 3 | [rwst/Antihydra-Basics](https://github.com/rwst/Antihydra-Basics) | Lean config lemmas for the Antihydra machine; the Π⁰₁ watchdog's formal seed (early stage — treat as culture, not machinery) | `git clone https://github.com/rwst/Antihydra-Basics.git` |
| 3 | [bbchallenge/Coq-BB5](https://github.com/bbchallenge/Coq-BB5) | The Busy Beaver formalization program (Coq/Rocq; partial BB(6) work in progress); home culture of the 25-state Goldbach machine and the Antihydra deciders | `git clone https://github.com/bbchallenge/Coq-BB5.git` |
| 3 | [nisbenz/goldbach-grh-lean](https://github.com/nisbenz/goldbach-grh-lean) | Your own repo — keep a pristine `upstream` remote plus a working fork so M0's dependency surgery never touches the claims map | `git clone https://github.com/nisbenz/goldbach-grh-lean.git` |

One deliberate omission: no repo currently formalizes Pascadi's bilinear bounds, GWX/Lee ratios, or Maynard–Pandey–Radziwill's 19/24 theorem; §7's paper downloads fill that gap at the PDF level, and M4 decides which one becomes a formalization target first. The recommendation order is 19/24 first (it is the input to the strongest unconditional exceptional-set results and the natural companion to grh-lean), Pascadi second (feeds the kite), ratios third.

## 7. Recommended Papers to Download

Grouped by role. All arXiv IDs below were verified against live listings during this research; download with `curl -L https://arxiv.org/pdf/<ID> -o papers/<name>.pdf`.

| Role | Paper | ID / link | Why |
|---|---|---|---|
| Exceptional set | Pintz–Althöfer, *The Goldbach exceptional set: an exponent 7/12 and conditional refinement* | [arXiv:2610.15559](https://arxiv.org/abs/2610.15559) | The g(θ) formula; your E(X) bound's new context; the OpenAI-quasi-RH-to-7/12 pipeline |
| Exceptional set | Li–Liu, *Fourth moments of prime exponential sums and exceptional sets…* | [arXiv:2610.26756](https://arxiv.org/abs/2610.26756) | E(X) ≪ X^{1/2+ε}; the L²/fourth-moment method your B-010 gap must beat or use |
| Exceptional set | Pintz, *A new explicit formula… I* and *II* | [arXiv:1804.05561](https://arxiv.org/abs/1804.05561), [arXiv:1804.09084](https://arxiv.org/abs/1804.09084) | The explicit-formula layer your Waves 58–63 re-derive; 0.72 exponent record |
| Minor arcs | Maynard–Pandey–Radziwiłł, *Exponential sums over primes* | [arXiv:2608.14777](https://arxiv.org/abs/2608.14777) | 19/24 vs 4/5; the freshest minor-arc input in a century of the method |
| Zero density | Guth–Maynard, *New large value estimates for Dirichlet polynomials* | [arXiv:2405.20552](https://arxiv.org/abs/2405.20552) | N(σ,T) ≪ T^{30/13(1−σ)}; recompute B-010's 1/4 gap against it |
| Parity / Chowla | Lü–Wang–Wu, *…HL–Chowla…* (Σμ(p+2) = o(π(x))) | [arXiv:2610.20242](https://arxiv.org/abs/2610.20242) | The model case your Wave-5 audit must cite precisely (zero semiprime weight) |
| Parity / Chowla | Lichtman, *binary Chowla-type bounds* | [arXiv:2611.28392](https://arxiv.org/abs/2611.28392) | Semiprime correlations; the right neighbor of LWW |
| Bilinear | Pascadi, *semiprime moduli Kloosterman* | [arXiv:2511.08445](https://arxiv.org/abs/2511.08445) | c^{−1/12}; the kite's sharpest tool |
| Bilinear | Blomer–Pascadi | [arXiv:2607.24311](https://arxiv.org/abs/2607.24311) | c^{−1/32} refinement |
| Bilinear | Pascadi, *N^{1/12}A^{1/3} + twisted zeta moment T^{0.532}* | [arXiv:2611.34917](https://arxiv.org/abs/2611.34917) | The November input your Waves 58–63 have not yet absorbed |
| Ratios | Lee, *prime pairs from uniform zeta ratios* | [arXiv:2610.32672](https://arxiv.org/abs/2610.32672) | ϑ < (39−√177)/32 ≈ 0.803 |
| Ratios / Landau | GWX, *Landau's problems via L-function ratios* | [arXiv:2611.18825](https://arxiv.org/abs/2611.18825) | The ϑ < 1−2η barrier (B-004/B-014); function-field unconditional Goldbach |
| Function field | Perelli–Pintz, *exceptional set among squares* | [arXiv:2610.29470](https://arxiv.org/abs/2610.29470) | X^{19/24} band; adjacent-problem calibration |
| Survey | Bhowmik–Grimmelt, *Pintz survey / sparse HL ⇒ no Siegel zeros* | [arXiv:2607.27282](https://arxiv.org/abs/2607.27282) | The field's own map of the exceptional-set method |
| Spectral state | Lamzouri, *simplicity / pair correlation state* | [arXiv:2609.02882](https://arxiv.org/abs/2609.02882) | Documents what GRH does not give (B-011's residual inputs) |
| Ternary (context) | Helfgott, *The ternary Goldbach problem*; *…is true*; major/minor arcs | [arXiv:1501.05438](https://arxiv.org/abs/1501.05438), [arXiv:1312.7748](https://arxiv.org/abs/1312.7748), [arXiv:1205.5252](https://arxiv.org/abs/1205.5252), [arXiv:1305.2897](https://arxiv.org/abs/1305.2897) | The only solved Goldbach; calr3's formalization target; read alongside HYPOTHESES.md's errata |
| Sieve frontier | Li–Liu 1+1.9 | [arXiv:2606.05224](https://arxiv.org/abs/2606.05224) | B-015's target; formalized by subfish-zhou — download to verify their statement matches |
| Linnik–Goldbach | Pintz–Ruzsa K=8 line; *6 powers of 2* | [arXiv:2610.15784](https://arxiv.org/abs/2610.15784) | Primes-plus-powers structure; adjacent additive scaffold |

Books (no arXiv): Friedlander–Iwaniec, *Opera de Cribro* (AMS Colloquium) — the sieve bible behind bridge 4.3; Iwaniec–Kowalski, *Analytic Number Theory* (AMS Colloquium 53) — the analytic layer for B-010/B-011; Vaughan, *The Hardy–Littlewood Method* (Cambridge) — the circle-method reference your P_N° criterion descends from.

## 8. Workspace Layout and Setup Script

Suggested layout — mirrors the manifest above, keeps `papers/` as the single vendored-PDF directory referenced by `map/claims.json`, and isolates heuristics from proof:

```
workspace/
├── repos/                  # the 14 clones of §6, one directory each
├── papers/                 # the 20+ PDFs of §7, named by arXiv ID
├── heuristics/             # comet data, zero-phase numerics (README: not evidence)
├── notes/                  # your reading notes, one file per paper
└── TOOLS.md                # toolchain pins (elan, lean-toolchain, lake versions)
```

Copy-paste setup (assumes `elan` installed; run from `workspace/`):

```bash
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
  curl -L "https://arxiv.org/pdf/${id}" -o "${id}.pdf" && sleep 2
done
cd ..
echo '# Toolchain pins' > TOOLS.md
for r in repos/*/; do
  if [ -f "${r}lean-toolchain" ]; then
    echo "${r}: $(cat ${r}lean-toolchain)" >> TOOLS.md
  fi
done
```

Respect each repo's build instructions — several are hour-scale builds (calr3's full build is ~8.5 h on 4 cores; Comparator's independent replay took 98 h). Use `lake exe cache get` first, never clean `.lake/` between updates, and record every successful build's commit hash in `TOOLS.md` so the workspace stays a reproducible artifact rather than a pile of checkouts.

## 9. Risk Register and Falsification Criteria

A research program on a 284-year-old conjecture survives by knowing how it would die. The register below is ordered by likelihood of occurrence, not severity. The standing rule: any item triggered produces a journal entry in `attack/JOURNAL.md` and a claims-map update within one working session — the repo's own discipline, which this report found to be its most professional feature.

| Risk | Early indicator | Response |
|---|---|---|
| M2's liminf P_N° is numerically ≤ −1/3 at accessible scales | Zero-phase numerics flatten below −1/3 by N ≈ 10^12-equivalent | Trigger M3 pivot; publish the negative result — it would be the first rigorous *death certificate* for the zero-phase route, valuable to the field |
| The 0.47560 bilinear obstruction is provably saturated | Scaffold audit shows Maynard II(3/5) + best published bounds cannot reach 0.43835 | Document "saturated scaffold" theorem; M3 downgrades to axiom-exploration; program weight shifts to M5 |
| A cited autumn-2026 preprint is withdrawn or refuted | Any of 2610.15559 / 2610.26756 / 2610.20242 / 2611.18825 / 2611.34917 gets a critical erratum | claims.json entries flip to `retracted`; dependent waves re-audited — exactly the workflow the Wave-5 LWW audit already rehearsed |
| Dependency surgery (M0) breaks the claims map | Build time blowup or axiom leakage after grh-lean import | Pin grh-lean to the verified commit (72fead1 or the community `main` equivalent); never track its `master` blindly |
| Scope creep into "probvious" heuristics | Heuristic notebooks claiming evidential weight | Enforce the `heuristics/` README rule; cite the 25-state machine and the 10^13-step Antihydra simulations as the standing demonstration that simulation ≠ proof |
| Consortium collision with subfish-zhou | Both projects formalizing the same input (e.g. the 19/24 theorem) | Open an issue in both repos before starting; the field is small enough that coordination is cheap and duplication is the only true waste |
| GRH-proof aftershocks | New sub-proofs (zero simplicity, pair correlation) claimed inside the Alpöge–Claude framework | Re-verify against Sutherland/Rubinstein dashboards before citing; treat the proof as infrastructure, not as an oracle |

The final falsification criterion is the conjecture itself: any even N with r₂(N) = 0 kills the program instantly and immortalizes its author. The comet data computed for this report — 50,000 even integers to 100,000, minimum r₂ = 1, maximum 2,168 at N = 99,330, the mod-3 banding clearly visible — is the program's reminder that the empirical wall is infinitely far away and the theoretical wall is at √X; the entire content of modern additive number theory lives in that gap.

---

*This report is a research summary for the working group. All theorem attributions were checked against primary sources (arXiv listings, GitHub repositories, and the verifiers' public dashboards) as of 30 November 2026; heuristic and philosophical bridges are labeled as such in §4 and should not be cited as mathematics.*
