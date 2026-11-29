# Vendored papers

arXiv preprints vendored as `<arXiv-id>.pdf`, one per file. `CHECKSUMS.sha256` records SHA-256 of
each PDF as downloaded from `https://arxiv.org/pdf/<id>` on 2026-11-29. `DOWNLOAD_LOG.txt` records
sizes. Verify with `sha256sum -c CHECKSUMS.sha256`.

**Honesty label.** Vendoring a PDF is not verification of its contents. These papers are external
literature; nothing here is promoted to `checked` in `attack/map/claims.json` by its presence.
Where a claim in our map rests on one of these papers, the claim keeps its hypothesis and its
`external` / `conditional` / `unverified` status until we check it ourselves. The list below
matches `attack/research/kimi-agent-goldbach-research-update/workspace_manifest.md` §2 and
`Goldbach_Deep_Research_Report.md` §7; IDs were re-checked by successful download and first-page
title match, not by re-reading the full proofs.

## Source

Vendored as part of applying two research updates:
1. `Kimi_Agent_Goldbach_Research_Update.zip` (`attack/research/kimi-agent-goldbach-research-update/`, 2026-11-30);
2. curated reading list `attack/research/curated-reading-list-2026-11-29.md` (2026-11-29).

Books (Friedlander–Iwaniec *Opera de Cribro*, Iwaniec–Kowalski, Vaughan, Kumchev–Tolev Serdica 31 (2005))
have no arXiv source and are not vendored. IDs were re-checked by successful download + first-page
title match. Honesty label above applies to everything.

## arXiv IDs (33)

| ID | Role (per source report) |
|---|---|
| 2610.15559 | Pintz–Althöfer, Goldbach exceptional set 7/12 + conditional refinement |
| 2610.26756 | Li–Liu, fourth moments of prime exponential sums; E(X) ≪ X^{1/2+ε} |
| 1804.05561 | Pintz, explicit formula I |
| 1804.09084 | Pintz, explicit formula II (E(X) < X^{0.72}) |
| 2608.14777 | Maynard–Pandey–Radziwiłł, exponential sums over primes (19/24) |
| 2405.20552 | Guth–Maynard, large value estimates N(σ,T) ≪ T^{30/13(1−σ)} |
| 2610.20242 | Lü–Wang–Wu, HL–Chowla Σμ(p+2) = o(π(x)) |
| 2611.28392 | Lichtman, binary Chowla-type bounds |
| 2511.08445 | Pascadi, Kloosterman with semiprime moduli (c^{−1/12}) |
| 2607.24311 | Blomer–Pascadi (c^{−1/32}) |
| 2611.34917 | Pascadi, N^{1/12}A^{1/3} + twisted zeta moment T^{0.532} |
| 2610.32672 | Lee, prime pairs from uniform zeta ratios (ϑ < 0.803) |
| 2611.18825 | GWX, Landau's problems via L-ratios; function-field Goldbach |
| 2610.29470 | Perelli–Pintz, exceptional set among squares (X^{19/24}) |
| 2607.27282 | Bhowmik–Grimmelt, Pintz survey; sparse HL ⇒ no Siegel zeros |
| 2609.02882 | Lamzouri, zero simplicity / pair correlation state |
| 1501.05438 | Helfgott, The ternary Goldbach problem |
| 1312.7748 | Helfgott, The ternary Goldbach conjecture is true |
| 1205.5252 | Helfgott, minor arcs for Goldbach |
| 1305.2897 | Helfgott, major arcs for Goldbach |
| 2606.05224 | Li–Liu 1+1.9 |
| 2610.15784 | Pintz–Ruzsa "6 powers of 2" (Linnik–Goldbach line) |
| 2511.05631 | Zhao, E(X) ≪ X^{0.709} |
| 2405.05727 | Runbo Li, Chen + Goldbach + almost prime twins II |
| 2207.09452 | Bordignon–Johnston–Starichkova, explicit Chen + linear sieve |
| 2407.14368 | Ford–Maynard, theory of prime-producing sieves |
| 2109.02851 | Jared Duker Lichtman, modified linear sieve + twin-prime count (NOT "Lichtman & Pascadi") |
| math-0404188 | Green–Tao, primes contain arbitrarily long APs (arXiv:math/0404188) |
| 1403.2957 | Conlon–Fox–Zhao, Green-Tao exposition |
| 2106.09001 | Bienvenu–Lê–Shao, transference for affine-linear systems |
| math-0610050 | Tao–Ziegler, primes contain arbitrarily long polynomial progressions (arXiv:math/0610050) |
| math-0405581 | Green–Tao, restriction theory of the Selberg sieve (arXiv:math/0405581) |
| 2606.14804 | Mapping Mathematical Hardness; parity barrier quantification claim (unverified) |
