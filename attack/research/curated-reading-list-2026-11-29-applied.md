# Applied findings — curated reading list (2026-11-29)

Companion to `curated-reading-list-2026-11-29.md`. **External research, unverified by us; nothing
promoted to `checked`.** No new blocker created solely for these; routes attach to existing
blockers. No issue closed; no push.

## What was applied

1. **Vendored verbatim** user list at `attack/research/curated-reading-list-2026-11-29.md`.
2. **Vendored 10 additional arXiv PDFs** in `papers/` (23 Kimi + 10 = 33 total), re-checked
   download + first-page title, `CHECKSUMS.sha256` regenerated:
   `2405.05727`, `2207.09452`, `2407.14368`, `2109.02851`, `math-0404188` (arXiv:math/0404188),
   `1403.2957`, `2106.09001`, `math-0610050` (arXiv:math/0610050), `math-0405581`
   (arXiv:math/0405581), `2606.14804`. Helfgott 4 already vendored; 2606.05224 already vendored;
   2607.27282 already vendored.
   Non-arXiv item **Kumchev–Tolev**, *An invitation to additive prime number theory*, Serdica
   Math. J. 31 (2005): recorded, NOT vendored (no arXiv; no source given).
3. **Repositories verified to exist** (`git ls-remote HEAD`) and **shallow-cloned** into gitignored
   `repos/` (NOT nested tracked repos; upstream kept pristine; no builds run; contents not
   re-verified). `repos/` added to `.gitignore`.
   - `subfish-zhou/goldbach-lean` (most mature Goldbach Lean repo; Chen 1+2 + Li–Liu 1+1.9 +
     Wu 1+1.8938) — user notes "(subfish-zhou / JesseJShaffer)"; remote owner = `subfish-zhou`.
   - `calr3/ternary-goldbach`, `subfish-zhou/conditional-goldbach-lean`, `lsernau/grh-lean`
     (HEAD `72fead1…`, matches Kimi's pinned verified commit; see **B-018**).
   - `addq0320-alt/goldbach-grh-lean4`, `sthubbar/goldbach-lean` (cloned as `repos/sthubbar-goldbach-lean`,
     separate from `repos/goldbach-lean` = subfish-zhou), `eospino12/GoldbachPsido`,
     `seisner1967-hash/goldbach-horizon`.
4. **Read source statement for B-015.** `repos/goldbach-lean/Goldbach/OnePlusOneNine.lean`:
   `one_plus_one_nine` = `N = p + r*q ∧ r^10 ≤ q^9`, `r=1 ∨ r.Prime`, `q.Prime`, sufficiently
   large even `N` (external Lean source read; **not** kernel-re-run here). So external Li–Liu
   1+1.9 `a=1.9` is confirmed. **B-015 discrepancy remains** about *our* derived narrowing
   (Kimi `1.8999998/1.39998` vs synced upstream `1.899956/1.393854`); logged, not resolved.
5. **Map.** Appended honest notes (citing the source list) to B-003 (parity barrier + 2606.14804),
   B-012 (Ford–Maynard, Lichtman, Li, transference context, caveat), B-015 (explicit Chen
   2207.09452; Runbo Li 2405.05727; Lichtman linear sieve 2109.02851 = Lichtman-only; NOT
   "Lichtman & Pascadi"; subfish-zhou source read). **No status changes.**
6. **Feed.** `news` events appended for each new arXiv id + repos. **Journal.** entry appended.

## Discrepancies / honesty notes

- User says **"Lichtman & Pascadi — modified linear sieve"** (arXiv:2109.02851). Verified source:
  author **Jared Duker Lichtman** only; title *A modification of the linear sieve, and the count
  of twin primes*; it cites level-of-distribution extensions by others incl. Maynard x^{7/12};
  its own level is x^{10/17}. User's separate note that **Lichtman and Pascadi** supplied "new
  distribution levels" used by Li (Runbo Li 2405.05727) is a different attribution; **not merged**.
- User says repo 17 "(subfish-zhou / JesseJShaffer)". Remote owner = `subfish-zhou`; **JesseJShaffer**
  appears only in user text; not independently verified. Recorded verbatim + verified remote.
- User says 2606.14804 "Formalizes the parity barrier quantitatively for the first time." We
  vendored + title-checked; **content not verified**. Not applied to B-003 as `checked`.
- User's "RECOMMENDED DOWNLOAD ORDER" preserved verbatim; **not executed as a build plan**;
  clones are shallow, unbuilt.
- ROUTE 1 header line "These papers show..." preserved; original "## 🔴 ROUTE 1" emoji marker
  dropped in copy (numbering kept); nothing substantive removed.
- **Caveat in source kept:** Lichtman-style weights may yield twin-prime improvements but
  "have nothing new to say for the Goldbach problem"; explicit Chen (2207.09452) is for combining
  with numerical verification; transference does NOT produce binary Goldbach; parity barrier
  (24 + Kimi B-003) unaffected; **Goldbach remains open.**
