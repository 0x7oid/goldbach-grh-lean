# Applied findings — Kimi Agent Goldbach Research Update (2026-11-30)

Source artifacts in this directory (verbatim copies + original zip). Original zip:
`/home/eequaled/Downloads/Kimi_Agent_Goldbach Research Update.zip`; sha256 of vendored copy matches source.

**Honesty label (binding, per `AGENTS.md` §0 and `attack/ARCHITECTURE.md`).** This update is
*external research, unverified by us*. Nothing in it flips any claim to `checked`, `conditional`,
or `resolved`, and no GRH axiom is discharged by reading a report. The source itself grades its
seven bridges [RIGOROUS]/[CONDITIONAL]/[HEURISTIC]/[PHILOSOPHICAL]; we preserve those grades and
treat every external theorem (including "GRH proved 20 Nov 2026", arXiv IDs, exponents, and
formalized-ladder claims) as `external`/unverified until we re-check it ourselves. Pointwise
binary Goldbach remains **open**.

## What was applied

1. **Vendored source.** Report + manifest + 3 figures + original zip →
   `attack/research/kimi-agent-goldbach-research-update/`.
2. **Vendored papers.** 23 arXiv PDFs cited by the update → `papers/` with `CHECKSUMS.sha256`;
   IDs re-verified by successful download + first-page title match. Books not vendored (no arXiv).
3. **Attack map.** External findings appended to relevant blocker notes; cross-links added;
   two new open blockers for the highest-leverage *new* routes from the update (not previously
   tracked), still requiring checked evidence to close:
   - `B-018` — M0: import `lsernau/grh-lean` (externally-claimed proved GRH, unverified by us) as
     a Lake dependency and discharge the repo's GRH/ERH axioms; `#print axioms` on the
     exceptional-set theorem shows only `propext`/`Classical.choice`/`Quot.sound`.
   - `B-019` — M1: adopt `calr3/ternary-goldbach` `BinaryGoldbachInput` + kernel-checked Proth
     ladder (10^27) as the B-007 finite-verification input; independent small-scale re-verification.
   See §Discrepancies for what was NOT applied.
4. **Feed.** `news` events appended for key arXiv IDs; `blocker_opened` for B-018/B-019;
   one `research`-style `news` event for this update. `attack/map/feed.jsonl` stays append-only.
5. **Journal.** Entry appended to `attack/JOURNAL.md`.
6. **Issues.** Progress notes appended as comments on existing GitHub issues; new issues opened
   for B-018/B-019. No issue is closed; no status is promoted. (Per AGENTS.md, agents do not push
   or close; owner integrates.)

## Per-blocker mapping from the update's §3.2 / §5 (adjusted to current map)

| Update item | Applied to | Notes |
|---|---|---|
| #2/B-002 GRH proved; HL E(X) ≪ X^{1/2+ε} unconditional | B-002 + B-018 | recommendation only; nothing discharged |
| #3/B-003 LWW model case; Lichtman | B-003 | honesty guard kept; "model case solved" ≠ 1+1 |
| #4/B-004 GWX ϑ < 1−2η; vendor PDF; merge B-014 | B-004 + B-014 | PDF vendored; cross-link; NOT merged (owner decision) |
| #5/B-005 classical GRH vs GL₂ Grand RH | B-005 | re-scope note; open hypothesis retained |
| #7/B-007 calr3 ladder alt to 4·10^18 | B-007 + B-019 | not a replacement for our own re-verification |
| kite #9 | B-012/B-013 | current map has no B-009 kite (see discrepancies) |
| #10 skeleton Ω(q)=3 pockets | B-012 + B-013 | ProofAtlas collar task suggested, not imported |
| #11/B-010 Guth–Maynard recompute; Pascadi T^{0.532}; Li–Liu 4th moments | B-010 | PDFs vendored |
| #12/B-011 zero simplicity/pair correlation; Pascadi T^{0.532}; M2 numerics | B-011 | open; nothing checked |
| B-012–B-015 | B-012, B-013, B-014, B-015 | B-013 Z/32Z regression test kept; B-015 not closed |
| Wave 4 signed Type II | B-012 | M3 wall retained |
| v2.0 release note recommendation | (not applied) | would need B-018 verified first; not our call |
| heuristics/ directory rule | (recommended) | we did not create heuristics artifacts |
| workspace manifest M0–M5 program | `Goldbach_Deep_Research_Report.md` §5 | recorded; execution is per-blocker via desk |

## Discrepancies found vs current repo (recorded, not silently reconciled)

- The update was written against an earlier snapshot: it cites **79 checked claims, 464 verified
  declarations, 11 open issues #2–#12**; after syncing upstream `main` we have **17 blockers,
  11 open**, more checked claims, ~57+ Lean files, and `attack/lean` pinned to **Lean v4.36.0**
  (the update says nothing about toolchains; repo README's v4.16.0 refers to `lean/`, not
  `attack/lean`). Numbers above are the update's, not re-verified by us.
- Update references **B-009 kite**; current `B-009` is a resolved weak-first blocker. Kite findings
  (Pascadi 2511.08445, 2611.34917; Blomer–Pascadi 2607.24311) map to **B-012/B-013** here.
- Update §3.2 table cites issue numbers #9/#10/#11/#12 loosely ("#9 kite", "#10 skeleton",
  "#12/B-012–B-015"); current GitHub mapping is #9=B-012, #10=B-013, #11=B-014, #12=B-015.
- B-015 numbers disagree: update says repo narrowing "1.8999998 uncond / 1.39998 under EH";
  synced upstream says repo-derived `b=1.899956` (uncond.) / `b=1.393854` (WEH 0.999), and
  external Li–Liu 1+1.9 `a=1.9`, `r^{10} ≤ q^9`. B-015 stays open; discrepancy logged, not resolved.
- Update says B-004's arXiv:2611.18825v1 PDF is "not in repo"; it now is (`papers/2611.18825.pdf`);
  the ϑ < 1−2η barrier is unchanged.
- Update calls GWX function-field Goldbach unconditional and classical GRH proved; we did not
  re-verify `lsernau/grh-lean` or the GWX proofs. B-018 exists to check the first.
- Update says merge B-004/B-014; synced upstream note already says "consolidated with B-004"
  in prose. We add cross-links; we do not merge blockers or close issues without owner sign-off.
