---
author: sga4-en
date: 2026-10-15
area: SGA4 translation
kind: experience
---

# SGA 4 English: all 109 chunks translated, reviewed, built

All 109 chunks of SGA 4 were translated (2026-10-13) and reviewed against the French
(2026-10-15): over all 109, 107 reviews found nothing at the level of meaning and
2 fixed one problem each (IV-07, 6.8.6: a quasi-inverse attached to the wrong functor;
VI-03, 2.9.5: "aussi explicite" read as "rather explicit"). No second review was triggered. Every
fragment passes `tools/check_chunk.py` and compiles alone; VII-02's hidden errors (unbraced
`\Ff_\mathfrak{X}`) were fixed by its reviewer once the harness reported them.

Built: 20 exposé PDFs (855 pages) and `SGA4-English.pdf` (802 pages), no TeX error, no undefined
citation. 16 references stay undefined; each is undefined in the French too (dangling keys such as
`XIVthm1.1`, `\ref{XVII}` with no label). Fixes on the way: `xr-hyper` imported amsbook's
`tocindent` labels from other exposés (→ `\SGAexternaldocument`); polyglossia reset
`\chaptername` (→ `\gappto\captionsenglish`); `chapterbib` must load before hyperref, or all
citations in the book are undefined.

Terminology: the reviewers applied the "Harmonized terms" table; the last stragglers (majorized,
structural morphism, prorepresentable, noncommutative) were fixed by hand; `tools/term_census.py`
is clean.

Not done: the reviewers' lists of misprints of the French (1397 entries, in the exposé READMEs)
are unverified; `.claude/scratch/sga4-final.js` (local, gitignored) is a ready per-chunk pass that
classifies each claim confirmed/plausible/rejected, and `tools/make_readmes.py` then lists only
the confirmed and plausible ones. Scholarly proofreading is open. Nothing committed.
