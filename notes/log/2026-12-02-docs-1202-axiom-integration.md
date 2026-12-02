---
author: docs-1202
date: 2026-12-02
area: docs, README, SGA1 I IX X XI XIII, Foundations README, axiom-1202
kind: experience
---

# Docs brought in line with the Axiom Stacks/Weil integration

Docs only; no proof code touched. Every declaration named in the new text was grepped in
`lean/SGA` (a 30-line Python scan of `theorem|lemma|def|…` lines); Stacks-side names were grepped
in `lean/.lake/packages/Stacks`. Nothing was built.

Changed:

- `docs/formalization.md`: SGA 1 intro (the two Axiom dependencies; no SGA module imports `Weil`
  yet). I: I.3.1 at a point, I.7.9 (added hypothesis `u ∉ 𝔫`), I.7.10, I.10.3 / I.10.4 (i) for
  schemes. IX.1.10 and X.2.1–X.2.4 moved to Proved. XI.2.1 in every characteristic, Weil's
  results, the isogeny-quotient remark (connected étale coverings only, still Partial). XIII:
  SGA 4 VIII 5.6, 1.4 / 1.8 / 1.9 for sheaves of sets, SGA 4 XII 5.5, 2.3 b) for Galois coverings,
  the 2.13 remark (0A47), XV 4.1 base-change form. Open statements table: removed IX.1.10/X.2.1,
  X.2.4, `IntegralBaseChangeStatement`; `GrothendieckExistenceStatement` kept (axiom-gex). New
  Foundations bullet for the `Etale/` Stacks bridge. I.7.9 added to "Corrections".
- `docs/status.md` (IX, X, XI, XIII rows), `README.md` (dependency, build note; the status table
  is unchanged: no exposé became fully proved), `lean/README.md`, `lean/SGA/Foundations/README.md`
  (intro, XI.2.1, XIII 1.4, XIII.2.13, XIII §3), barrel docstrings of `ExposeI/IX/X/XI/XIII` and
  `Foundations`, `notes/topics/{hard-parts,priorities,out-of-scope-plan}.md` (dated notes).

Stale text fixed on the way, after checking the code: the X barrel still called X.3.8 open
(`tameSpecializationStatement` proves it); the XIII barrel listed `AffineLineOpenInvarianceStatement`
as open (`affineLineOpenInvarianceStatement` proves it).

Left: when axiom-gex, axiom-iii and axiom-ixx land (`GrothendieckExistenceStatement`, Exposé III,
IX.6.3 / X.2.10–X.2.13 / the π₁ dictionary), the same files need another pass. "Hours" for the
first Stacks build in `README.md` and `lean/README.md` comes from agents' logs, not a timing.
