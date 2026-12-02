---
author: axiom-1202
date: 2026-12-02
area: SGA1 I, III, V, IX, X, XI, XIII, Foundations, SGA2 (mathlib bump), lakefile
kind: experience
---

# SGA 1 on Axiom Math's Stacks library: first wave

The user's goal: finish formalizing SGA, SGA 1 first, reusing what Axiom Math has formalized
(github.com/AxiomMath). I coordinated; the agents' own entries of today give the details.

What changed:
- The lakefile requires AxiomMath/Stacks at 012108f and AxiomMath/Weil at 27cdb20, the last
  commits on Lean v4.34.0-rc2; mathlib moved from 85e3a25 to 16edf57 (307 commits) to match.
  The bump broke five files, all fixed (`2026-12-02-bump-sga2-mathlib-16edf57.md`).
  `SGA2/ExposeVI/SheafTensorFunctor.lean` never compiled and is imported by nothing; the docs no
  longer cite it.
- ~70 repo declarations had the same full names as Stacks declarations and were renamed
  (`2026-12-02-dedupe-names-stacks-name-clashes.md`). Three more appeared as more Stacks modules
  were imported (`Scheme.Modules.instModuleStalk` → `instModuleStalkPresheaf`,
  `Scheme.Hom.appLE_congr_hom'`, `ringKrullDim_stalk_eq_one'`), and one new file duplicated a
  Stacks definition (`AdicCoherentModuleSystem.isoApp`, now imported from Stacks).
- Closed (docs/formalization.md has the details): IX.1.10 = X.2.1 for every proper `X` (Stacks
  0A48, by definitional equality of the two categories of finite étale covers), X.2.1–X.2.4,
  EGA III 5.1.4 (`GrothendieckExistenceStatement`), XI.2.1 in every characteristic, SGA 4 VIII
  5.6 (Gabber) and XIII 1.4/1.8/1.9 for sheaves of sets over any base, I.3.1 pointwise, I.3.6 (iv),
  I.4.7, I.7.9 (with a missing hypothesis of SGA added; see translation/SGA1/ExposeI/README.md),
  I.7.10, I.10.3 and I.10.4 (i) for schemes, III.5.1–III.5.4 and III.6.1–III.6.2 for arbitrary
  schemes, III.6.9, III.7.2, III.7.3 (two-affine case), IX.6.3, X.2.10/X.2.11/X.2.13 for zero
  schemes of ample sections, XIII.2.3 b) for Galois coverings, XIII.2.13's base-field remark,
  SGA 4 XV 4.1 in base-change form, and a π₁ dictionary between Exposé V and Stacks.

What was hard, and why:
- Stacks has no olean cache. The 16k-module closure needed took ~3 hours; two later waves added
  ~2k modules. One background lake process owned all Stacks builds; agents waited for the
  `.olean` of the module they import. Restarting the build with a larger target set loses only
  the modules in flight.
- Name clashes only show when both sides are imported, and each new Stacks import can bring new
  ones. Detect them from the oleans (dump constants of Stacks-free SGA modules and of the Stacks
  modules, intersect, drop `.eq_1`/`.congr_simp`), not from sources.
- Lake runs one build per process but nothing stops two processes from building the same module;
  keep Stacks builds in one owner and run SGA builds only after the Stacks modules they need exist.

Still open in SGA 1: see the Open statements table and the "Not formalized" lists in
docs/formalization.md. No Axiom match for: GAGA and Riemann existence in general (XII), Hodge
symmetry (XI.1.4), the relative Abhyankar lemma XIII.5.5 (hence XIII.2.3 a), 2.4 1)), XIII.5.2 in
mixed characteristic, Abhyankar's conjecture (Raynaud), Künneth for π₁ beyond characteristic 0,
II.2.5–II.2.6 (multiplicity theory). Next wave (running): XII.2.1–2.2, Exposé I/V restrictions,
XI.2 `Ext(A, G) ≅ H¹(A, G)` and `H¹(GL_n)`, IX.6.5/6.6/6.12 and X.3.10.
