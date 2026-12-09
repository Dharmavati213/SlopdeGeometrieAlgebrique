# Copyright and sources

Everything in this repository that is original to the project (the Lean 4
formalization, the English translation, the documentation and the repository
tooling) is licensed under either the MIT License or the Apache License,
Version 2.0, at your option. See `LICENSE`, `LICENSES/MIT.txt` and
`LICENSES/Apache-2.0.txt`.

Three parts keep the license under which they were contributed or from which
they were adapted:

1. `translation/SGA1/ExposeIII/` — the English translation of SGA 1,
   Exposé III, contributed by [niclasrst](https://github.com/niclasrst)
   under CC BY-SA 4.0 and later revised in this repository. Its ShareAlike
   condition also covers the revisions. See
   `translation/SGA1/ExposeIII/LICENSE`.
2. `lean/SGA/SGA2/ExposeII/ProjectiveComplexLift.lean` — adapted from
   mathlib's projective-resolution comparison (Apache-2.0, with the mathlib
   authors named in its header). See `LICENSES/Apache-2.0.txt`.
3. The Lean files below, which contain code adapted from Axiom Math's
   [Stacks Project in Lean](https://github.com/AxiomMath/Stacks) (commit
   `012108f`) or [Weil conjectures in Lean](https://github.com/AxiomMath/Weil)
   (commit `27cdb20`), both Apache-2.0. They are under Apache-2.0 only.
   Each names Axiom Math among its authors and links, after its header, the
   upstream files it adapts. Paths are relative to `lean/SGA/`.
   - From Stacks:
     `Foundations/Cohomology/TruncatedLeray.lean`,
     `Foundations/Etale/ConstructibleSeparablyClosed.lean`,
     `Foundations/Etale/ConstructibleSets.lean`,
     `Foundations/Etale/EtaleLimitBaseChange.lean`,
     `Foundations/Etale/KummerSpecAway.lean`,
     `Foundations/Etale/KummerUniformizerGenerator.lean`,
     `Foundations/Etale/LowerShriekEtaleBaseChange.lean`,
     `Foundations/FiberStalk.lean`,
     `Foundations/Projective/VeryAmpleRatios.lean`,
     `Foundations/QuasiCoherent/IdealSheafFreeTrivialization.lean`,
     `Foundations/Topos/Subtopos.lean`,
     `SGA1/ExposeVIII/HironakaConjugatePoints.lean`,
     `SGA1/ExposeIX/LocalProperDescentModel.lean`,
     `SGA1/ExposeXII/MorphismComparisonNormal.lean`,
     `SGA1/ExposeXIII/ConstructibleUniverseBridge.lean`,
     `SGA2/ExposeX/ProjectiveLefschetz.lean`,
     `SGA2/ExposeXII/DepthVanishingIff.lean`,
     `SGA3/ExposeVIB/LocallyProjectiveModules.lean`,
     `SGA4/ExposeVIII/FiniteDescent.lean`,
     `SGA4/ExposeX/HenselianResidueLift.lean`,
     `SGA4/ExposeXII/HenselianTorsion.lean`,
     `SGA4/ExposeXVII/CanonicalWeight.lean`,
     `SGA4/ExposeXVII/CompactSupport.lean`,
     `SGA4/ExposeXVII/CompactSupportComplexes.lean`,
     `SGA4/ExposeXVII/TraceUniqueness.lean`,
     `SGA4/ExposeXVIII/ConstructibleDuality.lean`.
   - From Weil: `Foundations/Topology/SheafCohomologyHomotopy.lean`.

The Lean library depends on
[mathlib4](https://github.com/leanprover-community/mathlib4) (Apache-2.0),
and on Axiom Math's [Stacks Project in Lean](https://github.com/AxiomMath/Stacks)
and [Weil conjectures in Lean](https://github.com/AxiomMath/Weil) (both
Apache-2.0). None of them is redistributed here, apart from the adapted code
listed above.

## Original SGA

The *Séminaire de Géométrie Algébrique du Bois Marie* (SGA) was written
by Alexander Grothendieck and collaborators. The texts used for the
English translations are the slightly corrected SMF recompositions:

- A. Grothendieck, M. Raynaud, *Revêtements étales et groupe fondamental*
  (SGA 1), Séminaire de géométrie algébrique du Bois Marie 1960–61,
  recomposed edition, [arXiv:math/0206203](https://arxiv.org/abs/math/0206203).
- A. Grothendieck (notes by a group of auditors), with an exposé by
  M. Raynaud, *Cohomologie locale des faisceaux cohérents et théorèmes
  de Lefschetz locaux et globaux* (SGA 2), Séminaire de géométrie
  algébrique du Bois Marie 1962, recomposed edition,
  [arXiv:math/0511279](https://arxiv.org/abs/math/0511279).
- M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3),
  Séminaire de géométrie algébrique du Bois Marie 1962–64.
  The English follows the recomposition edited by P. Gille and P. Polo
  (Société Mathématique de France, Documents Mathématiques;
  corrected PDFs of 2008–2024). The French PDFs are not in this
  repository.
- M. Artin, A. Grothendieck, J.-L. Verdier, with N. Bourbaki,
  P. Deligne and B. Saint-Donat, *Théorie des topos et cohomologie étale
  des schémas* (SGA 4), Séminaire de géométrie algébrique du Bois Marie
  1963–64 (Lecture Notes in Mathematics 269, 270, 305).
  The English follows the TeX recomposition coordinated by F. Orgogozo
  (<http://www.normalesup.org/~forgogozo/SGA4/>, git commit `71766d9`
  of 2024-07-30). The French TeX is not in this repository.

The French texts are not redistributed in this repository. They remain the
copyright of their authors and publishers (IHÉS, Springer, Société
Mathématique de France, as applicable).

This project is an unofficial scholarly companion. It does not claim
endorsement by the original authors or publishers.

## English translation

The English translation in `translation/` is a derivative work of the
recompositions listed above, prepared for this project. Statement numbering
follows the French. The translators' contribution is offered under the MIT
License or the Apache License 2.0, at your option, except SGA 1, Exposé III
(CC BY-SA 4.0, see above). See `translation/LICENSE`.

No license in this repository grants any rights in the French original.
If you are a rights holder and believe this use is not appropriate,
open a GitHub issue or contact the repository owner.

## Lean formalization

The Lean source in `lean/SGA/` is this project's own work, apart from the
Apache-2.0 files listed above, and builds on
[mathlib4](https://github.com/leanprover-community/mathlib4) and on Axiom
Math's Stacks and Weil libraries. It covers
SGA 1 (every exposé, with the open items listed in `docs/formalization.md`)
and parts of SGA 2, Exposés I–VII. Prerequisites that mathlib lacks are in
`lean/SGA/Foundations/`, written in mathlib's style.
