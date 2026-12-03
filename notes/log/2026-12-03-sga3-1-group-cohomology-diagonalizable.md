---
author: sga3-1
date: 2026-12-03
area: SGA3 I IV VI_A VIII, Foundations/GroupScheme, Foundations/CommAlg
kind: experience
---

# SGA 3 phase 2 (a)–(c): group cohomology, comodules, diagonalizable groups

29 new files. No existing file was edited.

## Done

- **I §3.** `GModule O G` is the category of G-O-modules. It is equivalent to modules over the group
  rings `O[G]` (3.2.1) and abelian. For a small category there are enough injectives.
- **I 5.1–5.2.** The standard complex, `H̲ⁿ`, `Hⁿ`, the coinduced module with its adjunction, and the
  vanishing 5.2.2. `Hⁿ` and `H̲ⁿ` are derived functors (5.2.1). They form universal δ-functors
  without any injectives (5.2.3).
- **I 4.6–4.7, 5.3, base `Spec R`.** Comodules are the same as actions of the group on `W(M)` (4.7.2).
  They form an abelian category when `A` is flat (4.7.2.1). Over a group algebra they are gradings
  (4.7.3), and 4.7.4 holds. 5.3.1, 5.3.1.1, 5.3.1.2, 5.3.2 and 5.3.3 are proved.
- **VIII §1, any base `S`.** `M_S` and `D_S(M)` are reflexive (1.2). Characters of `D_S(M)` are locally
  constant maps `S → M` (1.3). Homomorphisms: 1.4, and 1.6 without "finite type". 1.7.1 and the affine
  case of 1.7.2 (ii) come from earlier work.
- **VIII 2.1 a), 3.1 (i), 3.2** except the converse of 3.2 a).
- **VIII 4.1, 4.2, 4.6** for a graded algebra over `R`. 4.4 and 4.5 come from SGA 1 XI.
- **Transfers.** I 4.5 (GL_n), VI_A 6.1 and 6.9, one half of IV 6.4.1.

## How the statements differ from SGA

- I 4.6–4.7 and 5.3 use only affine schemes over `Spec R` as test objects. SGA uses all S-schemes.
- `Hⁿ(G, F)` is an abelian group. SGA makes it a module over `Γ(O)`.
- VIII §4 is about graded algebras over a ring, and "torsor" means "faithfully flat and
  `A ⊗ A → A ⊗ R[ι]` bijective", as in SGA's proof.
- IV 6.4.1 covers the effectivity half, and not open immersions that are not quasi-compact.

## Lessons

- A presheaf of modules over `O[G]` is painful as the main definition: Lean does not see through the
  change of rings. Use an own structure (`GModule`) and prove the equivalence once.
- `d ∘ d = 0` needs no bar resolution. Embed in a coinduced module and use the homotopy, by induction
  on the degree (`GroupCochain.d_d`).
- For large categories the coinduced module is in a bigger universe. `GModule.IsCoind` works around
  this: it asks only for the sections to be maps from `G`.
- mathlib's group structure on `A →ₐ B` wrongly needs a bialgebra `B`. `AffOver.pointsGroup` does not.
- For 1.3 over any base: work on `Spec R` inside `S`. A character gives `g ∈ R[M]`, its coefficients
  are orthogonal idempotents with sum 1, and near each point one of them is invertible.
- To check files while the build slot is busy, paste the unbuilt files into one scratch file.

## Left

- The equivalence of comodules with Stacks' `EquivariantModule` (task (b)): not started. It needs the
  action isomorphism on pulled-back sheaves as a map of `A ⊗ M`.
- Comparison with all S-schemes for I 4.7 and 5.3. Stacks' `sitePullbackSectionsPresheafOfModules` is
  W(F) on all S-schemes; `Descent.SitePullbackSectionsModule` is requested but not built yet.
- I 3.1.4, 4.7.3.1, the non-affine base, symplectic and orthogonal groups.
- VIII 1.0.1 as an equivalence, 1.5, 1.7.3; 2.1 b)–e); 3.1 (ii), 3.3–3.5; 4.3; 4.6 for generators; 4.7.
- IV, V, VI_A beyond the transfers above: not started.
