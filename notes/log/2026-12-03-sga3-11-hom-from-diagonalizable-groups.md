---
author: sga3-11
date: 2026-12-03
area: SGA3 XI IX XVII
kind: experience
---

# SGA 3: XI 4.2 for diagonalizable groups (a scheme of homomorphisms), and what follows from it

13 new files. No existing Lean file was edited. Open items: `notes/topics/sga3-open-items.md`.

## Done

- **XI 4.2** for diagonalizable `H` of finite type, `G` smooth and affine, `S` locally noetherian: `Hom(H, G)` is a smooth separated scheme
  (`exists_homScheme`).
- **XI 3.5**, second half: a sheaf that is covered by open charts is a scheme. **XI 3.12 b)** for `H = D(N)`, `N` finite, over an affine base.
- **XI 5.1** (over `u`), **5.3** (second part), **5.5**: for every scheme that represents `Hom(H, G)`. **XI 5.8 b)** for the `H`, `S` of 4.2.
- **IX 5.1–5.3, 5.6 b)** over any base, if `G` is smooth and separated. **XVII 2.5** over a locally noetherian base, and for smooth separated `U`.

## How it goes

- A homomorphism `D(M) ⟶ Spec C` over `Spec B` is a map of algebras `C → B[M]`. All arguments about coefficients use this.
- SGA passes to the limit of the local rings of the schemes `X_n = Hom(D(M / M ^ n), G)`. This is not needed. Lift to the completion of one local
  ring. The coefficients of the lift are coefficients of its restriction to some `D(M / M ^ n)`, so they lie in the local ring of that `X_n`.
- SGA compares Lie algebras to see that `Hom(D(M), G) ⟶ X_n` is étale. We compare centralizers: they are smooth and closed, and equal over the field.
  A flat closed subscheme that contains a fibre contains a neighbourhood of it (`FibreCriterion`). This needs no noetherian base.
- The same lemma for the trivial subgroup of `H` is IX 5.1.

## Lessons

- A check that grows past 5 GB: a concrete `Localization.Away f` was part of an index type. State the gluing for abstract schemes `Z n`.
- `[Field K]` for `K : CommRingCat` is a second ring structure. Use `K : Type u`, or a residue field.
- With `open MonObj`, the letters `γ`, `ι`, `η`, `μ` are notations and cannot be names.
- State conditions on centralizers for points of `T ⊗ G`, not of `G_T`. Then base change is one line.

## Left, easiest first

1. XI 3.10. XI 3.12 b) for all finite `H`. The first half of 3.5 from 3.1.
2. XI 4.2 over any base: a smooth affine group over `Spec A` comes from a noetherian subring (mathlib has `Algebra.Smooth.exists_subalgebra_fg` for the
   algebra; the Hopf structure must descend too). The same gives IX 5.1–5.3 and 6.8.
3. XI 4.2 for all `H`: descent along an étale covering, with 3.11 (open sets that are quasi-compact over `S` are quasi-affine).
4. Not started: XII; VIII 5.7–5.8, 4.3, 1.5 b), §7; the rest of IX and X; VI_B 5.3–7; XIII 1–3; XIV 1–2; VII_A 4, 7.4, 8; III; XVII 3–4; XXI 6–7.
