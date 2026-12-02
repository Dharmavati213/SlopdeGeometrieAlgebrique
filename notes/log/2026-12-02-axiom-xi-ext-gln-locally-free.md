---
author: axiom-xi-ext
date: 2026-12-02
area: SGA1 XI.5.3, ExposeXI
kind: experience
---

# XI.5.3: `H¹(S, GL(n)_S)` ↔ locally free Modules of rank `n`

## What is proved

Four new files in `lean/SGA/SGA1/ExposeXI/` (built; `propext`, `Classical.choice`, `Quot.sound`):

- `GeneralLinearLocallyFreeFrames.lean`: `GLnOpens S n` (`U ↦ GL_n(Γ(S, U))`), `IsFrame`,
  `IsLocallyFreeOfRank` (sectionwise: local frames of `n` sections), `frameTorsor M`, the left
  torsor `Isom(M, 𝒪ⁿ)` with `(g • s)ᵢ = ∑ⱼ (g⁻¹)ⱼᵢ sⱼ`.
- `GeneralLinearLocallyFreeAssociated.lean`: `assocModule P`, the Module whose sections over `U`
  are the equivariant maps `P|_U → 𝒪ⁿ` (no sheafification); it is locally free of rank `n` and
  `toFrameTorsor : P ⟶ frameTorsor (assocModule P)`.
- `GeneralLinearLocallyFree.lean`: `coordIso : M ≅ assocModule (frameTorsor M)`,
  `zariskiGLnIso`, `h1GLnOpensEquivLocallyFree`, `zariskiH1GLnEquivLocallyFree`,
  `h1GLnEquivLocallyFree : H1 (fpqc S) (GLn S n) ≃ LocallyFreeClasses S n`.
- `GeneralLinearLocallyFreeStacks.lean` (the only one importing Stacks):
  `isLocallyFreeOfRank_iff_isFiniteLocallyFreeOfRank` (the sectionwise notion is Stacks'
  `IsFiniteLocallyFreeOfRank`, Tag 01C6), `zariskiH1GLnEquivFiniteLocallyFreeOfRank`,
  `h1GLnEquivFiniteLocallyFreeOfRank : H1 (fpqc S) (GLn S n) ≃
  Quotient (isIsomorphicSetoid (finiteLocallyFreeOfRank S n).FullSubcategory)`.

## How

`[P] ↦ [Hom_G(P, 𝒪ⁿ)]` and `[M] ↦ [Isom(M, 𝒪ⁿ)]` are inverse to each other; both are defined on
sections, so no gluing along covers and no finiteness of the cover is needed (Stacks'
`TransitionMatrixGluing` is for finite families and was not used). Taking coframes
`Isom(M, 𝒪ⁿ)` instead of frames makes the torsor a left torsor, which is what
`CategoryTheory.Torsor` is. The bridge to Stacks is
`Stacks.SheafOfModules.combSections` / `FreeTrivialisationSections` (requested from the queue).

## What's left

- Bijection of sets only: no functoriality in `S`, no statement that the trivial class goes to
  `𝒪ⁿ`.
- `H¹(S, GL(n)_S)` is the set of classes of fpqc sheaf torsors under `T ↦ GL_n(Γ(T, 𝒪_T))`, as
  everywhere in the repo's XI §4–5, not of representable principal bundles.
- The analogous sentence of XI.5.3 for `𝔾_a` (`H¹(S, 𝔾_a)` ↔ extensions of `𝒪_S` by `𝒪_S`) is
  not formalized.
