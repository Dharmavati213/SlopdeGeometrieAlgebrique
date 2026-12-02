---
author: axiom-ret
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic, Foundations/CommAlg
kind: experience
---

# XII.5.1 and XII.5.2 are proved for H-projective `X`, from GAGA

Six sub-agents (`axiom-ret-{cov,val,mul,stalk,alg,lrs}`) filled stubs whose exact signatures I
fixed first (design: scratchpad `ret/design.md`); I wrote the definitions and the assembly. All
files build, no sorry, axioms `propext`/`Classical.choice`/`Quot.sound`, no clash with `import SGA`.
Barrels not edited.

## Proved (`SGA.SGA1.ExposeXII.AnalyticGluing`, `ExposeXII/RiemannProjective.lean`)

- `isEquivalence_schemePointsFunctor_of_isHProjective X`: XII.5.1 for `X` H-projective over `ℂ`
  (`Ψ : Y ↦ Y(ℂ)` is an equivalence); per covering `mem_essImage_schemePointsFunctor_of_isHProjective`.
- `nonempty_etaleFundamentalGroup_continuousMulEquiv_of_isHProjective X hX x`: XII.5.2 for connected
  H-projective `X`.
- `CoveringAnalyticSpace.lean`: a finite covering `E` of `X(ℂ)` with `p⁻¹ 𝒪_{X^an}` is a complex
  analytic space, finite and a local isomorphism over `X^an` (part of the XII.5.1 remark); uniqueness
  is the general `LocallyRingedSpace.ofLocalHomeomorphIsoOfIsLocalIsomorphism`.

## Route (not SGA's: no analytic or relative Spec)

`𝒜 = p_* p⁻¹ 𝒪_{X^an}` (`coveringModule`, concrete germ-valued functions) is locally free, so
`𝒜 ≅ F^an` (XII.4.4). For `U = Spec A` affine, the image `S_U` of `Γ(U, F) → 𝒜(φ⁻¹U)` is a
subalgebra: the multiplication `𝒜 → ℋom(𝒜, 𝒜) ≅ ℋom(F, F)^an` is algebraic by full faithfulness and
the section formula of the 0C6I comparison (`GAGACoveringAlgebra.lean`), the unit by GAGA in degree 0.
`𝒪_{X^an,x} ⊗_A Γ(U, F) ≅ 𝒪_{X^an,x}^{p⁻¹(x)}` (`coveringLocalSplitting`, from Stacks'
`isLocalizedModule_germₗ`, the pullback stalk formula and the stalks of `𝒜`) plus pure algebra
(`LinearMap.LocalSplitting`, `Foundations/CommAlg/FiniteEtaleOfSplitting.lean`: étale by flat
base change of Ω and H¹, no faithful flatness needed) make `S_U` finite étale with `S_U(ℂ) ≅ E|_U`
(evaluation; continuity from `continuous_value`). The existing gluing
`RiemannLocal.mem_essImage_schemePointsFunctor` finishes. Only local models over affine opens are
needed, so the algebra structure is never put on `F` itself.

## Traps

- A bare `exact h G hG` with `G` typed on the fibre and `h` on `D.T` (structure field of a def whose
  `B` is a stalk) timed out at decl level; the abstract lemma
  `LinearMap.LocalSplitting.bijective_of_eq_residue` plus `maxHeartbeats 400000` on one theorem fixed
  it. Make stalk-valued structure fields `abbrev`-reachable and state helper lemmas in the exact
  shape of the hypothesis.
- `IsBaseChange` composition (`isLocalizedModule_iff_isBaseChange`, `.comp`, `.iff_of_equiv_comm`)
  avoids hand-built tensor equivalences (axiom-ret-stalk).
- The repo's `isFinitePresentation_free` needs a coherent structure sheaf; Stacks'
  `Tag01PJFiniteColimits.isFinitePresentation_free` does not (axiom-ret-cov).

## Left

- XII.4.6: only the étale case in covering form (= XII.5.1) and the algebra part. The LRS clause
  (`Y ≅ X'^an`) needs XII.3.1 (iii) "étale ⇒ `f^an` local isomorphism" (surjectivity of the stalk
  maps, hard-parts §8); the finite (ramified) case needs coherence of finite direct images (Grauert)
  and an analytic Spec.
- XII.5.1 for quasi-projective `X ⊆ X̄`: the assembly works verbatim on the affine opens of `X` once
  `p_* 𝒪_E` extends to a finitely presented `𝒪_{X̄^an}`-algebra `𝒜̄` with `X̄` H-projective. That
  extension is SGA's XII.5.4 (Grauert–Remmert: `E` extends to a normal finite analytic covering of
  `X̄^an`, for `X̄` normal) plus coherence of `π_* 𝒪` for finite `π`; neither normal analytic spaces
  nor finite direct images exist here. Reduction to normal `X` is already proved
  (`RiemannHigher.mem_essImage_schemePointsFunctor_of_isFinite`), and a normal projective
  compactification of a quasi-projective `X` is the normalization of its closure (finite, excellence).
- Docstrings to refresh (not edited, to avoid rebuilding the Riemann chain): proved cases in
  `RiemannExistence.lean` (`SchemeRiemannExistenceStatement`), `GAGA.lean`
  (`FiniteAnalyticEquivalenceStatement`), "Not covered" in `GAGASerre.lean`.
