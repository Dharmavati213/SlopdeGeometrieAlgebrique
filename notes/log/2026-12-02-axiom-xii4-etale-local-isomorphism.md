---
author: axiom-xii4
date: 2026-12-02
area: SGA1 XII, Foundations/Analytic
kind: experience
---

# XII.3.1 (iii) in SGA's form, XII.4.6 étale case (H-projective `X`), faithfulness of `X ↦ X^an`

All files build, no sorry, axioms `propext`/`Classical.choice`/`Quot.sound`. Barrels and `docs/`
not edited.

## Proved

- `AnalyticGluing.etale_iff_isLocalIsomorphism_analyticMap` (`ExposeXII/EtaleLocalIsomorphism.lean`):
  for separated `ℂ`-schemes locally of finite type, `f` étale ⇔ `f^an` local isomorphism
  (XII.3.1 (iii) in SGA's sense). Pieces: `isIso_stalkMap_affineAnalytificationMap_of_etale`
  (affine), `isIso_stalkMap_analyticMap_of_etale`, `isLocalHomeomorph_analyticMap_base`
  (XII.3.3 a) transported), `exists_section_of_etale` (local sections of `e^an`).
- `finiteAnalyticEquivalenceAt_true_of_isHProjective` (`ExposeXII/GAGAFiniteEtale.lean`): XII.4.6,
  finite étale case, for `X` H-projective; generally `finiteAnalyticEquivalenceAt_true_of_essSurj`
  (any proper `X` with XII.5.1) and `..._of_schemeRiemannExistence`. Clauses 1–2 hold for every
  separated `X` (`bijective_analyticMapOver_of_etale` only needs `X'' → X` finite étale); clause 3
  uses XII.5.1. `finiteAnalyticEquivalenceAt_false_iff` reduces the finite case to its two open
  parts. `FiniteAnalyticEquivalenceAt X etale` is the statement for one `X`
  (`finiteAnalyticEquivalenceStatement_iff`, `Iff.rfl`).
- `AnalyticGluing.eq_of_analyticMap_eq`, `injective_analyticMapCLinear`, `injective_analyticMapOver`
  (`ExposeXII/AnalyticFaithful.lean`): `f^an = g^an ⇒ f = g` (XII.4.5 injectivity; XII.4.6
  injectivity for all `X`-schemes).
- Foundations: `StandardEtalePresentation.exists_root` (Hensel), `.ringHom_ext`
  (`Foundations/CommAlg/StandardEtaleHensel.lean`);
  `RingHom.bijective_of_bijective_comp_of_map_maximalIdeal` (Nakayama),
  `isLocalIsomorphism_of_isLocalHomeomorph`/`_iff`, `IsLocalIsomorphism.comp`,
  `hom_ext_of_isIso_stalkMap`, `exists_iso_of_homeomorph` (`Foundations/Analytic/LocalIsomorphism.lean`);
  `LocalModelData.sectionFiber`, `isUnit_Γgerm_iff`, spreading lemmas, `isKLinear_comp`
  (`Foundations/Analytic/LocalModelSections.lean`).

## The statement of XII.4.6 was false; fixed

`FiniteAnalyticEquivalenceStatement` let `Y` be any `IsAnalyticSpaceOver` space. That predicate
does not ask for Hausdorff, and `ℙ¹(ℂ)` with a doubled point (with `p⁻¹𝒪`) is proper (closed with
finite fibres), étale and locally a local model over `(ℙ¹)^an`, but not `X'^an`. Added
`T2Space Y →` to clause 3 in `GAGA.lean` (SGA's analytic spaces are Hausdorff); 34 dependent modules
rebuilt.

## How XII.3.1 (iii) went (cheaper than hard-parts §8 expected)

No Weierstrass finiteness. For `e : A → B` étale and `x ↦ y`: `B_h` standard étale
(`Algebra.IsEtaleAt.exists_isStandardEtale`); Hensel in the fibre `𝒪_{ℂⁿ,y}/(g)` gives a root
`τ = [G]`; on `D₁ = Z ∩ {G analytic}` the sections `p(G)`, `g(G)` vanish / are invertible at `y`,
hence near `y` (germs + continuity of values), so on a smaller `D' = D₁|_{U₂}` (two nested
`restrictU`, avoids identifying an open of `Z` with a local model) `P.lift` gives `B → Γ(D')`; the
existing universal property `existsUnique_comp_affineToSpec` gives `σ`, its uniqueness for `A`
gives `σ ≫ e^an = ι`, the point `σ(w) = x` from `injective_affineToSpec_base` and
`StandardEtalePresentation.ringHom_ext`. Then `σ^♯ (e^an)^♯ = ι^♯` iso + unramified (affine
`etale_iff_forall`) + Nakayama.

Traps: `rw` fails on goals mixing `Γ.obj (op X)` and `X.presheaf.obj (op ⊤)` ("not type-correct
under implicit transparency"): use `exact`/`.trans` with the lemma, or state helper lemmas in the
exact form (`isUnit_Γgerm_iff`). Fibres of `D`, `D.restrictU U` are defeq; cross-model `evalFiber`
equalities go through `congrArg (D.evalFiber _) h` then `.trans`. A `let φB` used inside a later
`rw` caused a 200000-heartbeat timeout; generic lemmas fixed it.

## Left

- XII.4.6 finite (ramified) case: clause 1 holds (`isFiniteMap_analyticMap`), clause 2 injectivity
  holds; missing are surjectivity of `g ↦ g^an` for finite (non-étale) `X''` and essential
  surjectivity. Both need Grauert's finite direct image theorem (`p_* 𝒪_Y` coherent for `p` finite,
  via Weierstrass for quasi-finite analytic algebras; `WeierstrassDivision.lean` is the start) and
  the analytic spectrum of a finite coherent algebra (or a comparison `𝒪_{X^an,x} ⊗_A B ≅
  ∏ 𝒪_{X'^an,x'}` by Weierstrass division plus a gluing as in `RiemannProjective`).
- XII.4.5 surjectivity: graphs as closed analytic subspaces, products `X^an × Y^an ≅ (X × Y)^an`.
- XII.3.1 (iv) in SGA's form ("locally a projection `Y^an × ℂʳ → Y^an`"): needs products with
  `ℂʳ`; with (iii) it reduces to `(𝔸ʳ_Y)^an ≅ Y^an × ℂʳ`.
