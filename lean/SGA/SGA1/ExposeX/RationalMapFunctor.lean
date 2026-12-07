/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.PurityFundamentalGroup

/-!
# SGA 1, Exposé X, text after X.3.3: rational maps act on fundamental groups

Let `X` be a regular locally noetherian scheme, and `f : X ⇢ Y` a rational map which is defined on an
open subset `U`, whose complement has codimension `≥ 2`. We write it as a morphism `f : U ⟶ Y`.

* `rationalPullback`: the functor from the étale coverings of `Y` to those of `X`. It is defined up to
  isomorphism by: its composition with the restriction to `U` is the inverse image along `f`
  (`rationalPullbackIso`);
* `rationalMapHom`: the homomorphism `π₁(X, a) → π₁(Y, b)`, for a geometric point `a` of `U` with
  image `b`. It is continuous;
* `rationalPullbackRestrictIso`: a smaller `U` gives the same functor;
* `rationalPullbackCompIso`: composition of rational maps gives composition of functors.

SGA says that the regular schemes, with the dominant rational maps which are defined outside a closed
subset of codimension `≥ 2`, form a category. But these maps are not stable under composition.
Example: `(x, y) ↦ (x, xy)` is a dominant morphism `𝔸² ⟶ 𝔸²`, and the identity is a rational map
`𝔸² ⇢ 𝔸² ∖ {0}` which is defined outside a point. The composed rational map `𝔸² ⇢ 𝔸² ∖ {0}` is not defined
on the line `x = 0`, because this line is mapped to `0`. So `rationalPullbackCompIso` asks that the
composed map is defined outside a closed subset of codimension `≥ 2`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open ExposeV

variable {X Y Z : Scheme.{u}} [IsLocallyNoetherian X] (hX : IsRegularScheme X) (U : X.Opens)
  (hU : ∀ x : X, x ∉ U → 2 ≤ ringKrullDim (X.presheaf.stalk x)) (f : U.toScheme ⟶ Y)

/-- X.3.3 (text): the functor from the étale coverings of `Y` to the étale coverings of `X`, given by a
rational map `f : X ⇢ Y` which is defined on `U`: take the inverse image on `U`, and extend it to
`X`. -/
noncomputable def rationalPullback : FEt Y ⥤ FEt X :=
  have := isEquivalence_pullback_of_isRegularScheme hX U hU
  FEt.pullback f ⋙ (FEt.pullback U.ι).inv

/-- X.3.3 (text): the restriction of `rationalPullback` to `U` is the inverse image along `f`. -/
noncomputable def rationalPullbackIso :
    rationalPullback hX U hU f ⋙ FEt.pullback U.ι ≅ FEt.pullback f :=
  have := isEquivalence_pullback_of_isRegularScheme hX U hU
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (FEt.pullback f) (FEt.pullback U.ι).asEquivalence.counitIso ≪≫
      Functor.rightUnitor _

/-- X.3.3 (text): a functor whose restriction to `U` is the inverse image along `f` is isomorphic to
`rationalPullback`. -/
noncomputable def isoRationalPullback {H : FEt Y ⥤ FEt X}
    (e : H ⋙ FEt.pullback U.ι ≅ FEt.pullback f) : H ≅ rationalPullback hX U hU f :=
  have := isEquivalence_pullback_of_isRegularScheme hX U hU
  Functor.fullyFaithfulCancelRight (FEt.pullback U.ι) (e ≪≫ (rationalPullbackIso hX U hU f).symm)

/-- X.3.3 (text): if `V ⊆ U` is open, and its complement in `X` has codimension `≥ 2`, then `f` and its
restriction to `V` give the same functor. -/
noncomputable def rationalPullbackRestrictIso (V : X.Opens) (hVU : V ≤ U)
    (hV : ∀ x : X, x ∉ V → 2 ≤ ringKrullDim (X.presheaf.stalk x)) :
    rationalPullback hX U hU f ≅ rationalPullback hX V hV (X.homOfLE hVU ≫ f) :=
  isoRationalPullback hX V hV (X.homOfLE hVU ≫ f)
    (Functor.isoWhiskerLeft _ (MorphismProperty.Over.pullbackCongr (P := finiteEtaleHom.{u})
        (Q := ⊤) (X.homOfLE_ι hVU).symm ≪≫
      MorphismProperty.Over.pullbackComp (P := finiteEtaleHom.{u}) (Q := ⊤) (X.homOfLE hVU) U.ι) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rationalPullbackIso hX U hU f) (FEt.pullback (X.homOfLE hVU)) ≪≫
    (MorphismProperty.Over.pullbackComp (P := finiteEtaleHom.{u}) (Q := ⊤) (X.homOfLE hVU) f).symm)

/-- X.3.3 (text): composition. Let `Y` be regular too, and let `g : Y ⇢ Z` be a rational map which is
defined on `W`, where the complement of `W` has codimension `≥ 2`. Let `f : X ⇢ Y` be defined on `U`,
and suppose that `f` maps `U` into `W`. Then the functor of the composed rational map is the
composition of the functors. -/
noncomputable def rationalPullbackCompIso [IsLocallyNoetherian Y] (hY : IsRegularScheme Y)
    (W : Y.Opens) (hW : ∀ y : Y, y ∉ W → 2 ≤ ringKrullDim (Y.presheaf.stalk y))
    (g : W.toScheme ⟶ Z) (f' : U.toScheme ⟶ W.toScheme) :
    rationalPullback hY W hW g ⋙ rationalPullback hX U hU (f' ≫ W.ι) ≅
      rationalPullback hX U hU (f' ≫ g) :=
  isoRationalPullback hX U hU (f' ≫ g)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (rationalPullback hY W hW g)
        (rationalPullbackIso hX U hU (f' ≫ W.ι) ≪≫
          MorphismProperty.Over.pullbackComp (P := finiteEtaleHom.{u}) (Q := ⊤) f' W.ι) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (rationalPullbackIso hY W hW g) (FEt.pullback f') ≪≫
      (MorphismProperty.Over.pullbackComp (P := finiteEtaleHom.{u}) (Q := ⊤) f' g).symm)

section FundamentalGroup

variable (Ω : Type u) [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ U.toScheme)

/-- X.3.3: the isomorphism `π₁(U, a) ≅ π₁(X, a)`. -/
noncomputable def restrictionMulEquiv :
    etaleFundamentalGroup Ω t ≃* etaleFundamentalGroup Ω (t ≫ U.ι) :=
  MulEquiv.ofBijective _ (bijective_map_of_isRegularScheme Ω hX U hU t)

/-- X.3.3 (text): the homomorphism `π₁(X, a) → π₁(Y, b)` given by a rational map `f : X ⇢ Y` which is
defined on `U`, for a geometric point `a` of `U` with image `b` in `Y`. -/
noncomputable def rationalMapHom :
    etaleFundamentalGroup Ω (t ≫ U.ι) →* etaleFundamentalGroup Ω (t ≫ f) :=
  (etaleFundamentalGroup.map Ω f t).comp (restrictionMulEquiv hX U hU Ω t).symm.toMonoidHom

/-- X.3.3 (text): `rationalMapHom` is the only homomorphism whose composition with
`π₁(U, a) → π₁(X, a)` is `π₁(U, a) → π₁(Y, b)`. -/
theorem rationalMapHom_comp_iff
    (φ : etaleFundamentalGroup Ω (t ≫ U.ι) →* etaleFundamentalGroup Ω (t ≫ f)) :
    φ = rationalMapHom hX U hU f Ω t ↔
      φ.comp (etaleFundamentalGroup.map Ω U.ι t) = etaleFundamentalGroup.map Ω f t := by
  have key (σ : etaleFundamentalGroup Ω t) : (restrictionMulEquiv hX U hU Ω t).symm
      (etaleFundamentalGroup.map Ω U.ι t σ) = σ :=
    (restrictionMulEquiv hX U hU Ω t).symm_apply_apply σ
  constructor
  · rintro rfl
    refine MonoidHom.ext fun σ ↦ ?_
    exact congrArg (etaleFundamentalGroup.map Ω f t) (key σ)
  · intro h
    refine MonoidHom.ext fun τ ↦ ?_
    obtain ⟨σ, rfl⟩ := (restrictionMulEquiv hX U hU Ω t).surjective τ
    have h1 : φ (etaleFundamentalGroup.map Ω U.ι t σ) = etaleFundamentalGroup.map Ω f t σ :=
      DFunLike.congr_fun h σ
    exact h1.trans (congrArg (etaleFundamentalGroup.map Ω f t) (key σ)).symm

/-- X.3.3 (text): `rationalMapHom` is continuous. -/
theorem continuous_rationalMapHom : Continuous (rationalMapHom hX U hU f Ω t) := by
  have hc : Continuous (restrictionMulEquiv hX U hU Ω t).symm :=
    (etaleFundamentalGroup.continuous_map Ω U.ι t).continuous_symm_of_equiv_compact_to_t2
      (f := (restrictionMulEquiv hX U hU Ω t).toEquiv)
  exact (etaleFundamentalGroup.continuous_map Ω f t).comp hc

end FundamentalGroup

end SGA.SGA1.ExposeX
