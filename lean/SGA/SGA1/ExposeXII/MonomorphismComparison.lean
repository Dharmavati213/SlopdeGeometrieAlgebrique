/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Unramified.LocalStructure
import SGA.SGA1.ExposeXII.AnalyticFaithful
import SGA.SGA1.ExposeXII.EtaleLocalIsomorphism
import SGA.SGA1.ExposeXII.FiniteConverse
import SGA.SGA1.ExposeXII.InjectiveConverse
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion

/-!
# SGA 1, Exposé XII, 3.1 (x) and 3.2 (iv): monomorphisms and immersions

Let `f : X → Y` be a morphism of separated schemes locally of finite type over `ℂ`.

* `surjective_stalkMap_analyticMap_of_formallyUnramified`: if `f` is unramified, the maps of `f^an` on
  local rings are surjective. (Locally `f` is a closed immersion followed by an étale morphism.)
* `mono_tfae`, `mono_iff_mono_analyticMap`: XII.3.1 (x), `f` is a monomorphism if and only if `f^an` is.
* `isImmersion_iff_analyticMap`: XII.3.2 (iv), a morphism of finite type `f` is an immersion if and only
  if `f^an` is one, that is, an embedding with locally closed image which is surjective on local rings.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology Set

namespace SGA.SGA1.ExposeXII

/-- An unramified morphism is locally a closed immersion followed by an étale morphism (EGA IV 18.4.7).
All the schemes may be taken affine. -/
theorem exists_closedImmersion_etale_factorization {X Y : Scheme.{0}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] (x : X) :
    ∃ (U W : CommRingCat.{0}) (j : Spec U ⟶ X) (i : Spec U ⟶ Spec W) (e : Spec W ⟶ Y),
      IsOpenImmersion j ∧ IsClosedImmersion i ∧ Etale e ∧ x ∈ range j ∧ j ≫ f = i ≫ e := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).2
  let A := Γ(Y, V)
  let B := Γ(X, U₀)
  let φ : A ⟶ B := f.appLE V U₀ hUV
  algebraize [φ.hom]
  have hunr : φ.hom.FormallyUnramified :=
    HasRingHomProperty.appLE @FormallyUnramified f inferInstance ⟨V, hV⟩ ⟨U₀, hU₀⟩ hUV
  have hft : φ.hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨V, hV⟩ ⟨U₀, hU₀⟩ hUV
  have : Algebra.FormallyUnramified A B := hunr
  have : Algebra.FiniteType A B := hft
  let Q := (hU₀.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hQ : Q.IsPrime := (hU₀.primeIdealOf ⟨x, hxU⟩).isPrime
  have : Algebra.IsUnramifiedAt A Q := inferInstance
  obtain ⟨g, hg, P, ψ, hψ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := A) Q
  let Bg := Localization.Away g
  let j₀ : Spec (.of Bg) ⟶ Spec B := Spec.map (CommRingCat.ofHom (algebraMap B Bg))
  have hj₀ : IsOpenImmersion j₀ := IsOpenImmersion.of_isLocalization g
  let e₀ : Spec (.of P.Ring) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A P.Ring))
  have he₀ : Etale e₀ := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr inferInstance
  let i : Spec (.of Bg) ⟶ Spec (.of P.Ring) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have := hU₀.isOpenImmersion_fromSpec
  have := hV.isOpenImmersion_fromSpec
  refine ⟨.of Bg, .of P.Ring, j₀ ≫ hU₀.fromSpec, i, e₀ ≫ hV.fromSpec, inferInstance,
    IsClosedImmersion.spec_of_surjective _ hψ, inferInstance, ?_, ?_⟩
  · have hx : hU₀.fromSpec (hU₀.primeIdealOf ⟨x, hxU⟩) = x := hU₀.fromSpec_primeIdealOf ⟨x, hxU⟩
    have hmem : hU₀.primeIdealOf ⟨x, hxU⟩ ∈ range j₀ := by
      have := PrimeSpectrum.localization_away_comap_range Bg g
      change _ ∈ range (PrimeSpectrum.comap (algebraMap B Bg))
      rw [this]
      exact hg
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, by rw [Scheme.Hom.comp_apply, hp, hx]⟩
  · have h₁ : hU₀.fromSpec ≫ f = Spec.map φ ≫ hV.fromSpec :=
      (hV.SpecMap_appLE_fromSpec f hU₀ hUV).symm
    rw [Category.assoc, h₁, ← Category.assoc, ← Category.assoc]
    congr 1
    simp only [j₀, i, e₀, ← Spec.map_comp]
    congr 1
    ext a
    exact (ψ.commutes a).symm

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- If `f` is unramified, the maps `𝒪_{Y^an, f^an(x)} → 𝒪_{X^an, x}` are surjective. -/
theorem surjective_stalkMap_analyticMap_of_formallyUnramified [FormallyUnramified f]
    (x : analyticSpace X) : Function.Surjective ((analyticMap f).stalkMap x).hom := by
  have := locallyOfFiniteType_of_isOver f
  obtain ⟨U, W, j, i, e, hj, hi, he, hx, h⟩ :=
    exists_closedImmersion_etale_factorization f ((toScheme X).base x)
  -- `U` and `W` as schemes over `ℂ`
  let : (Spec U).Over (Spec (.of ℂ)) := ⟨j ≫ X ↘ Spec (.of ℂ)⟩
  let : (Spec W).Over (Spec (.of ℂ)) := ⟨e ≫ Y ↘ Spec (.of ℂ)⟩
  have : j.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : e.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨by
    change i ≫ e ≫ Y ↘ Spec (.of ℂ) = j ≫ X ↘ Spec (.of ℂ)
    rw [← Category.assoc, ← h, Category.assoc, comp_over]⟩
  have : LocallyOfFiniteType (Spec U ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ X ↘ Spec (.of ℂ)))
  have : LocallyOfFiniteType (Spec W ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (e ≫ Y ↘ Spec (.of ℂ)))
  have : IsSeparated (Spec U ↘ Spec (.of ℂ)) := inferInstance
  have : IsSeparated (Spec W ↘ Spec (.of ℂ)) := inferInstance
  -- `x` comes from `U^an`
  obtain ⟨p, hp⟩ := SchemePoints.exists_map_eq (K := ℂ) j (pointsHomeomorph X x)
    (by rw [pt_pointsHomeomorph]; exact hx)
  obtain ⟨u, rfl⟩ := (pointsHomeomorph (Spec U)).surjective p
  rw [← pointsHomeomorph_analyticMap] at hp
  obtain rfl := (pointsHomeomorph X).injective hp
  have := isOpenImmersion_analyticMap j
  refine surjective_stalkMap_of_isOpenImmersion_comp (analyticMap j) (analyticMap f) u ?_
  have key : analyticMap j ≫ analyticMap f = analyticMap i ≫ analyticMap e := by
    rw [← analyticMap_comp, ← analyticMap_comp, analyticMap_congr h]
  rw [key]
  have := isIso_stalkMap_analyticMap_of_etale e
  exact surjective_stalkMap_comp _ _ u (surjective_stalkMap_analyticMap_of_isClosedImmersion i u)
    (ConcreteCategory.bijective_of_isIso ((analyticMap e).stalkMap _)).2

end AnalyticGluing

/-- A morphism of locally ringed spaces which is injective on points and surjective on local rings is a
monomorphism. -/
theorem _root_.AlgebraicGeometry.LocallyRingedSpace.mono_of_injective_of_surjective_stalkMap
    {A B : LocallyRingedSpace.{0}} (φ : A ⟶ B) (h : Function.Injective φ.base)
    (hs : ∀ a, Function.Surjective (φ.stalkMap a).hom) : Mono φ := by
  refine LocallyRingedSpace.forgetToSheafedSpace.mono_of_mono_map ?_
  apply SheafedSpace.mono_of_base_injective_of_stalk_epi
  · exact h
  · exact fun x ↦ ConcreteCategory.epi_of_surjective _ (hs x)

namespace AnalyticGluing

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- If `f` is a monomorphism, `f^an` is one, in the category of locally ringed spaces. -/
theorem mono_analyticMap [Mono f] : Mono (analyticMap f) := by
  have : IsIso (pullback.diagonal f) := (pullback.isIso_diagonal_iff f).mpr inferInstance
  have : FormallyUnramified f := inferInstance
  exact LocallyRingedSpace.mono_of_injective_of_surjective_stalkMap _
    (injective_analyticMap_of_injective f f.injective)
    (surjective_stalkMap_analyticMap_of_formallyUnramified f)

/-- If `f^an` can be cancelled after the maps `a^an, b^an : Z^an → X^an`, for the `ℂ`-morphisms `a`, `b`
from a separated scheme `Z` locally of finite type over `ℂ`, then `f` is a monomorphism. (It is enough
to take for `a` and `b` the two projections of `X ×_Y X`.) -/
theorem mono_of_forall_analyticMap_comp_eq
    (h : ∀ (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
      [IsSeparated (Z ↘ Spec (.of ℂ))] (a b : Z ⟶ X) [a.IsOver (Spec (.of ℂ))]
      [b.IsOver (Spec (.of ℂ))], analyticMap a ≫ analyticMap f = analyticMap b ≫ analyticMap f →
        analyticMap a = analyticMap b) : Mono f := by
  have := locallyOfFiniteType_of_isOver f
  have : IsSeparated (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : IsSeparated f := IsSeparated.of_comp f (Y ↘ Spec (.of ℂ))
  let Z := pullback f f
  let : Z.Over (Spec (.of ℂ)) := ⟨pullback.fst f f ≫ X ↘ Spec (.of ℂ)⟩
  have : LocallyOfFiniteType (Z ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst f f ≫ X ↘ Spec (.of ℂ)))
  have : IsSeparated (Z ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsSeparated (pullback.fst f f ≫ X ↘ Spec (.of ℂ)))
  have : (pullback.fst f f).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : (pullback.snd f f).IsOver (Spec (.of ℂ)) := ⟨by
    change pullback.snd f f ≫ X ↘ Spec (.of ℂ) = pullback.fst f f ≫ X ↘ Spec (.of ℂ)
    rw [← comp_over f (Spec (.of ℂ)), ← Category.assoc, ← Category.assoc, pullback.condition]⟩
  have key : pullback.fst f f = pullback.snd f f := by
    refine eq_of_analyticMap_eq (h Z (pullback.fst f f) (pullback.snd f f) ?_)
    rw [← analyticMap_comp, ← analyticMap_comp, analyticMap_congr pullback.condition]
  refine ⟨fun {T} a b hab ↦ ?_⟩
  rw [← pullback.lift_fst a b hab, key, pullback.lift_snd]

/-- **XII.3.1 (x)**: for a morphism `f : X → Y` of separated schemes locally of finite type over `ℂ`, the
following are equivalent: `f` is a monomorphism; `f^an` is a monomorphism of locally ringed spaces;
`f^an` can be cancelled after the maps `a^an, b^an : Z^an → X^an`. So being a monomorphism in the category
of analytic spaces, which lies between the last two conditions, is equivalent to them.

SGA does not ask `X` and `Y` to be separated; here `X^an` is built for separated `X` only. -/
theorem mono_tfae : List.TFAE [Mono f, Mono (analyticMap f),
    ∀ (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
      [IsSeparated (Z ↘ Spec (.of ℂ))] (a b : Z ⟶ X) [a.IsOver (Spec (.of ℂ))]
      [b.IsOver (Spec (.of ℂ))], analyticMap a ≫ analyticMap f = analyticMap b ≫ analyticMap f →
        analyticMap a = analyticMap b] := by
  tfae_have 1 → 2 := fun _ ↦ mono_analyticMap f
  tfae_have 2 → 3 := fun _ Z _ _ _ a b _ _ h ↦ (cancel_mono (analyticMap f)).mp h
  tfae_have 3 → 1 := mono_of_forall_analyticMap_comp_eq f
  tfae_finish

/-- **XII.3.1 (x)**: `f` is a monomorphism if and only if `f^an` is a monomorphism of locally ringed
spaces. -/
theorem mono_iff_mono_analyticMap : Mono f ↔ Mono (analyticMap f) :=
  (mono_tfae f).out 1 2

/-! ### Immersions -/

omit [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  [f.IsOver (Spec (.of ℂ))] in
/-- If the composite `φ ≫ ψ` is surjective on a local ring, so is `φ`. -/
lemma surjective_stalkMap_of_comp {A B C : LocallyRingedSpace.{0}} (φ : A ⟶ B) (ψ : B ⟶ C) (a : A)
    (h : Function.Surjective ((φ ≫ ψ).stalkMap a).hom) :
    Function.Surjective (φ.stalkMap a).hom := by
  have key : ((φ ≫ ψ).stalkMap a).hom = (φ.stalkMap a).hom.comp (ψ.stalkMap (φ.base a)).hom := by
    rw [LocallyRingedSpace.stalkMap_comp]
    rfl
  rw [key] at h
  exact Function.Surjective.of_comp h

/-- The points of `f^an(X^an)` are the points of `Y^an` over `f(X)`. -/
lemma range_analyticMap_base :
    range (analyticMap f).base = (toScheme Y).base ⁻¹' range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(toScheme X).base x, ?_⟩
    exact (congrArg (fun k : analyticSpace X ⟶ Y.toLocallyRingedSpace ↦ k.base x)
      (analyticMap_toScheme f)).symm
  · intro hy
    have := locallyOfFiniteType_of_isOver f
    obtain ⟨p, hp⟩ := SchemePoints.exists_map_eq (K := ℂ) f (pointsHomeomorph Y y)
      (by rw [pt_pointsHomeomorph]; exact hy)
    obtain ⟨x, rfl⟩ := (pointsHomeomorph X).surjective p
    rw [← pointsHomeomorph_analyticMap] at hp
    exact ⟨x, (pointsHomeomorph Y).injective hp⟩

/-- XII.3.2 (iv), direct implication: the analytification of an immersion is an embedding with locally
closed image which is surjective on local rings. -/
theorem isEmbedding_analyticMap_of_isImmersion [IsImmersion f] :
    IsEmbedding (analyticMap f).base ∧ IsLocallyClosed (range (analyticMap f).base) ∧
      ∀ z, Function.Surjective ((analyticMap f).stalkMap z).hom := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : ⇑(analyticMap f).base =
        (pointsHomeomorph Y).symm ∘ SchemePoints.map (K := ℂ) f ∘ pointsHomeomorph X := by
      funext x
      simp only [Function.comp_apply]
      rw [← pointsHomeomorph_analyticMap, Homeomorph.symm_apply_apply]
    rw [hm]
    exact (pointsHomeomorph Y).symm.isEmbedding.comp
      ((SchemePoints.isEmbedding_map f).comp (pointsHomeomorph X).isEmbedding)
  · rw [range_analyticMap_base]
    exact (IsImmersion.isLocallyClosed_range (f := f)).preimage (toScheme Y).base.hom.continuous
  · have : IsIso (pullback.diagonal f) := (pullback.isIso_diagonal_iff f).mpr inferInstance
    have : FormallyUnramified f := inferInstance
    exact surjective_stalkMap_analyticMap_of_formallyUnramified f

/-- XII.3.2 (iv), converse: for `f` of finite type, if `f^an` is an embedding with locally closed image
which is surjective on local rings, then `f` is an immersion. -/
theorem isImmersion_of_analyticMap [QuasiCompact f] (h₁ : IsEmbedding (analyticMap f).base)
    (h₂ : IsLocallyClosed (range (analyticMap f).base))
    (h₃ : ∀ z, Function.Surjective ((analyticMap f).stalkMap z).hom) : IsImmersion f := by
  have := locallyOfFiniteType_of_isOver f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  -- `T = f(X)` is locally closed
  let T : Set Y := range f
  have hT : IsLocallyConstructible T := by
    have := f.isLocallyConstructible_image (s := univ) IsLocallyConstructible.univ
    rwa [image_univ] at this
  let C : Set Y := closure T \ T
  have hC : IsLocallyConstructible C :=
    (SchemePoints.isLocallyConstructible_of_isClosed isClosed_closure).inter
      (IsLocallyConstructible.compl hT)
  have hTpt : IsLocallyClosed (SchemePoints.pt ⁻¹' T : Set (SchemePoints ℂ Y)) := by
    have : (SchemePoints.pt ⁻¹' T : Set (SchemePoints ℂ Y)) =
        (pointsHomeomorph Y).symm ⁻¹' range (analyticMap f).base := by
      ext p
      obtain ⟨y, rfl⟩ := (pointsHomeomorph Y).surjective p
      rw [mem_preimage, mem_preimage, Homeomorph.symm_apply_apply, range_analyticMap_base,
        pt_pointsHomeomorph]
      rfl
    rw [this]
    exact h₂.preimage (pointsHomeomorph Y).symm.continuous
  have hCcl : IsClosed C := by
    rw [SchemePoints.isClosed_iff hC]
    have e : (SchemePoints.pt ⁻¹' C : Set (SchemePoints ℂ Y)) =
        closure (SchemePoints.pt ⁻¹' T) \ (SchemePoints.pt ⁻¹' T) := by
      rw [SchemePoints.closure_preimage_pt_eq hT]
      rfl
    rw [e]
    have := hTpt.isOpen_coborder
    rwa [coborder, isOpen_compl_iff] at this
  -- `f` factors through the open set `U`, in which `T` is closed
  let U : Y.Opens := ⟨Cᶜ, hCcl.isOpen_compl⟩
  have hTU : T ⊆ U := fun y hy hyC ↦ hyC.2 hy
  let : U.toScheme.Over (Spec (.of ℂ)) := ⟨U.ι ≫ Y ↘ Spec (.of ℂ)⟩
  have : U.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y ↘ Spec (.of ℂ)))
  have : IsSeparated (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsSeparated (U.ι ≫ Y ↘ Spec (.of ℂ)))
  let g : X ⟶ U := IsOpenImmersion.lift U.ι f (by rwa [Scheme.Opens.range_ι])
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : g.IsOver (Spec (.of ℂ)) := ⟨by
    change g ≫ U.ι ≫ Y ↘ Spec (.of ℂ) = X ↘ Spec (.of ℂ)
    rw [← Category.assoc, hg, comp_over]⟩
  have hgan : analyticMap f = analyticMap g ≫ analyticMap U.ι := by
    rw [← analyticMap_comp, analyticMap_congr hg]
  have hgb : ⇑(analyticMap f).base = (analyticMap U.ι).base ∘ (analyticMap g).base := by
    rw [hgan]
    rfl
  have hι := isOpenImmersion_analyticMap U.ι
  have : QuasiCompact g := by
    have : QuasiCompact (g ≫ U.ι) := by rw [hg]; infer_instance
    exact QuasiCompact.of_comp g U.ι
  have hclosed : IsClosedImmersion g := by
    refine isClosedImmersion_of_analyticMap g ⟨?_, ?_⟩ fun z ↦ ?_
    · rw [hgb] at h₁
      exact IsEmbedding.of_comp (analyticMap g).base.hom.continuous
        (analyticMap U.ι).base.hom.continuous h₁
    · rw [range_analyticMap_base]
      have hcl : IsClosed (range g) := by
        have e : range g = U.ι ⁻¹' closure T := by
          ext u
          constructor
          · rintro ⟨x, rfl⟩
            refine subset_closure ⟨x, ?_⟩
            rw [← Scheme.Hom.comp_apply, hg]
          · intro hu
            have hu' : U.ι u ∈ T := by
              by_contra hn
              exact u.2 ⟨hu, hn⟩
            obtain ⟨x, hx⟩ := hu'
            refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
            rw [← Scheme.Hom.comp_apply, hg]
            exact hx
        rw [e]
        exact isClosed_closure.preimage U.ι.continuous
      exact hcl.preimage (toScheme U.toScheme).base.hom.continuous
    · exact surjective_stalkMap_of_comp (analyticMap g) (analyticMap U.ι) z (hgan ▸ h₃ z)
  rw [← hg]
  infer_instance

/-- **XII.3.2 (iv)**: for `X`, `Y` separated and locally of finite type over `ℂ` and `f : X → Y` of finite
type, `f` is an immersion if and only if `f^an` is one, that is, an embedding with locally closed image
which is surjective on local rings. SGA does not ask `X` and `Y` to be separated. -/
theorem isImmersion_iff_analyticMap [QuasiCompact f] :
    IsImmersion f ↔ IsEmbedding (analyticMap f).base ∧
      IsLocallyClosed (range (analyticMap f).base) ∧
        ∀ z, Function.Surjective ((analyticMap f).stalkMap z).hom :=
  ⟨fun _ ↦ isEmbedding_analyticMap_of_isImmersion f,
    fun ⟨h₁, h₂, h₃⟩ ↦ isImmersion_of_analyticMap f h₁ h₂ h₃⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
