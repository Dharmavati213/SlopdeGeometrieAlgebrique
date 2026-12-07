/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Smooth.NoetherianDescent
import SGA.SGA1.ExposeI.Unramified
import SGA.SGA1.ExposeII.FieldEtale
import SGA.SGA1.ExposeIX.EtaleMorphismDescent

/-!
# SGA 1, IX.1.1, IX.1.2 and IX.1.9: étale morphisms without noetherian hypotheses

* `IsEtaleAt f x` (IX.1.1): near `x`, the morphism `f` is a base change of an étale morphism of affine schemes
  whose target is noetherian. `isEtaleAt_iff` shows that this holds if and only if `f` is étale in mathlib's
  sense on a neighbourhood of `x`.
* `isEtaleAt_iff_flat_and_isUnramifiedAt` (IX.1.2): `f` is étale at `x` if and only if it is of finite
  presentation at `x` and flat at `x`, and the local ring of the fibre at `x` is a finite separable extension
  of the residue field.
* `isFinite_and_etale_iff` (IX.1.9): étale coverings of a scheme.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA1.ExposeIX

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **IX.1.1**: `f : X ⟶ Y` is étale at `x`: there are an affine open neighbourhood `U` of `f(x)`, an affine open
neighbourhood `V` of `x` over `U`, a noetherian affine scheme `U₀`, an étale affine `U₀`-scheme `V₀` and a morphism
`U ⟶ U₀` with `V ≅ V₀ ×_{U₀} U`. -/
def IsEtaleAt (x : X) : Prop :=
  ∃ (R S : CommRingCat.{u}) (iU : Spec R ⟶ Y) (iV : Spec S ⟶ X) (_ : IsOpenImmersion iU)
    (_ : IsOpenImmersion iV) (φ : Spec S ⟶ Spec R) (A B : CommRingCat.{u}) (_ : IsNoetherianRing A)
    (e : Spec B ⟶ Spec A) (_ : Etale e) (b : Spec S ⟶ Spec B) (a : Spec R ⟶ Spec A),
    x ∈ Set.range iV ∧ φ ≫ iU = iV ≫ f ∧ IsPullback b φ e a

/-- The restriction to the image of an open immersion `j` is étale if the composite with `j` is. -/
private lemma etale_opensRange_ι_comp {V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] [h : Etale (j ≫ f)] :
    Etale (j.opensRange.ι ≫ f) := by
  have e : j.opensRange.ι ≫ f = j.isoOpensRange.inv ≫ j ≫ f := by
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  rw [e]
  infer_instance

/-- **IX.1.1**: SGA's definition agrees with mathlib's: `f` is étale at `x` if and only if its restriction to an open
neighbourhood of `x` is étale. -/
theorem isEtaleAt_iff (x : X) : IsEtaleAt f x ↔ ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  constructor
  · rintro ⟨R, S, iU, iV, _, _, φ, A, B, _, e, _, b, a, hx, hφ, hsq⟩
    have : Etale φ := MorphismProperty.of_isPullback hsq ‹_›
    have : Etale (iV ≫ f) := by
      rw [← hφ]
      infer_instance
    exact ⟨iV.opensRange, hx, etale_opensRange_ι_comp f iV⟩
  · rintro ⟨W, hx, _⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((W.ι ≫ f) ⟨x, hx⟩)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      W.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hxU
        (U.2.preimage (W.ι ≫ f).continuous)
    have hét := HasRingHomProperty.appLE @Etale (W.ι ≫ f) ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
    algebraize [((W.ι ≫ f).appLE U V hVU).hom]
    obtain ⟨A, B, _, _, hA, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg (R := ℤ)
      (A := Γ(Y, U)) (B := Γ(W.toScheme, V))
    have : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
    have hpush : IsPushout (CommRingCat.ofHom (algebraMap A Γ(Y, U)))
        (CommRingCat.ofHom (algebraMap A B)) ((W.ι ≫ f).appLE U V hVU)
        (CommRingCat.ofHom (e.symm.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight :
          B →ₐ[A] TensorProduct A Γ(Y, U) B).toRingHom)) := by
      refine (CommRingCat.isPushout_tensorProduct A Γ(Y, U) B).of_iso (Iso.refl _) (Iso.refl _)
        (Iso.refl _) e.symm.toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
      · ext r
        exact e.symm.commutes r
      · ext r
        rfl
    have : IsOpenImmersion (IsAffineOpen.fromSpec hU) := IsAffineOpen.isOpenImmersion_fromSpec hU
    have : IsOpenImmersion (IsAffineOpen.fromSpec hV) := IsAffineOpen.isOpenImmersion_fromSpec hV
    refine ⟨_, _, IsAffineOpen.fromSpec hU, IsAffineOpen.fromSpec hV ≫ W.ι, inferInstance, inferInstance,
      Spec.map ((W.ι ≫ f).appLE U V hVU), .of A, .of B, inferInstance,
      Spec.map (CommRingCat.ofHom (algebraMap A B)),
      HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance), _, _, ?_, ?_,
      (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).flip⟩
    · have hxV' : (⟨x, hx⟩ : W.toScheme) ∈ Set.range (IsAffineOpen.fromSpec hV) :=
        (IsAffineOpen.range_fromSpec hV).ge hxV
      obtain ⟨z, hz⟩ := hxV'
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]; rfl⟩
    · rw [Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec (W.ι ≫ f) hU hV hVU]

section Algebra

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [IsLocalRing A]
  [IsLocalRing B] [Algebra R S] [Algebra R A] [Algebra S B] [Algebra R B] [Algebra A B]
  [IsScalarTower R S B] [IsScalarTower R A B] [IsLocalHom (algebraMap A B)] (p : Ideal R) [p.IsPrime]
  (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime A p] [IsLocalization.AtPrime B q]

include p in
/-- Being étale at a prime `q`, in terms of the local homomorphism of local rings. -/
private lemma isEtaleAt_iff_local [Algebra.FinitePresentation R S] : Algebra.IsEtaleAt R q ↔
    Module.Flat A B ∧ ExposeI.IsUnramifiedLocalHom A B := by
  have : Algebra.EssFiniteType S B := .of_isLocalization B q.primeCompl
  have : Algebra.EssFiniteType R B := .comp R S B
  have : Algebra.EssFiniteType A B := .of_comp R A B
  have hfl : Module.Flat A B ↔ Module.Flat R B := Module.flat_iff_of_isLocalization A p.primeCompl B
  let e : Localization.AtPrime q ≃ₐ[R] B :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B).restrictScalars R
  rw [ExposeI.isUnramifiedLocalHom_iff_formallyUnramified, hfl]
  constructor
  · intro _
    have : Algebra.FormallyEtale R B := .of_equiv e
    have : Algebra.IsSmoothAt R q := inferInstanceAs (Algebra.FormallySmooth R (Localization.AtPrime q))
    have : Module.Flat R (Localization.AtPrime q) := ExposeII.IsSmoothAt.flat_localization q
    exact ⟨Module.Flat.of_linearEquiv e.symm.toLinearEquiv,
      Algebra.FormallyUnramified.of_restrictScalars R A B⟩
  · rintro ⟨_, _⟩
    have : Algebra.FormallyUnramified R A := .of_isLocalization p.primeCompl
    have : Algebra.FormallyUnramified R B := .comp R A B
    have : Algebra.IsUnramifiedAt R q := Algebra.FormallyUnramified.of_equiv e.symm
    exact ExposeII.isEtaleAt_of_flat_of_isUnramifiedAt q (Module.Flat.of_linearEquiv e.toLinearEquiv)

end Algebra

/-- `f` is unramified at `x`, in terms of the local rings: the maximal ideal of `𝒪_{f(x)}` generates the one of `𝒪_x`
(so that the local ring of the fibre at `x` is the field `κ(x)`), and `κ(x)` is a finite separable extension of
`κ(f(x))`. -/
def IsUnramifiedAtPoint (x : X) : Prop :=
  @ExposeI.IsUnramifiedLocalHom (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) _ _
    (f.stalkMap x).hom.toAlgebra _ _ (inferInstanceAs (IsLocalHom (f.stalkMap x).hom))

/-- For `f` locally of finite presentation: `f` is étale on a neighbourhood of `x` if and only if it is flat and
unramified at `x`. -/
private lemma exists_etale_iff_of_locallyOfFinitePresentation [LocallyOfFinitePresentation f] (x : X) :
    (∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f)) ↔
      (f.stalkMap x).hom.Flat ∧ IsUnramifiedAtPoint f x := by
  let algAB : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have hloc : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  obtain ⟨_, ⟨U, hU', rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  have hU : IsAffineOpen U := hU'
  -- the statement for one affine open neighbourhood `V` of `x`
  have key (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V) :
      letI := (f.appLE U V hVU).hom.toAlgebra
      Algebra.IsEtaleAt Γ(Y, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal ↔
        (f.stalkMap x).hom.Flat ∧ IsUnramifiedAtPoint f x := by
    let algRS : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    let algRA : Algebra Γ(Y, U) (Y.presheaf.stalk (f x)) := (Y.presheaf.germ U (f x) hxU).hom.toAlgebra
    let algSB : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hxV).hom.toAlgebra
    let algRB : Algebra Γ(Y, U) (X.presheaf.stalk x) :=
      ((X.presheaf.germ V x hxV).hom.comp (f.appLE U V hVU).hom).toAlgebra
    have : IsScalarTower Γ(Y, U) Γ(X, V) (X.presheaf.stalk x) := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower Γ(Y, U) (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
      refine .of_algebraMap_eq fun r ↦ ?_
      change (f.appLE U V hVU ≫ X.presheaf.germ V x hxV) r =
        (Y.presheaf.germ U (f x) hxU ≫ f.stalkMap x) r
      rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    have : IsLocalization.AtPrime (Y.presheaf.stalk (f x)) (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal :=
      hU.isLocalization_stalk ⟨f x, hxU⟩
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
      hV.isLocalization_stalk ⟨x, hxV⟩
    have : Algebra.FinitePresentation Γ(Y, U) Γ(X, V) :=
      HasRingHomProperty.appLE @LocallyOfFinitePresentation f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
    exact isEtaleAt_iff_local (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  constructor
  · rintro ⟨W, hxW, _⟩
    obtain ⟨_, ⟨V, hV', rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((W ⊓ f ⁻¹ᵁ U : X.Opens) : Set X) from ⟨hxW, hxU⟩) (W ⊓ f ⁻¹ᵁ U).2
    have hV : IsAffineOpen V := hV'
    have hVU : V ≤ f ⁻¹ᵁ U := fun _ h ↦ (hVW h).2
    refine (key V hV hVU hxV).mp ?_
    let algRS : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    have hr : Set.range hV.fromSpec ⊆ Set.range W.ι := by
      rw [hV.range_fromSpec, Scheme.Opens.range_ι]
      exact fun _ h ↦ (hVW h).1
    have h1 : Etale (Spec.map (f.appLE U V hVU) ≫ hU.fromSpec) := by
      rw [IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU, ← IsOpenImmersion.lift_fac W.ι hV.fromSpec hr,
        Category.assoc]
      infer_instance
    have h2 : Etale (Spec.map (f.appLE U V hVU)) := Etale.of_comp _ hU.fromSpec
    have h3 : Algebra.Etale Γ(Y, U) Γ(X, V) :=
      RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h2)
    have h4 := Algebra.etaleLocus_eq_univ_iff_etale.mpr h3
    exact h4.ge (Set.mem_univ (hV.primeIdealOf ⟨x, hxV⟩))
  · intro h
    obtain ⟨_, ⟨V, hV', rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((f ⁻¹ᵁ U : X.Opens) : Set X) from hxU) (f ⁻¹ᵁ U).2
    have hV : IsAffineOpen V := hV'
    let algRS : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    have : Algebra.FinitePresentation Γ(Y, U) Γ(X, V) :=
      HasRingHomProperty.appLE @LocallyOfFinitePresentation f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
    have hq := (key V hV hVU hxV).mpr h
    -- `Γ(X, V)` is étale over `Γ(Y, U)` on a basic open set `D(g)` that contains `x`
    obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hgx, hg⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
        (show hV.primeIdealOf ⟨x, hxV⟩ ∈ Algebra.etaleLocus Γ(Y, U) Γ(X, V) from hq)
        Algebra.isOpen_etaleLocus
    have hét : Algebra.Etale Γ(Y, U) (Localization.Away g) :=
      Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hg
    let ψ : Γ(X, V) ⟶ .of (Localization.Away g) :=
      CommRingCat.ofHom (algebraMap Γ(X, V) (Localization.Away g))
    have hψ : IsOpenImmersion (Spec.map ψ) := Scheme.isOpenImmersion_SpecMap_localizationAway g
    let j : Spec (.of (Localization.Away g)) ⟶ X := Spec.map ψ ≫ hV.fromSpec
    have hxj : x ∈ Set.range j := by
      have h7 : hV.primeIdealOf ⟨x, hxV⟩ ∈ (Spec.map ψ).opensRange := by
        rw [Scheme.Hom.opensRange_localizationAway]
        exact hgx
      obtain ⟨z, hz⟩ := h7
      refine ⟨z, ?_⟩
      rw [Scheme.Hom.comp_apply, hz, hV.fromSpec_primeIdealOf]
    have hjét : Etale (j ≫ f) := by
      have h8 : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (Localization.Away g))) ≫
          hU.fromSpec := by
        rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU, ← Category.assoc,
          ← Spec.map_comp]
        rfl
      have h9 : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (Localization.Away g)))) :=
        HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hét)
      rw [h8]
      infer_instance
    exact ⟨j.opensRange, hxj, etale_opensRange_ι_comp f j⟩

/-- **IX.1.2**: `f` is étale at `x` if and only if, on some open neighbourhood `W` of `x`, `f` is locally of finite
presentation, flat at `x` and unramified at `x` (see `IsUnramifiedAtPoint`). The local ring of `W` at `x` is the one
of `X`. -/
theorem isEtaleAt_iff_flat_and_isUnramifiedAt (x : X) : IsEtaleAt f x ↔
    ∃ (W : X.Opens) (hx : x ∈ W), LocallyOfFinitePresentation (W.ι ≫ f) ∧
      ((W.ι ≫ f).stalkMap ⟨x, hx⟩).hom.Flat ∧ IsUnramifiedAtPoint (W.ι ≫ f) ⟨x, hx⟩ := by
  rw [isEtaleAt_iff]
  constructor
  · rintro ⟨W, hx, _⟩
    refine ⟨W, hx, inferInstance, (exists_etale_iff_of_locallyOfFinitePresentation (W.ι ≫ f) ⟨x, hx⟩).mp
      ⟨⊤, trivial, inferInstance⟩⟩
  · rintro ⟨W, hx, hlofp, h⟩
    obtain ⟨W', hx', hét⟩ :=
      (exists_etale_iff_of_locallyOfFinitePresentation (W.ι ≫ f) ⟨x, hx⟩).mpr h
    have : Etale ((W'.ι ≫ W.ι) ≫ f) := by
      rw [Category.assoc]
      exact hét
    exact ⟨(W'.ι ≫ W.ι).opensRange, ⟨⟨⟨x, hx⟩, hx'⟩, rfl⟩, etale_opensRange_ι_comp f _⟩

/-! ### IX.1.9 -/

/-- If all fibres of `f` are étale, then the base change of `f` to every field is étale. -/
private lemma etale_pullback_snd_of_etale_fiber (h : ∀ y, Etale (f.fiberToSpecResidueField y))
    (K : Type u) [Field K] (s : Spec (.of K) ⟶ Y) : Etale (pullback.snd f s) := by
  obtain ⟨y, t, ht⟩ : ∃ (y : Y) (t : Spec (.of K) ⟶ Spec (Y.residueField y)),
      t ≫ Y.fromSpecResidueField y = s :=
    ⟨_, _, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y s⟩
  have hy : Etale (pullback.snd f (Y.fromSpecResidueField y)) := h y
  rw [← ht, ← pullbackLeftPullbackSndIso_inv_snd_snd f (Y.fromSpecResidueField y) t]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- **IX.1.9**: `f : X ⟶ Y` is finite and étale if and only if it is affine, `f_* 𝒪_X` is locally free of finite
type (that is, for every affine open `U ⊆ Y` the `Γ(Y, U)`-module `Γ(X, f⁻¹(U))` is finitely generated and
projective), and all fibres are étale (that is, they are spectra of separable algebras).

As SGA says, an étale scheme over a field `k` that is finite is the spectrum of a product of finite separable
extensions of `k` (`ExposeI.etale_over_field_iff`). -/
theorem isFinite_and_etale_iff : IsFinite f ∧ Etale f ↔ IsAffineHom f ∧
    (∀ U : Y.Opens, IsAffineOpen U →
      letI := (f.app U).hom.toAlgebra
      Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) ∧ Module.Projective Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) ∧
    ∀ y, Etale (f.fiberToSpecResidueField y) := by
  -- for `f` affine, the part over an affine open `U`
  have key [IsAffineHom f] (U : Y.Opens) (hU : IsAffineOpen U) :
      IsPullback (hU.preimage f).fromSpec (Spec.map (f.app U)) f hU.fromSpec := by
    have hw : (hU.preimage f).fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec := by
      rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec]
    refine (IsOpenImmersion.isPullback (Spec.map (f.app U)) (hU.preimage f).fromSpec hU.fromSpec f
      hw ?_).flip
    rw [hU.opensRange_fromSpec, (hU.preimage f).opensRange_fromSpec]
  constructor
  · rintro ⟨_, _⟩
    refine ⟨inferInstance, fun U hU ↦ ?_, fun y ↦ ?_⟩
    · let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
      have h1 : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
      have h2 : Etale (Spec.map (f.app U)) := MorphismProperty.of_isPullback (key U hU) ‹_›
      have h3 : Algebra.Etale Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
        RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h2)
      exact ⟨h1, (projective_and_etale_fiber_of_finite_etale _ _).1⟩
    · exact inferInstanceAs (Etale (pullback.snd f _))
  · rintro ⟨_, hfin, hfib⟩
    have hf : IsFinite f := ⟨fun U hU ↦ (hfin U hU).1⟩
    refine ⟨hf, ?_⟩
    have hspec (U : Y.Opens) (hU : IsAffineOpen U) : Etale (Spec.map (f.app U)) := by
      let algRB : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
      obtain ⟨_, _⟩ := hfin U hU
      refine HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr ?_)
      refine etale_of_projective_of_etale_fiber fun p _ ↦ ?_
      let t : Spec (.of p.ResidueField) ⟶ Spec Γ(Y, U) :=
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) p.ResidueField))
      have h1 : Etale (pullback.snd f (t ≫ hU.fromSpec)) :=
        etale_pullback_snd_of_etale_fiber f hfib p.ResidueField _
      -- the fibre of `f` at `p` is `Spec (κ(p) ⊗ Γ(X, f⁻¹(U)))`
      have hsq := (IsPullback.of_hasPullback t (Spec.map (f.app U))).flip.paste_horiz (key U hU)
      have h2 : Etale (pullback.fst t (Spec.map (f.app U))) := by
        rw [← hsq.isoPullback_hom_snd]
        infer_instance
      have h2' : Etale (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) p.ResidueField)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U))))) := h2
      have h3 := MorphismProperty.comp_mem @Etale
        (pullbackSpecIso Γ(Y, U) p.ResidueField Γ(X, f ⁻¹ᵁ U)).inv _ inferInstance h2'
      rw [pullbackSpecIso_inv_fst'] at h3
      exact RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h3)
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Etale) (fun U : Y.affineOpens ↦ U.1)
      (iSup_affineOpens_eq_top Y) fun ⟨U, hU⟩ ↦ ?_
    have := hspec U hU
    have h1 : Etale (f ∣_ U ≫ U.ι) := by
      have h2 : f ∣_ U ≫ U.ι = (hU.preimage f).isoSpec.hom ≫ Spec.map (f.app U) ≫ hU.fromSpec := by
        rw [← (key U hU).w, IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
          morphismRestrict_ι]
      rw [h2]
      infer_instance
    exact Etale.of_comp _ U.ι

end SGA.SGA1.ExposeIX
