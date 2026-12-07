/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.UniverseChange.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Properties of schemes and morphisms do not depend on the universe

Let `X ≃ X'` and `Y ≃ Y'` be isomorphisms of schemes across universes
(`AlgebraicGeometry.Scheme.UniverseIso`), and let `f : X ⟶ Y` and `f' : X' ⟶ Y'` correspond. If `f`
is affine, finite, étale, locally of finite type, smooth of relative dimension `n` or proper, then
so is `f'`.

A scheme of finite type over a small scheme is small (`Scheme.small_of_locallyOfFiniteType`), so it
has a copy in the smaller universe.
-/

open CategoryTheory TopologicalSpace Opposite

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

namespace UniverseIso

variable {X Y : Scheme.{u}} {X' Y' : Scheme.{v}}

/-- The inverse. -/
abbrev symm (e : X.UniverseIso X') : X'.UniverseIso X := AlgebraicGeometry.UniverseIso.symm e

/-- The homeomorphism. -/
abbrev homeo (e : X.UniverseIso X') : X ≃ₜ X' := AlgebraicGeometry.UniverseIso.homeo e

/-- In one universe, an isomorphism of schemes. -/
def toIso {X Y : Scheme.{u}} (e : X.UniverseIso Y) : X ≅ Y :=
  (fullyFaithfulForgetToLocallyRingedSpace).preimageIso (AlgebraicGeometry.UniverseIso.toIso e)

lemma universeHom_toIso_hom {X Y : Scheme.{u}} (e : X.UniverseIso Y) :
    e.toIso.hom.universeHom = e.hom := by
  refine Eq.trans ?_ (UniverseHom.ofHom_toHom e.hom)
  exact congrArg UniverseHom.ofHom
    (fullyFaithfulForgetToLocallyRingedSpace.map_preimage
      (AlgebraicGeometry.UniverseIso.toIso e).hom)

/-- The open subset corresponding to an open subset. -/
def preimage (e : X.UniverseIso X') (U : X'.Opens) : X.Opens :=
  Opens.comap (e.homeo : C(X, X')) U

lemma mem_preimage (e : X.UniverseIso X') (U : X'.Opens) (x : X) :
    x ∈ e.preimage U ↔ e.hom.base x ∈ U := Iff.rfl

/-- The isomorphisms of rings of sections. -/
def sections (e : X.UniverseIso X') (U : X'.Opens) (W : X.Opens)
    (h : ∀ x, x ∈ W ↔ e.hom.base x ∈ U) : Γ(X', U) ≃+* Γ(X, W) :=
  AlgebraicGeometry.UniverseIso.sections e U W h

/-- Being affine does not depend on the universe. -/
theorem isAffine (e : X.UniverseIso X') [IsAffine X] : IsAffine X' := by
  let r : Γ(X', ⊤) ≃+* Γ(X, ⊤) := e.sections ⊤ ⊤ fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  let e₁ : (Spec Γ(X, ⊤)).UniverseIso X :=
    AlgebraicGeometry.UniverseIso.ofIso (forgetToLocallyRingedSpace.mapIso X.isoSpec.symm)
  let e₂ : (Spec Γ(X', ⊤)).UniverseIso X' :=
    AlgebraicGeometry.UniverseIso.trans (specUniverseIso r.symm)
      (AlgebraicGeometry.UniverseIso.trans e₁ e)
  exact .of_isIso e₂.toIso.inv

/-- The isomorphism restricts to open subschemes. -/
def restrict (e : X.UniverseIso X') (U : X'.Opens) (W : X.Opens)
    (h : ∀ x, x ∈ W ↔ e.hom.base x ∈ U) : (W : Scheme).UniverseIso (U : Scheme) :=
  AlgebraicGeometry.UniverseIso.restrict e U W h

theorem isAffineOpen (e : X.UniverseIso X') {U : X'.Opens} {W : X.Opens}
    (h : ∀ x, x ∈ W ↔ e.hom.base x ∈ U) (hW : IsAffineOpen W) : IsAffineOpen U :=
  have : IsAffine W := hW
  (e.restrict U W h).isAffine

theorem isAffineOpen_preimage (e : X.UniverseIso X') {U : X'.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (e.preimage U) :=
  e.symm.isAffineOpen (fun x ↦ by
    rw [mem_preimage]
    exact ((congrArg (· ∈ U) (AlgebraicGeometry.UniverseIso.hom_inv_base e x)).to_iff).symm) hU

end UniverseIso

lemma Hom.universeHom_app {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) : f.universeHom.app U V h s = f.appLE U V h s := rfl

section Corresponding

variable {X Y : Scheme.{u}} {X' Y' : Scheme.{v}} (e : X.UniverseIso X') (e' : Y.UniverseIso Y')
  {f : X ⟶ Y} {f' : X' ⟶ Y'}

lemma base_comm (hf : e.homEquiv e' f = f') (x : X) :
    e'.hom.base (f x) = f' (e.hom.base x) := by
  have h := (UniverseIso.homEquiv_eq_iff e e' f f').mp hf
  exact congrArg (fun g ↦ g.base x) h

lemma le_preimage (hf : e.homEquiv e' f = f') {U : Y'.Opens} {V : X'.Opens}
    (h : V ≤ f' ⁻¹ᵁ U) : e.preimage V ≤ f ⁻¹ᵁ e'.preimage U := fun x hx ↦ by
  change e'.hom.base (f x) ∈ U
  rw [base_comm e e' hf]
  exact h hx

/-- Corresponding morphisms induce corresponding homomorphisms of rings of sections. -/
lemma appLE_comm (hf : e.homEquiv e' f = f') (U : Y'.Opens) (V : X'.Opens) (h : V ≤ f' ⁻¹ᵁ U)
    (s : Γ(Y', U)) :
    f.appLE (e'.preimage U) (e.preimage V) (le_preimage e e' hf h)
      (e'.sections U (e'.preimage U) (fun _ ↦ Iff.rfl) s) =
    e.sections V (e.preimage V) (fun _ ↦ Iff.rfl) (f'.appLE U V h s) := by
  have h' := (UniverseIso.homEquiv_eq_iff e e' f f').mp hf
  have h₀ : ∀ x ∈ e.preimage V, (f.universeHom.comp e'.hom).base x ∈ U := fun x hx ↦
    le_preimage e e' hf h hx
  have h₁ : ∀ x ∈ e.preimage V, (e.hom.comp f'.universeHom).base x ∈ U := fun x hx ↦ h hx
  have key := UniverseHom.app_congr h' U (e.preimage V) h₀ h₁ s
  rw [UniverseHom.comp_app f.universeHom e'.hom U (e'.preimage U) _ (fun _ h ↦ h)
      (le_preimage e e' hf h),
    UniverseHom.comp_app e.hom f'.universeHom U V _ h (fun _ h ↦ h)] at key
  exact key

/-- The homomorphism of rings of sections of `f'` in terms of the one of `f`. -/
lemma appLE_eq (hf : e.homEquiv e' f = f') (U : Y'.Opens) (V : X'.Opens) (h : V ≤ f' ⁻¹ᵁ U) :
    (f'.appLE U V h).hom =
      (((e.sections V (e.preimage V) (fun _ ↦ Iff.rfl)).symm : _ →+* _).comp
        (f.appLE (e'.preimage U) (e.preimage V) (le_preimage e e' hf h)).hom).comp
          (e'.sections U (e'.preimage U) (fun _ ↦ Iff.rfl) : _ →+* _) := by
  ext s
  change _ = (e.sections V (e.preimage V) (fun _ ↦ Iff.rfl)).symm _
  rw [RingEquiv.eq_symm_apply]
  exact (appLE_comm e e' hf U V h s).symm

/-- A property of morphisms which is given by a property of ring homomorphisms does not depend on
the universe. -/
theorem property_of_hasRingHomProperty {P : MorphismProperty Scheme.{u}}
    {P' : MorphismProperty Scheme.{v}}
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    {Q' : ∀ {R S : Type v} [CommRing R] [CommRing S], (R →+* S) → Prop}
    [HasRingHomProperty P Q] [HasRingHomProperty P' Q']
    (hQ : ∀ {R S : Type u} {R' S' : Type v} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
      (φ : R →+* S) (α : R' ≃+* R) (β : S ≃+* S'), Q φ →
        Q' (((β : S →+* S').comp φ).comp (α : R' →+* R)))
    (hf : e.homEquiv e' f = f') (h : P f) : P' f' := by
  rw [HasRingHomProperty.iff_appLE (P := P')]
  intro U V i
  rw [appLE_eq e e' hf]
  exact hQ _ _ _ (HasRingHomProperty.iff_appLE (P := P).mp h
    ⟨_, e'.isAffineOpen_preimage U.2⟩ ⟨_, e.isAffineOpen_preimage V.2⟩ (le_preimage e e' hf i))

end Corresponding

end AlgebraicGeometry.Scheme

/-- Being étale does not change under isomorphisms of rings, in any universes. -/
lemma RingHom.Etale.comp_ringEquiv {R S : Type u} {R' S' : Type v} [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] (φ : R →+* S) (α : R' ≃+* R) (β : S ≃+* S') (h : φ.Etale) :
    (((β : S →+* S').comp φ).comp (α : R' →+* R)).Etale := by
  algebraize [φ, (β : S →+* S'), ((β : S →+* S').comp φ), (α : R' →+* R),
    (((β : S →+* S').comp φ).comp (α : R' →+* R))]
  have : IsLocalization.Away (1 : S) S' :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one β.bijective
  have : IsLocalization.Away (1 : R') R :=
    IsLocalization.away_of_isUnit_of_bijective _ isUnit_one α.bijective
  have h₁ : Algebra.Etale S S' := .of_isLocalizationAway (1 : S)
  have h₂ : Algebra.Etale R' R := .of_isLocalizationAway (1 : R')
  have h₃ : Algebra.Etale R S' := .comp R S S'
  have h₄ : Algebra.Etale R' S' := .comp R' R S'
  exact h₄

namespace AlgebraicGeometry.Scheme

section Corresponding

variable {X Y : Scheme.{u}} {X' Y' : Scheme.{v}} (e : X.UniverseIso X') (e' : Y.UniverseIso Y')
  {f : X ⟶ Y} {f' : X' ⟶ Y'}

theorem etale_of_universeIso (hf : e.homEquiv e' f = f') [Etale f] : Etale f' :=
  property_of_hasRingHomProperty e e' (P := @Etale) (P' := @Etale) (Q := RingHom.Etale)
    (Q' := RingHom.Etale) (fun φ α β h ↦ h.comp_ringEquiv φ α β) hf ‹_›

theorem locallyOfFiniteType_of_universeIso (hf : e.homEquiv e' f = f') [LocallyOfFiniteType f] :
    LocallyOfFiniteType f' :=
  property_of_hasRingHomProperty e e' (P := @LocallyOfFiniteType) (P' := @LocallyOfFiniteType)
    (Q := RingHom.FiniteType) (Q' := RingHom.FiniteType)
    (fun {R S R' S'} _ _ _ _ φ α β h ↦
      ((RingHom.FiniteType.of_surjective (β : S →+* S') β.surjective).comp h).comp
        (RingHom.FiniteType.of_surjective (α : R' →+* R) α.surjective)) hf ‹_›

theorem smoothOfRelativeDimension_of_universeIso (n : ℕ) (hf : e.homEquiv e' f = f')
    [SmoothOfRelativeDimension n f] : SmoothOfRelativeDimension n f' :=
  property_of_hasRingHomProperty e e' (P := @SmoothOfRelativeDimension n)
    (P' := @SmoothOfRelativeDimension n)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
    (Q' := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
    (fun {R S R' S'} _ _ _ _ φ α β h ↦ by
      obtain ⟨s, hs, h⟩ := h
      refine ⟨β '' s, ?_, ?_⟩
      · refine (Ideal.map_span (β : S →+* S') s).symm.trans ?_
        rw [hs, Ideal.map_top]
      · rintro _ ⟨t, ht, rfl⟩
        let l : Localization.Away t ≃+* Localization.Away (β t) :=
          IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers t)
            (T := Submonoid.powers (β t)) _ _ β (by rw [Submonoid.map_powers]; rfl)
        have hl : (algebraMap S' (Localization.Away (β t))).comp
            (((β : S →+* S').comp φ).comp (α : R' →+* R)) = ((l : _ →+* _).comp
              ((algebraMap S (Localization.Away t)).comp φ)).comp (α : R' →+* R) := by
          ext x
          change _ = l (algebraMap S (Localization.Away t) (φ (α x)))
          exact (IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers t)
            (T := Submonoid.powers (β t)) _ _).symm
        rw [hl]
        have := ((RingHom.IsStandardSmoothOfRelativeDimension.equiv l).comp (h t ht)).comp
          (RingHom.IsStandardSmoothOfRelativeDimension.equiv α)
        simpa using this) hf ‹_›

theorem isAffineHom_of_universeIso (hf : e.homEquiv e' f = f') [IsAffineHom f] :
    IsAffineHom f' where
  isAffine_preimage U hU := by
    refine e.isAffineOpen (W := f ⁻¹ᵁ e'.preimage U) (fun x ↦ ?_)
      ((e'.isAffineOpen_preimage hU).preimage f)
    change e'.hom.base (f x) ∈ U ↔ f' (e.hom.base x) ∈ U
    rw [base_comm e e' hf]

theorem isFinite_of_universeIso (hf : e.homEquiv e' f = f') [IsFinite f] : IsFinite f' := by
  have := isAffineHom_of_universeIso e e' hf
  refine ⟨fun U hU ↦ ?_⟩
  have h₁ : (f'.appLE U (f' ⁻¹ᵁ U) le_rfl).hom.Finite := by
    rw [appLE_eq e e' hf]
    have : e.preimage (f' ⁻¹ᵁ U) = f ⁻¹ᵁ e'.preimage U := by
      ext x
      change f' (e.hom.base x) ∈ U ↔ e'.hom.base (f x) ∈ U
      rw [base_comm e e' hf]
    refine ((RingHom.Finite.of_surjective _ (RingEquiv.surjective _)).comp ?_).comp
      (RingHom.Finite.of_surjective _ (RingEquiv.surjective _))
    have h := IsFinite.finite_app f (e'.preimage U) (e'.isAffineOpen_preimage hU)
    rw [← Scheme.Hom.appLE_eq_app] at h
    have key (W W' : X.Opens) (hW : W ≤ f ⁻¹ᵁ e'.preimage U) (hW' : W' ≤ f ⁻¹ᵁ e'.preimage U)
        (hWW' : W = W') (h : (f.appLE (e'.preimage U) W' hW').hom.Finite) :
        (f.appLE (e'.preimage U) W hW).hom.Finite := by
      subst hWW'
      exact h
    exact key _ _ _ _ this h
  rwa [Scheme.Hom.appLE_eq_app] at h₁

include e in
theorem compactSpace_of_universeIso [CompactSpace X] : CompactSpace X' :=
  UniverseIso.homeo e |>.compactSpace

include e in
theorem quasiSeparatedSpace_of_universeIso [QuasiSeparatedSpace X] : QuasiSeparatedSpace X' :=
  .of_isOpenEmbedding (UniverseIso.homeo e).symm.isOpenEmbedding

end Corresponding

/-- The morphism of spectra in another universe. -/
lemma homEquiv_specUniverseIso {R S : CommRingCat.{u}} {R' S' : CommRingCat.{v}} (φ : R ⟶ S)
    (φ' : R' ⟶ S') (r : R' ≃+* R) (s : S' ≃+* S) (h : ∀ x, s (φ' x) = φ (r x)) :
    (specUniverseIso s).homEquiv (specUniverseIso r) (Spec.map φ) = Spec.map φ' := by
  rw [UniverseIso.homEquiv_eq_iff]
  have h₁ : (Spec.map φ).universeHom = UniverseHom.spec φ.hom :=
    UniverseHom.ofHom_locallyRingedSpaceMap φ
  have h₂ : (Spec.map φ').universeHom = UniverseHom.spec φ'.hom :=
    UniverseHom.ofHom_locallyRingedSpaceMap φ'
  rw [h₁, h₂]
  change (UniverseHom.spec φ.hom).comp (UniverseHom.spec (r : R' →+* R)) =
    (UniverseHom.spec (s : S' →+* S)).comp (UniverseHom.spec φ'.hom)
  rw [UniverseHom.spec_comp, UniverseHom.spec_comp]
  congr 1
  ext x
  exact (h x).symm

section Proper

variable {X Y : Scheme.{u}} {X' Y' : Scheme.{max u v}} (e : X.UniverseIso X')
  (e' : Y.UniverseIso Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}

/-- Corresponding commutative squares have corresponding lifts. -/
def liftStructEquiv {X Y A B : Scheme.{u}} {X' Y' A' B' : Scheme.{v}} (e : X.UniverseIso X')
    (e' : Y.UniverseIso Y') (a : A.UniverseIso A') (b : B.UniverseIso B') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {ρ : A ⟶ B} {ρ' : A' ⟶ B'} {i₁ : A ⟶ X} {i₂ : B ⟶ Y} {j₁ : A' ⟶ X'}
    {j₂ : B' ⟶ Y'} (hf : e.homEquiv e' f = f') (hρ : a.homEquiv b ρ = ρ')
    (h₁ : a.homEquiv e i₁ = j₁) (h₂ : b.homEquiv e' i₂ = j₂) (sq : CommSq i₁ ρ f i₂)
    (sq' : CommSq j₁ ρ' f' j₂) : sq.LiftStruct ≃ sq'.LiftStruct where
  toFun l := ⟨b.homEquiv e l.l, by rw [← hρ, ← UniverseIso.homEquiv_comp, l.fac_left, h₁],
    by rw [← hf, ← UniverseIso.homEquiv_comp, l.fac_right, h₂]⟩
  invFun l := ⟨(b.homEquiv e).symm l.l, by
      apply (a.homEquiv e).injective
      rw [UniverseIso.homEquiv_comp a b e, hρ, Equiv.apply_symm_apply, l.fac_left, h₁], by
      apply (b.homEquiv e').injective
      rw [UniverseIso.homEquiv_comp b e e', hf, Equiv.apply_symm_apply, l.fac_right, h₂]⟩
  left_inv l := by
    ext1
    exact (b.homEquiv e).symm_apply_apply _
  right_inv l := by
    ext1
    exact (b.homEquiv e).apply_symm_apply _

/-- A valuation ring and its field of fractions have copies in a larger universe. -/
theorem exists_valuationRing_ulift (R K : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ (R' K' : Type (max u v)) (_ : CommRing R') (_ : IsDomain R') (_ : ValuationRing R')
      (_ : Field K') (_ : Algebra R' K') (_ : IsFractionRing R' K') (r : R' ≃+* R)
      (κ : K' ≃+* K), ∀ x, κ (algebraMap R' K' x) = algebraMap R K (r x) := by
  let r : ULift.{v} R ≃+* R := ULift.ringEquiv
  have : IsDomain (ULift.{v} R) := r.toMulEquiv.isDomain R
  have : ValuationRing (ULift.{v} R) := Function.Surjective.valuationRing (r.symm : R →+* _)
    r.symm.surjective
  refine ⟨ULift.{v} R, FractionRing (ULift.{v} R), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, r, IsFractionRing.ringEquivOfRingEquiv r,
    fun x ↦ ?_⟩
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing (ULift.{v} R))
    (L := K) r x

/-- A valuation ring and its field of fractions have copies in a larger universe, also as
schemes. -/
theorem exists_specUniverseIso_valuationRing (R K : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ (R' K' : Type (max u v)) (_ : CommRing R') (_ : IsDomain R') (_ : ValuationRing R')
      (_ : Field K') (_ : Algebra R' K') (_ : IsFractionRing R' K')
      (a : (Spec (.of K)).UniverseIso (Spec (.of K')))
      (b : (Spec (.of R)).UniverseIso (Spec (.of R'))),
      a.homEquiv b (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) := by
  obtain ⟨R', K', _, _, _, _, _, _, r, κ, h⟩ := exists_valuationRing_ulift.{u, v} R K
  exact ⟨R', K', _, ‹_›, ‹_›, _, _, ‹_›, specUniverseIso (R := .of K') (S := .of K) κ,
    specUniverseIso (R := .of R') (S := .of R) r, homEquiv_specUniverseIso (R := .of R)
      (S := .of K) (R' := .of R') (S' := .of K') (CommRingCat.ofHom (algebraMap R K))
      (CommRingCat.ofHom (algebraMap R' K')) r κ h⟩

include e e' in
/-- The valuative criterion in a larger universe implies the valuative criterion. -/
theorem valuativeCriterion_of_universeIso (hf : e.homEquiv e' f = f')
    (h : ValuativeCriterion f') : ValuativeCriterion f := by
  rintro ⟨R, K, i₁, i₂, sq⟩
  obtain ⟨R', K', _, _, _, _, _, _, a, b, hab⟩ :=
    exists_specUniverseIso_valuationRing.{u, v} R K
  have sq' : CommSq (a.homEquiv e i₁) (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) f'
      (b.homEquiv e' i₂) := ⟨by
    rw [← hf, ← hab, ← UniverseIso.homEquiv_comp, ← UniverseIso.homEquiv_comp, sq.w]⟩
  obtain ⟨hu⟩ := h ⟨R', K', _, _, sq'⟩
  exact ⟨(liftStructEquiv e e' a b hf hab rfl rfl sq sq').unique⟩

include e e' in
/-- If a copy in a larger universe is proper, so is the morphism (over an affine base). -/
theorem isProper_of_universeIso (hf : e.homEquiv e' f = f') [IsAffine Y] [IsProper f'] :
    IsProper f := by
  have : IsAffine Y' := e'.isAffine
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_universeIso e.symm e'.symm
    (f := f') (f' := f) (by rw [← hf]; exact (e.homEquiv e').symm_apply_apply f)
  have : QuasiCompact f := by
    have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
    have : CompactSpace X := compactSpace_of_universeIso e.symm
    exact (quasiCompact_iff_compactSpace f).mpr inferInstance
  have : QuasiSeparated f := by
    have : QuasiSeparatedSpace X' := quasiSeparatedSpace_of_quasiSeparated f'
    have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_universeIso e.symm
    infer_instance
  have h' : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f' := by
    rw [← IsProper.eq_valuativeCriterion]
    infer_instance
  exact IsProper.of_valuativeCriterion f (valuativeCriterion_of_universeIso e e' hf h'.1.1.1)

end Proper

end AlgebraicGeometry.Scheme
