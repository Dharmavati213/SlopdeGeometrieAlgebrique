/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.NormalizationConstant
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField

/-!
# The normalization of a scheme in a closed subscheme of an open subscheme

Let `U` be an open subscheme of `Z`, and `X ⟶ U` integral. Let `N` be the normalization of `Z` in `X`.

* `exists_iso_pullback_fromNormalization`: the inverse image of `U` in `N` is `X`.
* `exists_app_eq_of_isIntegral`: let `V` be an affine open subset of `Z`, in which `U` is the set where a function `h` is invertible. The ring of functions on the inverse
  image of `V` in `N` is integrally closed in its localization at `h`, and `h` is not a zero divisor in it.
* `exists_normalization_over_field`: over a field, for `X` closed in `U`: the normalization in the reduction of `X`.

This is the compactification of XIII 3.1, step 1) 3. SGA takes a normal compactification; here `X` need not be normal.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Normalization

variable {X Z : Scheme.{u}} {U : Z.Opens} (x : X ⟶ U) [IsIntegralHom x] [QuasiCompact U.ι]

/-- The inverse image of `U` in the normalization of `Z` in `X` is `X`. -/
lemma exists_iso_pullback_fromNormalization :
    ∃ φ : X ≅ pullback (x ≫ U.ι).fromNormalization U.ι, φ.hom ≫ pullback.snd _ _ = x ∧ φ.hom ≫ pullback.fst _ _ = (x ≫ U.ι).toNormalization := by
  let u : X ⟶ Z := x ≫ U.ι
  let e : X ⟶ pullback u U.ι := pullback.lift (𝟙 X) x (by simp [u])
  have he₁ : e ≫ pullback.fst u U.ι = 𝟙 X := pullback.lift_fst _ _ _
  have he₂ : e ≫ pullback.snd u U.ι = x := pullback.lift_snd _ _ _
  have hei : IsIso e := by
    refine ⟨pullback.fst u U.ι, he₁, ?_⟩
    refine pullback.hom_ext (by rw [Category.assoc, he₁, Category.comp_id, Category.id_comp]) ?_
    rw [Category.assoc, he₂, Category.id_comp, ← cancel_mono U.ι, Category.assoc]
    exact pullback.condition
  have hint : IsIntegralHom (pullback.snd u U.ι) := by
    have h₁ : pullback.snd u U.ι = inv e ≫ x := by rw [← he₂, IsIso.inv_hom_id_assoc]
    rw [h₁]
    infer_instance
  let t := (pullback.snd u U.ι).toNormalization
  have ht : IsIso t := inferInstance
  let m := u.normalizationPullback U.ι
  have hm : IsIso m := inferInstance
  refine ⟨asIso (e ≫ t ≫ m), ?_, ?_⟩
  · change (e ≫ t ≫ m) ≫ pullback.snd _ _ = x
    rw [Category.assoc, Category.assoc, u.normalizationPullback_snd, Scheme.Hom.toNormalization_fromNormalization, he₂]
  · change (e ≫ t ≫ m) ≫ pullback.fst _ _ = u.toNormalization
    rw [Category.assoc, Category.assoc, u.toNormalization_normalizationPullback_fst, reassoc_of% he₁]

end Normalization

section Functions

variable {X N : Scheme.{u}} (t : X ⟶ N) [IsOpenImmersion t] [QuasiCompact t] [IsIso t.fromNormalization] {W : N.Opens} (hW : IsAffineOpen W)

include hW in
/-- If `N` is its own normalization in the open subscheme `X`, the functions on an affine open subset `W` of `N` are the functions on `W ∩ X` which are integral over
them. -/
lemma app_injective_and_integral : Function.Injective (t.app W).hom ∧ ∀ e, (t.app W).hom.IsIntegralElem e → ∃ r, (t.app W).hom r = e := by
  let _ := (t.app W).hom.toAlgebra
  have h₁ : IsIso (t.fromNormalization.app W) := inferInstance
  have h₂ := t.fromNormalization_app hW
  have h₃ : IsIso (CommRingCat.ofHom (algebraMap Γ(N, W) (integralClosure Γ(N, W) Γ(X, t ⁻¹ᵁ W)))) := by
    have h₄ : CommRingCat.ofHom (algebraMap Γ(N, W) (integralClosure Γ(N, W) Γ(X, t ⁻¹ᵁ W))) = t.fromNormalization.app W ≫ (t.normalizationObjIso hW).hom := by
      rw [h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h₄]
    infer_instance
  have h₅ : Function.Bijective (algebraMap Γ(N, W) (integralClosure Γ(N, W) Γ(X, t ⁻¹ᵁ W))) := (ConcreteCategory.isIso_iff_bijective _).1 h₃
  constructor
  · intro a b hab
    exact h₅.1 (Subtype.ext hab)
  · intro e he
    obtain ⟨r, hr⟩ := h₅.2 ⟨e, he⟩
    exact ⟨r, congrArg Subtype.val hr⟩

include hW in
/-- The same statement, for an affine open subset `W` of `N` in which `X` is the set where a function `h` is invertible: `h` is not a zero divisor, and the functions on `W`
are integrally closed in the functions on the set where `h` is invertible. -/
lemma isIntegrallyClosed_basicOpen {h : Γ(N, W)} (hh : N.basicOpen h = W ⊓ t.opensRange) :
    Function.Injective (N.presheaf.map (homOfLE (N.basicOpen_le h)).op).hom ∧ ∀ e, (N.presheaf.map (homOfLE (N.basicOpen_le h)).op).hom.IsIntegralElem e →
      ∃ r, (N.presheaf.map (homOfLE (N.basicOpen_le h)).op).hom r = e := by
  let ρ : Γ(N, W) ⟶ Γ(N, N.basicOpen h) := N.presheaf.map (homOfLE (N.basicOpen_le h)).op
  have hpre : t ⁻¹ᵁ W = t ⁻¹ᵁ N.basicOpen h := by
    rw [hh, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_opensRange, inf_top_eq]
  let τ : Γ(N, N.basicOpen h) ⟶ Γ(X, t ⁻¹ᵁ N.basicOpen h) := t.app (N.basicOpen h)
  have hτ : IsIso τ := by
    refine Scheme.Hom.isIso_app t _ ?_
    rw [hh]
    exact inf_le_right
  let ε : Γ(X, t ⁻¹ᵁ W) ⟶ Γ(X, t ⁻¹ᵁ N.basicOpen h) := X.presheaf.map (eqToHom hpre.symm).op
  have hε : IsIso ε := inferInstance
  have hcomm : ρ ≫ τ = t.app W ≫ ε := t.naturality _
  have hcomm' (r) : τ.hom (ρ.hom r) = ε.hom ((t.app W).hom r) := congr(($hcomm).hom r)
  have hτb : Function.Bijective τ.hom := (ConcreteCategory.isIso_iff_bijective τ).1 hτ
  have hεb : Function.Bijective ε.hom := (ConcreteCategory.isIso_iff_bijective ε).1 hε
  obtain ⟨hinj, hint⟩ := app_injective_and_integral t hW
  constructor
  · intro a b hab
    refine hinj (hεb.1 ?_)
    rw [← hcomm', ← hcomm']
    exact congrArg τ.hom hab
  · rintro e ⟨p, hp, hpe⟩
    obtain ⟨e', he'⟩ := hεb.2 (τ.hom e)
    have h₁ : (t.app W).hom.IsIntegralElem e' := by
      refine ⟨p, hp, hεb.1 ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, he']
      have h₂ : ε.hom.comp (t.app W).hom = τ.hom.comp ρ.hom := RingHom.ext fun r ↦ (hcomm' r).symm
      rw [h₂, ← Polynomial.hom_eval₂]
      exact (congrArg τ.hom hpe).trans (map_zero _)
    obtain ⟨r, hr⟩ := hint e' h₁
    refine ⟨r, hτb.1 ?_⟩
    rw [← he', ← hr]
    exact hcomm' r

end Functions

/-- Let `Z` be of finite type over a field, `U` an open subscheme of `Z`, and `X` a closed subscheme of `U`. There is a finite morphism `ν : N ⟶ Z` of finite presentation
such that:

* the inverse image of `U` in `N` lies over `X`, and the map to `X` is a surjective closed immersion;
* over an affine open subset `V` of `Z` in which `U` is the set where a function `h` is invertible, `h` is not a zero divisor in the ring of functions of `N`, and this ring
  is integrally closed in its localization at `h`. -/
theorem exists_normalization_over_field (K : Type u) [Field K] {X Z : Scheme.{u}} (pZ : Z ⟶ Spec (.of K)) [LocallyOfFiniteType pZ] [QuasiCompact pZ] {U : Z.Opens}
    (x : X ⟶ U) [IsClosedImmersion x] :
    ∃ (N : Scheme.{u}) (ν : N ⟶ Z), IsFinite ν ∧ LocallyOfFinitePresentation ν ∧
      IsIso (pullback.map ν (x ≫ U.ι) ν U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp)) ∧ Surjective (pullback.snd ν (x ≫ U.ι)) ∧
      IsClosedImmersion (pullback.snd ν (x ≫ U.ι)) ∧
      ∀ (V : Z.Opens) (_ : IsAffineOpen V) (h : Γ(Z, V)), Z.basicOpen h = V ⊓ U →
        Function.Injective (N.presheaf.map (homOfLE (N.basicOpen_le ((ν.app V).hom h))).op).hom ∧
          ∀ e, (N.presheaf.map (homOfLE (N.basicOpen_le ((ν.app V).hom h))).op).hom.IsIntegralElem e →
            ∃ r, (N.presheaf.map (homOfLE (N.basicOpen_le ((ν.app V).hom h))).op).hom r = e := by
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian pZ
  let r : X.nilradical.subscheme ⟶ X := X.nilradical.subschemeι
  have hr : IsClosedImmersion r := inferInstance
  have hrs : Surjective r := by
    refine ⟨fun y ↦ ?_⟩
    have h₁ : Set.range r = Set.univ := by
      rw [Scheme.IdealSheafData.range_subschemeι, ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have h₂ : y ∈ Set.range r := by
      rw [h₁]
      trivial
    exact h₂
  let x' : X.nilradical.subscheme ⟶ U := r ≫ x
  have hx' : IsClosedImmersion x' := inferInstance
  have hred : IsReduced X.nilradical.subscheme := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_top]
    infer_instance
  let u : X.nilradical.subscheme ⟶ Z := x' ≫ U.ι
  have huft : LocallyOfFiniteType (u ≫ pZ) := inferInstance
  have hfin : IsFinite u.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field K pZ (u ≫ pZ) u rfl
  obtain ⟨φ, hφ₂, hφ₁⟩ := exists_iso_pullback_fromNormalization x'
  let ν := u.fromNormalization
  let N := u.normalization
  -- the inverse image of `U`
  have hmono : Mono x := inferInstance
  let x₁ : X ⟶ Z := x ≫ U.ι
  let m : pullback ν x₁ ⟶ pullback ν U.ι := pullback.map ν x₁ ν U.ι (𝟙 N) x (𝟙 Z) ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  have hm₁ : m ≫ pullback.fst ν U.ι = pullback.fst ν x₁ := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm₂ : m ≫ pullback.snd ν U.ι = pullback.snd ν x₁ ≫ x := by simp [m]
  let l : X.nilradical.subscheme ⟶ pullback ν x₁ := pullback.lift (φ.hom ≫ pullback.fst ν U.ι) r (by
    rw [Category.assoc, pullback.condition, reassoc_of% hφ₂]
    simp [x', x₁])
  have hl₁ : l ≫ pullback.fst ν x₁ = φ.hom ≫ pullback.fst ν U.ι := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd ν x₁ = r := pullback.lift_snd _ _ _
  have hlm : l ≫ m = φ.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hm₁, hl₁]
    · rw [Category.assoc, hm₂, reassoc_of% hl₂]
      exact hφ₂.symm
  have hmm : Mono m := by
    refine ⟨fun a b hab ↦ pullback.hom_ext ?_ ?_⟩
    · rw [← hm₁, reassoc_of% hab]
    · rw [← cancel_mono x, Category.assoc, Category.assoc, ← hm₂, reassoc_of% hab]
  have hmi : IsIso m := by
    refine ⟨φ.inv ≫ l, ?_, ?_⟩
    · rw [← cancel_mono m, Category.assoc, Category.assoc, hlm, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hlm, Iso.inv_hom_id]
  have hli : IsIso l := by
    have h₁ : l = φ.hom ≫ inv m := by rw [← hlm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h₁]
    infer_instance
  have hclosed : IsClosedImmersion (pullback.snd ν x₁) := by
    have h₁ : pullback.snd ν x₁ = inv l ≫ r := (IsIso.eq_inv_comp l).2 hl₂
    rw [h₁]
    infer_instance
  refine ⟨N, ν, hfin, inferInstance, hmi, ⟨fun y ↦ ?_⟩, hclosed, fun V hV h hh ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hrs.surj y
    refine ⟨l z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hl₂, hz]
  · -- the functions
    let t : X.nilradical.subscheme ⟶ N := u.toNormalization
    have ht : t = φ.hom ≫ pullback.fst ν U.ι := hφ₁.symm
    have hto : IsOpenImmersion t := by
      rw [ht]
      infer_instance
    have htn : IsIso t.fromNormalization := Scheme.isIso_fromNormalization_toNormalization u
    have hW : IsAffineOpen (ν ⁻¹ᵁ V) := hV.preimage ν
    refine isIntegrallyClosed_basicOpen t hW ?_
    have h₁ : t.opensRange = ν ⁻¹ᵁ U := by
      refine TopologicalSpace.Opens.ext ?_
      have h₂ : Set.range t = ν ⁻¹' (U : Set Z) := by
        rw [ht]
        have h₃ : Set.range (φ.hom ≫ pullback.fst ν U.ι) = Set.range (pullback.fst ν U.ι) := by
          ext z
          constructor
          · rintro ⟨w, rfl⟩
            exact ⟨φ.hom w, (Scheme.Hom.comp_apply _ _ _).symm⟩
          · rintro ⟨w, rfl⟩
            refine ⟨φ.inv w, ?_⟩
            rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
        rw [h₃, Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
      exact h₂
    rw [h₁]
    have h₂ : N.basicOpen ((ν.app V).hom h) = ν ⁻¹ᵁ Z.basicOpen h := (Scheme.preimage_basicOpen ν h).symm
    rw [h₂, hh, Scheme.Hom.preimage_inf]

end SGA.SGA1.ExposeXIII
