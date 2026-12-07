/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TamePrimeToPCorollaries

/-!
# Tame sheaves and geometric fibres

A sheaf on `U = X - Y` is tamely ramified relative to `S` if it is so at each geometric point of `S`.

* `isTamelyRamifiedSheafAt_of_isPullback`: tameness at a geometric point `s` of `S` can be checked after a change of base `T ⟶ S` through which `s` factors.
* `isTamelyRamifiedSheafAt_of_charZero`: a locally constant sheaf with finite values is tame at each geometric point of characteristic `0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section CharZero

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- A locally constant sheaf with finite values is tame at each geometric point of characteristic `0`. -/
theorem isTamelyRamifiedSheafAt_of_charZero {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F) (Ω : Type u) [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : Spec (.of Ω) ⟶ S) : IsTamelyRamifiedSheafAt p Y U F Ω s := by
  intro y hy K _ _ _ κ _
  let R := (pullback p s).presheaf.stalk y
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hF κ)
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso V
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ⟨(sheafToPresheaf _ _).mapIso (e.symm ≪≫ (etaleYoneda _).mapIso j)⟩⟩
  intro m hm
  let := Ideal.Quotient.field m
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  refine isTameExtension_of_ringChar_eq_zero R ?_ (L ⧸ m)
  obtain ⟨a, -⟩ := Spec.map_surjective ((pullback p s).fromSpecStalk y ≫ pullback.snd p s)
  rw [ringChar_eq_of_ringHom ((IsLocalRing.residue R).comp a.hom)]
  exact ringChar.eq_zero

end CharZero

section Pullback

variable {X S X₁ S₁ : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} {t : S₁ ⟶ S} {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S₁} (sq : IsPullback g p₁ p t)

include sq in
/-- The geometric fibre does not change after a change of base. -/
lemma exists_isIso_fibre {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S₁) : ∃ θ : pullback p (s ≫ t) ⟶ pullback p₁ s, IsIso θ ∧
    θ ≫ pullback.fst p₁ s ≫ g = pullback.fst p (s ≫ t) ∧ θ ≫ pullback.snd p₁ s = pullback.snd p (s ≫ t) := by
  let a : pullback p (s ≫ t) ⟶ X₁ := sq.lift (pullback.fst p (s ≫ t)) (pullback.snd p (s ≫ t) ≫ s) (by rw [Category.assoc]; exact pullback.condition)
  have ha₁ : a ≫ g = pullback.fst p (s ≫ t) := sq.lift_fst _ _ _
  have ha₂ : a ≫ p₁ = pullback.snd p (s ≫ t) ≫ s := sq.lift_snd _ _ _
  have ha : IsPullback a (pullback.snd p (s ≫ t)) p₁ s := IsPullback.of_right (by rw [ha₁]; exact IsPullback.of_hasPullback p (s ≫ t)) ha₂ sq
  exact ⟨ha.isoPullback.hom, inferInstance, by rw [ha.isoPullback_hom_fst_assoc, ha₁], ha.isoPullback_hom_snd⟩

include sq in
/-- Tameness at a geometric point of `S` can be checked after a change of base `S₁ ⟶ S`. -/
theorem isTamelyRamifiedSheafAt_of_isPullback {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S₁) (hdvr : ∀ y : ↥(pullback p (s ≫ t)), IsMaximalPointOf ((pullback.fst p (s ≫ t)) ⁻¹' Y) y →
      ∃ _ : IsDomain ((pullback p (s ≫ t)).presheaf.stalk y), IsDiscreteValuationRing ((pullback p (s ≫ t)).presheaf.stalk y))
    (hdvr₁ : ∀ y : ↥(pullback p₁ s), IsMaximalPointOf ((pullback.fst p₁ s) ⁻¹' (g ⁻¹' Y)) y →
      ∃ _ : IsDomain ((pullback p₁ s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p₁ s).presheaf.stalk y))
    (h : IsTamelyRamifiedSheafAt p₁ (g ⁻¹' Y) (g ⁻¹ᵁ U) ((etalePullback (g ∣_ U)).obj A) Ω s) : IsTamelyRamifiedSheafAt p Y U A Ω (s ≫ t) := by
  intro y hy K' _ _ _ κ hκ
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_isIso_fibre sq s
  -- the point on the other fibre
  have hpt (z : ↥(pullback p (s ≫ t))) : g (pullback.fst p₁ s (θ z)) = pullback.fst p (s ≫ t) z := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hθ₁]
  have hmax : IsMaximalPointOf ((pullback.fst p₁ s) ⁻¹' (g ⁻¹' Y)) (θ y) := by
    refine ⟨?_, fun z hz hzy ↦ ?_⟩
    · change g (pullback.fst p₁ s (θ y)) ∈ Y
      rw [hpt]
      exact hy.1
    · have hz' : θ (inv θ z) = z := by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
        rfl
      have hy' : inv θ (θ y) = y := by
        rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
        rfl
      have h₁ : inv θ z = y := by
        refine hy.2 _ ?_ ?_
        · change pullback.fst p (s ≫ t) (inv θ z) ∈ Y
          rw [← hpt, hz']
          exact hz
        · have h₂ := hzy.map (inv θ).continuous
          rwa [hy'] at h₂
      rw [← hz', h₁]
  obtain ⟨hdom, hD⟩ := hdvr₁ (θ y) hmax
  obtain ⟨hdom', hD'⟩ := hdvr y hy
  let D := (pullback p₁ s).presheaf.stalk (θ y)
  let D' := (pullback p (s ≫ t)).presheaf.stalk y
  let K := FractionRing D
  let _ : Algebra D D' := (θ.stalkMap y).hom.toAlgebra
  have hloc : IsLocalHom (algebraMap D D') := inferInstanceAs (IsLocalHom (θ.stalkMap y).hom)
  have hfl : Module.Flat D D' := Flat.stalkMap θ y
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  let _ : Algebra D K' := ((algebraMap D' K').comp (algebraMap D D')).toAlgebra
  have t₁ : IsScalarTower D D' K' := .of_algebraMap_eq fun _ ↦ rfl
  have t₂ : IsScalarTower D K K' := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm
  let a₁ : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let q : Spec (.of K) ⟶ X₁ := Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ (pullback p₁ s).fromSpecStalk (θ y) ≫ pullback.fst p₁ s
  have hq : a₁ ≫ q ≫ g = κ ≫ U.ι := by
    have h₁ : a₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) = Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Spec.map (θ.stalkMap y) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext ?_)
      exact (IsScalarTower.algebraMap_eq D K K').symm
    have h₂ : Spec.map (θ.stalkMap y) ≫ (pullback p₁ s).fromSpecStalk (θ y) = (pullback p (s ≫ t)).fromSpecStalk y ≫ θ := Scheme.SpecMap_stalkMap_fromSpecStalk _
    simp only [q, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂, hθ₁, hκ]
  have hr : Set.range q ⊆ Set.range (g ⁻¹ᵁ U).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change g (q w) ∈ U
    have h₁ : w = a₁ (closedPoint K') := Subsingleton.elim (α := PrimeSpectrum K) _ _
    have h₂ : (a₁ ≫ q ≫ g) (closedPoint K') = (κ ≫ U.ι) (closedPoint K') := by rw [hq]
    have h₃ : g (q w) = U.ι (κ (closedPoint K')) := by
      rw [h₁]
      exact h₂
    rw [h₃]
    exact (κ (closedPoint K')).2
  let κ₀ : Spec (.of K) ⟶ (g ⁻¹ᵁ U : Scheme.{u}) := IsOpenImmersion.lift (g ⁻¹ᵁ U).ι q hr
  have hκ₀ : κ₀ ≫ (g ⁻¹ᵁ U).ι = q := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨L, _, _, _, _, _, hL, ⟨i⟩⟩ := h (θ y) hmax K κ₀ hκ₀
  have hκ' : a₁ ≫ κ₀ ≫ g ∣_ U = κ := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, reassoc_of% hκ₀, hq]
  obtain ⟨j⟩ := nonempty_etalePullback_etaleSpec_iso (K' := K') i
  have e₁ : (etalePullback κ).obj A ≅ (etalePullback a₁).obj ((etalePullback κ₀).obj ((etalePullback (g ∣_ U)).obj A)) :=
    eqToIso (by rw [hκ']) ≪≫ ((Scheme.etalePullbackComp a₁ (κ₀ ≫ g ∣_ U)).app A).symm ≪≫ (etalePullback a₁).mapIso ((Scheme.etalePullbackComp κ₀ (g ∣_ U)).app A).symm
  exact ⟨K' ⊗[K] L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, IsTameAlgebra.baseChange (R' := D') (K' := K') hL,
    ⟨(sheafToPresheaf _ _).mapIso e₁ ≪≫ j⟩⟩

end Pullback

end SGA.SGA1.ExposeXIII
