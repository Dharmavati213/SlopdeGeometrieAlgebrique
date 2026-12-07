/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SkyscraperGroup
import SGA.SGA1.ExposeXIII.TameGaloisClosure
import SGA.SGA1.ExposeXIII.TameInverseImage

/-!
# Tameness can be checked étale locally

* `IsTamelyRamifiedSheaf.of_etale_local`: a locally constant sheaf with finite values on `U = X - Y` is tame if, near each point of `Y`, its restriction to some étale
  neighbourhood is tame.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- Tameness can be checked étale locally: let `A` be a locally constant sheaf with finite values on `U`. Suppose that each point of `Y` is in the image of an étale `v : V ⟶ X`, such
that the restriction of `A` to `V` is tame. Then `A` is tame. -/
theorem IsTamelyRamifiedSheaf.of_etale_local (hY : IsNormalCrossingsSupport p Y) {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hA : IsLocallyConstantConstructible A) (h : ∀ x ∈ Y, ∃ (V : Scheme.{u}) (v : V ⟶ X) (_ : Etale v), x ∈ Set.range v ∧
      IsTamelyRamifiedSheaf (v ≫ p) (v ⁻¹' Y) (v ⁻¹ᵁ U) ((etalePullback (v ∣_ U)).obj A)) : IsTamelyRamifiedSheaf p Y U A := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨V, v, hv, ⟨v₀, hv₀⟩, hVt⟩ := h (pullback.fst p s y) hy.1
  -- the geometric fibres
  let Z := pullback p s
  let Z' := pullback (v ≫ p) s
  let π : Z ⟶ X := pullback.fst p s
  let π' : Z' ⟶ V := pullback.fst (v ≫ p) s
  let m : Z' ⟶ Z := pullback.lift (π' ≫ v) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hm₁ : m ≫ π = π' ≫ v := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p s = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : IsPullback m π' π v := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p s) (h₂₂ := p) (v₁₃ := s) ?_ hm₁ (IsPullback.of_hasPullback p s).flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (v ≫ p) s).flip
  have hme : Etale m := MorphismProperty.of_isPullback hsq.flip hv
  obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback hsq y v₀ hv₀.symm
  subst hy'
  have hmem : π' y' ∈ v ⁻¹' Y := by
    change v (π' y') ∈ Y
    rw [← Scheme.Hom.comp_apply, ← hm₁, Scheme.Hom.comp_apply]
    exact hy.1
  have hmax : IsMaximalPointOf (π' ⁻¹' (v ⁻¹' Y)) y' := by
    refine ⟨hmem, fun z hz hzy ↦ Scheme.eq_of_specializes_of_etale m hzy (hy.2 _ ?_ (hzy.map m.continuous))⟩
    change π (m z) ∈ Y
    rw [← Scheme.Hom.comp_apply, hm₁, Scheme.Hom.comp_apply]
    exact hz
  obtain ⟨hdom, hD⟩ := normalCrossingsLocalRingStatement p Y hY Ω s (m y') hy.1 hy.2
  obtain ⟨hdom', hD'⟩ := normalCrossingsLocalRingStatement (v ≫ p) _ (hY.comp_etale v) Ω s y' hmax.1 hmax.2
  let D := Z.presheaf.stalk (m y')
  let D' := Z'.presheaf.stalk y'
  let K' := FractionRing D'
  let _ : Algebra D D' := (m.stalkMap y').hom.toAlgebra
  have hloc : IsLocalHom (algebraMap D D') := inferInstanceAs (IsLocalHom (m.stalkMap y').hom)
  have hfl : Module.Flat D D' := Flat.stalkMap m y'
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hunr : Algebra.FormallyUnramified D D' := FormallyUnramified.stalkMap m y'
  have heft : Algebra.EssFiniteType D D' := LocallyOfFiniteType.stalkMap m y'
  have hmm : (maximalIdeal D).map (algebraMap D D') = maximalIdeal D' := Algebra.FormallyUnramified.map_maximalIdeal
  have hsep : Algebra.IsSeparable (ResidueField D) (ResidueField D') := inferInstance
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  have t₁ : IsScalarTower D D' K' := inferInstance
  have t₂ : IsScalarTower D K K' := .of_algebraMap_eq fun x ↦ (IsScalarTower.algebraMap_apply D D' K' x).trans (IsFractionRing.lift_algebraMap hinj x).symm
  -- the map from `Spec K'` to `V`
  let a : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let q : Spec (.of K') ⟶ V := Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Z'.fromSpecStalk y' ≫ π'
  have hq : q ≫ v = a ≫ κ ≫ U.ι := by
    have h₁ : a ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) = Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Spec.map (m.stalkMap y') := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext ?_)
      exact (IsScalarTower.algebraMap_eq D K K').symm.trans (IsScalarTower.algebraMap_eq D D' K')
    have h₂ : Spec.map (m.stalkMap y') ≫ Z.fromSpecStalk (m y') = Z'.fromSpecStalk y' ≫ m := Scheme.SpecMap_stalkMap_fromSpecStalk _
    rw [hκ, reassoc_of% h₁, reassoc_of% h₂, Category.assoc, Category.assoc, ← hm₁]
  have hr : Set.range q ⊆ Set.range (v ⁻¹ᵁ U).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change v (q w) ∈ U
    have h₁ : (q ≫ v) w = U.ι (κ (a w)) := by
      rw [hq]
      exact (Scheme.Hom.comp_apply a (κ ≫ U.ι) w).trans (Scheme.Hom.comp_apply κ U.ι (a w))
    rw [← Scheme.Hom.comp_apply, h₁]
    exact (κ (a w)).2
  let κ' : Spec (.of K') ⟶ (v ⁻¹ᵁ U : Scheme.{u}) := IsOpenImmersion.lift (v ⁻¹ᵁ U).ι q hr
  have hκ' : κ' ≫ (v ⁻¹ᵁ U).ι = q := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨L', _, _, _, _, _, hL', ⟨i'⟩⟩ := hVt Ω s y' hmax K' κ' hκ'
  -- the algebra of `A` over `K`
  obtain ⟨W, hW, ⟨eW⟩⟩ := exists_etaleYoneda_iso (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hA κ)
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso W
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  let i : ((etalePullback κ).obj A).obj ≅ yoneda.obj (etaleSpec K L) := (sheafToPresheaf _ _).mapIso (eW.symm ≪≫ (etaleYoneda _).mapIso j)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ⟨i⟩⟩
  refine IsTameAlgebra.of_baseChange (R' := D') (K' := K') hmm ?_
  -- over `K'`, the two algebras represent the same sheaf
  obtain ⟨j'⟩ := nonempty_etalePullback_etaleSpec_iso (K' := K') i
  have hc : κ' ≫ v ∣_ U = a ≫ κ := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, reassoc_of% hκ', hq]
  let e₁ : (etalePullback a).obj ((etalePullback κ).obj A) ≅ (etalePullback κ').obj ((etalePullback (v ∣_ U)).obj A) :=
    (Scheme.etalePullbackComp a κ).app A ≪≫ eqToIso (by rw [hc]) ≪≫ ((Scheme.etalePullbackComp κ' (v ∣_ U)).app A).symm
  exact isTameAlgebra_of_jointlyMono D' (n := 1) (A := fun _ ↦ (etalePullback κ').obj ((etalePullback (v ∣_ U)).obj A)) (θ := fun _ ↦ e₁.hom)
    (fun T f g hfg ↦ (cancel_mono e₁.hom).1 (hfg 0)) (fun _ ↦ ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hL', ⟨i'⟩⟩) j'

end SGA.SGA1.ExposeXIII
