/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.StrictLocalizationWeaklyEtale
import SGA.SGA1.ExposeXIII.RelativeAbhyankarMaximalFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.Characterization

/-!
# SGA 1, Exposé XIII, 2.1.1: tameness passes along weakly étale morphisms

Let `e : X' ⟶ X` be weakly étale, for instance étale, or a strict localization of `X`.

* `nonempty_iso_yoneda_etaleSpec_iff`: the inverse image on `Spec K` of the sheaf represented by `V` is
  represented by `Spec L` if and only if `Spec L` is the fibre product of `V` and `Spec K`.
* `IsTamelyRamifiedSheafAt.of_weaklyEtale`: if the sheaf represented by `V` is tamely ramified along `Y`
  at a geometric point of `S`, then the inverse image of `V` on `X'` is tamely ramified along `e⁻¹(Y)`.
  The local rings of the geometric fibre at the maximal points of `Y_s̄` have to be discrete valuation
  rings, as for a divisor with normal crossings.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Yoneda

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image on `Spec K` of the sheaf represented by `V` is represented by `Spec L` if and only
if `Spec L` is the fibre product of `V` and `Spec K`. -/
theorem nonempty_iso_yoneda_etaleSpec_iff {U : Scheme.{u}} (V : U.Etale) (K L : Type u) [Field K]
    [CommRing L] [Algebra K L] [Algebra.Etale K L] (κ : Spec (.of K) ⟶ U) :
    Nonempty (((Scheme.etalePullback κ).obj ((Scheme.etaleYoneda U).obj V)).obj ≅
        yoneda.obj (etaleSpec K L)) ↔
      ∃ g : Spec (.of L) ⟶ V.left, IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        V.hom κ := by
  constructor
  · rintro ⟨φ⟩
    let i₁ : etaleSpec K L ≅ (Scheme.Etale.pullback κ).obj V :=
      Yoneda.fullyFaithful.preimageIso (φ.symm ≪≫
        (sheafToPresheaf _ _).mapIso (Scheme.etalePullbackYonedaIso κ V))
    let i₁' : Spec (.of L) ≅ pullback V.hom κ :=
      (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso i₁
    have hi₁ : i₁'.hom ≫ pullback.snd V.hom κ = Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
      Over.w ((MorphismProperty.Over.forget _ _ _).map i₁.hom)
    exact ⟨i₁'.hom ≫ pullback.fst V.hom κ, (IsPullback.of_hasPullback V.hom κ).of_iso i₁'.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← hi₁]) (by simp) (by simp)⟩
  · rintro ⟨g, hg⟩
    have he : hg.isoPullback.hom ≫ pullback.snd V.hom κ =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := hg.isoPullback_hom_snd
    let i₁ : etaleSpec K L ≅ (Scheme.Etale.pullback κ).obj V :=
      MorphismProperty.Over.isoMk hg.isoPullback he
    exact ⟨((sheafToPresheaf _ _).mapIso (Scheme.etalePullbackYonedaIso κ V)) ≪≫
      yoneda.mapIso i₁.symm⟩

end Yoneda

section WeaklyEtale

variable {X X' S : Scheme.{u}} (p : X ⟶ S) (e : X' ⟶ X) [WeaklyEtale e] {Y : Set X} {U : X.Opens}
  {Y' : Set X'} {U' : X'.Opens}

/-- **Tameness passes along a weakly étale morphism `X' ⟶ X`.** -/
theorem IsTamelyRamifiedSheafAt.of_weaklyEtale (hY' : Y' = e ⁻¹' Y) (c : (U' : Scheme.{u}) ⟶ U)
    (hc : c ≫ U.ι = U'.ι ≫ e) (V : (U : Scheme.{u}).Etale) (V' : (U' : Scheme.{u}).Etale)
    {v : V'.left ⟶ V.left} (hv : IsPullback v V'.hom V.hom c) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {s : Spec (.of Ω) ⟶ S}
    (hdvr : ∀ y : ↥(pullback p s), IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
      ∃ _ : IsDomain ((pullback p s).presheaf.stalk y),
        IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    (hV : IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj V) Ω s) :
    IsTamelyRamifiedSheafAt (e ≫ p) Y' U' ((Scheme.etaleYoneda _).obj V') Ω s := by
  intro y' hy' K' _ _ _ κ' hκ'
  let Z := pullback p s
  let Z' := pullback (e ≫ p) s
  let π : Z ⟶ X := pullback.fst p s
  let π' : Z' ⟶ X' := pullback.fst (e ≫ p) s
  let m : Z' ⟶ Z := pullback.lift (π' ≫ e) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)
  have hm₁ : m ≫ π = π' ≫ e := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p s = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : IsPullback m π' π e := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p s) (h₂₂ := p) (v₁₃ := s) ?_ hm₁
      (IsPullback.of_hasPullback p s).flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (e ≫ p) s).flip
  have hmw : WeaklyEtale m := MorphismProperty.of_isPullback (P := @WeaklyEtale) hsq.flip inferInstance
  -- the image `y` of `y'` is a maximal point
  let y : Z := m y'
  have hmem (z' : Z') : m z' ∈ π ⁻¹' Y ↔ z' ∈ π' ⁻¹' Y' := by
    rw [hY', Set.mem_preimage, ← Scheme.Hom.comp_apply, hm₁]
    rfl
  have hy : IsMaximalPointOf (π ⁻¹' Y) y := by
    refine ⟨(hmem y').mpr hy'.1, fun z hz hzy ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := Flat.generalizingMap m hzy
    rw [hy'.2 z' ((hmem z').mp hz) hz']
  obtain ⟨hdom, hD⟩ := hdvr y hy
  let D := Z.presheaf.stalk y
  let D' := Z'.presheaf.stalk y'
  let _ : Algebra D D' := (m.stalkMap y').hom.toAlgebra
  have hloc : IsLocalHom (algebraMap D D') := inferInstanceAs (IsLocalHom (m.stalkMap y').hom)
  have hwe : Algebra.WeaklyEtale D D' :=
    (weaklyEtale_specMap_iff (m.stalkMap y')).mp (weaklyEtale_SpecMap_stalkMap m y')
  obtain ⟨hdom', hD', -⟩ := Algebra.WeaklyEtale.exists_isDiscreteValuationRing (C := D) (D := D')
  -- fraction fields
  let K := FractionRing D
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  let _ : Algebra D K' := ((algebraMap D' K').comp (algebraMap D D')).toAlgebra
  have t₁ : IsScalarTower D D' K' := .of_algebraMap_eq fun _ ↦ rfl
  have t₂ : IsScalarTower D K K' :=
    .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm
  let a : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let j : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ Z.fromSpecStalk y ≫ π
  have haj : a ≫ j = (κ' ≫ c) ≫ U.ι := by
    have h₁ : a ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) =
        Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Spec.map (m.stalkMap y') := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext ?_)
      exact (IsScalarTower.algebraMap_eq D K K').symm
    have h₂ : Spec.map (m.stalkMap y') ≫ Z.fromSpecStalk y = Z'.fromSpecStalk y' ≫ m :=
      Scheme.SpecMap_stalkMap_fromSpecStalk _
    calc a ≫ j = (a ≫ Spec.map (CommRingCat.ofHom (algebraMap D K))) ≫ Z.fromSpecStalk y ≫ π :=
          (Category.assoc _ _ _).symm
      _ = Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫
          (Spec.map (m.stalkMap y') ≫ Z.fromSpecStalk y) ≫ π := by
          rw [h₁, Category.assoc, Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Z'.fromSpecStalk y' ≫ π') ≫ e := by
          rw [h₂, Category.assoc, Category.assoc, Category.assoc, hm₁]
      _ = (κ' ≫ U'.ι) ≫ e := by rw [hκ']
      _ = (κ' ≫ c) ≫ U.ι := by rw [Category.assoc, Category.assoc, hc]
  have hrange : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : x = a (closedPoint K') := Subsingleton.elim _ _
    rw [hx]
    change (a ≫ j) (closedPoint K') ∈ _
    rw [haj]
    exact ⟨(κ' ≫ c) (closedPoint K'), rfl⟩
  let κ : Spec (.of K) ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι j hrange
  have hκ : κ ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  have haκ : a ≫ κ = κ' ≫ c := by
    rw [← cancel_mono U.ι, Category.assoc, hκ, haj]
  obtain ⟨L, _, _, _, _, _, hLt, hL⟩ := hV y hy K κ hκ
  obtain ⟨g, hg⟩ := (nonempty_iso_yoneda_etaleSpec_iff V K L κ).mp hL
  -- the base change to `K'`
  let L' := K' ⊗[K] L
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsTameAlgebra.baseChange (R' := D') (K' := K') hLt,
    (nonempty_iso_yoneda_etaleSpec_iff V' K' L' κ').mpr ?_⟩
  have h₁ := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct K K' L)).flip.paste_horiz hg
  have h₂ : IsPullback (Spec.map (CommRingCat.ofHom (S := K' ⊗[K] L)
        Algebra.TensorProduct.includeRight.toRingHom) ≫ g)
      (Spec.map (CommRingCat.ofHom (algebraMap K' L'))) V.hom (κ' ≫ c) := by
    rw [← haκ]
    exact h₁
  let g' : Spec (.of L') ⟶ V'.left := hv.lift _ (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ κ')
    (by rw [h₂.w, Category.assoc])
  have hg'₁ : g' ≫ v = _ := hv.lift_fst _ _ _
  have hg'₂ : g' ≫ V'.hom = _ := hv.lift_snd _ _ _
  refine ⟨g', IsPullback.of_right (h₁₂ := v) (h₂₂ := c) (v₁₃ := V.hom) ?_ hg'₂ hv⟩
  rw [hg'₁]
  exact h₂

end WeaklyEtale

end SGA.SGA1.ExposeXIII
