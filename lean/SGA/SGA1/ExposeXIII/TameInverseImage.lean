/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameOnOpen

/-!
# SGA 1, Exposé XIII, 2.1.5: inverse images of tamely ramified sheaves

Let `X' ⟶ X` be a map over `S' ⟶ S` which is flat on geometric fibres, for instance a change of base, or a change of base followed by
an étale map. The inverse image of a tamely ramified sheaf of sets is tamely ramified (`IsTamelyRamifiedSheaf.of_flat`,
`IsTameOn.of_flat`, `IsTameOn.of_isPullback_of_etale`). The sheaf is arbitrary; it need not be locally constant.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)
open scoped TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- The inverse image, along an extension of fields, of the sheaf represented by `Spec L`. -/
lemma nonempty_etalePullback_etaleSpec_iso {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    {A : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} {L : Type u} [CommRing L] [Algebra K L] [Algebra.Etale K L]
    (i : A.obj ≅ yoneda.obj (etaleSpec K L)) :
    Nonempty (((etalePullback (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj A).obj ≅ yoneda.obj (etaleSpec K' (K' ⊗[K] L))) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let i' : A ≅ (etaleYoneda _).obj (etaleSpec K L) := ObjectProperty.isoMk _ i
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K K' L)
  let i₂ : (Scheme.Etale.pullback a).obj (etaleSpec K L) ≅ etaleSpec K' (K' ⊗[K] L) :=
    (MorphismProperty.Over.isoMk hsq.flip.isoPullback hsq.flip.isoPullback_hom_snd).symm
  exact ⟨(sheafToPresheaf _ _).mapIso ((etalePullback a).mapIso i' ≪≫ Scheme.etalePullbackYonedaIso _ _) ≪≫ yoneda.mapIso i₂⟩

section Flat

variable {X X' S S' : Scheme.{u}} {p : X ⟶ S} {p' : X' ⟶ S'} {Y : Set X} {U : X.Opens} {Y' : Set X'} {U' : X'.Opens}

/-- XIII 2.1.5: the inverse image of a tame sheaf is tame, for a map `X' ⟶ X` over `S' ⟶ S` which is flat on geometric fibres.
The local rings at the maximal points of the divisors must be discrete valuation rings. -/
theorem IsTamelyRamifiedSheaf.of_flat
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    (hdvr' : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S') (y : ↥(pullback p' s)),
      IsMaximalPointOf ((pullback.fst p' s) ⁻¹' Y') y →
        ∃ _ : IsDomain ((pullback p' s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p' s).presheaf.stalk y))
    {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hA : IsTamelyRamifiedSheaf p Y U A) {g : X' ⟶ X} {t : S' ⟶ S}
    (w : g ≫ p = p' ≫ t)
    (hflat : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S'), Flat (changeOfBaseFibreMap g t w s)) (hY' : Y' = g ⁻¹' Y)
    (c : (U' : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U'.ι ≫ g) : IsTamelyRamifiedSheaf p' Y' U' ((etalePullback c).obj A) := by
  intro Ω _ _ s y' hy' K' _ _ _ κ' hκ'
  have := hflat Ω s
  let m := changeOfBaseFibreMap g t w s
  have hm : m ≫ pullback.fst p (s ≫ t) = pullback.fst p' s ≫ g := pullback.lift_fst _ _ _
  have hmax := isMaximalPointOf_preimage_of_flat m hm hY' hy'
  obtain ⟨hdom, hD⟩ := hdvr Ω (s ≫ t) (m y') hmax
  obtain ⟨hdom', hD'⟩ := hdvr' Ω s y' hy'
  let D := (pullback p (s ≫ t)).presheaf.stalk (m y')
  let D' := (pullback p' s).presheaf.stalk y'
  let K := FractionRing D
  obtain ⟨κ, a, hκ, ha⟩ := exists_generic_comp m hm c hc K K' κ' hκ'
  obtain ⟨L, _, _, _, _, _, hL, ⟨i⟩⟩ := hA Ω (s ≫ t) (m y') hmax K κ hκ
  -- the rings
  let _ : Algebra D D' := (m.stalkMap y').hom.toAlgebra
  have hloc : IsLocalHom (algebraMap D D') := inferInstanceAs (IsLocalHom (m.stalkMap y').hom)
  have hfl : Module.Flat D D' := Flat.stalkMap m y'
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  let _ : Algebra D K' := ((algebraMap D' K').comp (algebraMap D D')).toAlgebra
  have t₁ : IsScalarTower D D' K' := .of_algebraMap_eq fun _ ↦ rfl
  have t₂ : IsScalarTower D K K' := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hinj x).symm
  -- the map between the spectra of the fields
  let a₁ : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  have ha₁ : a₁ ≫ κ = κ' ≫ c := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hc, hκ, reassoc_of% hκ', ← hm]
    have h₁ : a₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) =
        Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Spec.map (m.stalkMap y') := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext ?_)
      exact (IsScalarTower.algebraMap_eq D K K').symm
    have h₂ : Spec.map (m.stalkMap y') ≫ (pullback p (s ≫ t)).fromSpecStalk (m y') = (pullback p' s).fromSpecStalk y' ≫ m :=
      Scheme.SpecMap_stalkMap_fromSpecStalk _
    rw [← reassoc_of% h₂, ← reassoc_of% h₁]
  obtain ⟨j⟩ := nonempty_etalePullback_etaleSpec_iso (K' := K') i
  exact ⟨K' ⊗[K] L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsTameAlgebra.baseChange (R' := D') (K' := K') hL, ⟨(sheafToPresheaf _ _).mapIso (etalePullbackSquareIso ha₁.symm A) ≪≫ j⟩⟩

end Flat

section On

variable {X X' S S' U U' : Scheme.{u}} {p : X ⟶ S} {p' : X' ⟶ S'} {Y : Set X} {Y' : Set X'} {i : U ⟶ X} [IsOpenImmersion i]
  {i' : U' ⟶ X'} [IsOpenImmersion i']

/-- XIII 2.1.5, for open immersions `U ⟶ X` and `U' ⟶ X'`. -/
theorem IsTameOn.of_flat (hY : IsNormalCrossingsSupport p Y) (hY₁ : IsNormalCrossingsSupport p' Y')
    {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsTameOn p Y i A) {g : X' ⟶ X} {t : S' ⟶ S}
    (w : g ≫ p = p' ≫ t)
    (hflat : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S'), Flat (changeOfBaseFibreMap g t w s)) (hY' : Y' = g ⁻¹' Y)
    (c : U' ⟶ U) (hc : c ≫ i = i' ≫ g) : IsTameOn p' Y' i' ((etalePullback c).obj A) := by
  let c' : (i'.opensRange : Scheme.{u}) ⟶ (i.opensRange : Scheme.{u}) := i'.isoOpensRange.inv ≫ c ≫ i.isoOpensRange.hom
  have hc' : c' ≫ i.opensRange.ι = i'.opensRange.ι ≫ g := by
    have h₁ : i.isoOpensRange.hom ≫ i.opensRange.ι = i := by simp
    have h₂ : i'.isoOpensRange.inv ≫ i' = i'.opensRange.ι := by simp
    calc c' ≫ i.opensRange.ι = i'.isoOpensRange.inv ≫ c ≫ i.isoOpensRange.hom ≫ i.opensRange.ι := by
          simp only [c', Category.assoc]
      _ = i'.isoOpensRange.inv ≫ i' ≫ g := by rw [h₁, hc]
      _ = _ := by rw [← Category.assoc, h₂]
  have h₃ := IsTamelyRamifiedSheaf.of_flat (fun Ω _ _ s y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2)
    (fun Ω _ _ s y hy ↦ normalCrossingsLocalRingStatement p' Y' hY₁ Ω s y hy.1 hy.2) hA w hflat hY' c' hc'
  refine h₃.of_iso (etalePullbackSquareIso ?_ A)
  simp only [c', Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- XIII 2.1.5: let `X'` be étale over the change of base `X ×_S S'`. The inverse image of a tame sheaf is tame. -/
theorem IsTameOn.of_isPullback_of_etale (hY : IsNormalCrossingsSupport p Y) {A : Sheaf U.smallEtaleTopology (Type u)}
    (hA : IsTameOn p Y i A) {X₁ : Scheme.{u}} {g₁ : X₁ ⟶ X} {p₁ : X₁ ⟶ S'} {t : S' ⟶ S} (hsq : IsPullback g₁ p₁ p t) (e : X' ⟶ X₁)
    [Etale e] (c : U' ⟶ U) (hc : c ≫ i = i' ≫ e ≫ g₁) :
    IsTameOn (e ≫ p₁) (e ⁻¹' (g₁ ⁻¹' Y)) i' ((etalePullback c).obj A) := by
  have w : (e ≫ g₁) ≫ p = (e ≫ p₁) ≫ t := by rw [Category.assoc, hsq.w, Category.assoc]
  refine hA.of_flat hY ((hY.of_isPullback hsq).comp_etale e) w (fun Ω _ _ s ↦ flat_changeOfBaseFibreMap hsq e w s) ?_ c hc
  ext x
  change g₁ (e x) ∈ Y ↔ (e ≫ g₁) x ∈ Y
  rw [Scheme.Hom.comp_apply]

/-- For an open subset, the two definitions of tameness agree. -/
lemma isTameOn_ι_iff {U : X.Opens} (hY : IsNormalCrossingsSupport p Y) {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} :
    IsTameOn p Y U.ι A ↔ IsTamelyRamifiedSheaf p Y U A := by
  have hflat (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (p' : X ⟶ S) (hp' : p' = 𝟙 X ≫ p)
      (w : 𝟙 X ≫ p = p' ≫ 𝟙 S) : Flat (changeOfBaseFibreMap (p := p) (p' := p') (𝟙 X) (𝟙 S) w s) := by
    subst hp'
    exact flat_changeOfBaseFibreMap (p := p) (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) p p (𝟙 S)) (𝟙 X) _ s
  have hdvr := fun (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s))
    (hy : IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y) ↦ normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2
  constructor
  · intro h
    have h₁ := IsTamelyRamifiedSheaf.of_flat hdvr hdvr h (by simp) (fun Ω _ _ s ↦ hflat Ω s p (Category.id_comp p).symm _) (Y' := Y) (by ext; rfl) U.ι.isoOpensRange.hom (U' := U) (by simp)
    exact h₁.of_iso ((Scheme.etalePullbackComp _ _).app A ≪≫ eqToIso (by rw [Iso.hom_inv_id]) ≪≫ (etalePullbackIdIso A))
  · intro h
    exact IsTamelyRamifiedSheaf.of_flat hdvr hdvr h (by simp) (fun Ω _ _ s ↦ hflat Ω s p (Category.id_comp p).symm _) (Y' := Y) (by ext; rfl) U.ι.isoOpensRange.inv (by simp)

end On

end SGA.SGA1.ExposeXIII
