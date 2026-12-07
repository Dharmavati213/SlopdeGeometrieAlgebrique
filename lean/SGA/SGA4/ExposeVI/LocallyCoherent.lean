/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.ObjectProperty.LimitsClosure
import StacksFrontier.CategoryTheory.Sites.Point.Topos
import StacksFrontier.CategoryTheory.Sites.Point.CriterionForExistenceOfPoints.DeligneCriterion
import SGA.SGA4.ExposeI.GeneratingFamilies
import SGA.SGA4.ExposeII.Sheaves
import SGA.SGA4.ExposeIV.Giraud
import SGA.SGA4.ExposeVI.Finiteness
import SGA.SGA4.ExposeVI.FiniteCoverings

/-!
# SGA 4, Exposé VI, 2.1, 2.3 and 9.0: locally coherent topoi and Deligne's theorem

SGA 2.3: a topos is locally coherent (or locally algebraic) if it has a generating full subcategory
of quasi-compact objects that is stable under fibre products. This is `IsLocallyAlgebraicTopos`. The
older definition `IsLocallyCoherentTopos` in `Finiteness.lean` asks for less: it only asks that
coherent objects generate (see the exercise SGA 2.17 b), c)).

* `exists_site_of_isLocallyAlgebraicTopos`: 2.1, (i) ⇒ (ii): such a topos is the topos of a small
  site with fibre products in which every covering has a finite subcovering.
* `hasEnoughPoints_of_isLocallyAlgebraicTopos`: 9.0 (Deligne): such a topos has enough points.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeVI

/-- VI.2.3: the topos of sheaves on `(C, J)` is locally coherent (or locally algebraic) if it has a
generating full subcategory of quasi-compact objects that is stable under fibre products. -/
def IsLocallyAlgebraicTopos {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) : Prop :=
  ∃ P : ObjectProperty (Sheaf J (Type w)), P.IsSeparating ∧
    (∀ X, P X → Sheaf.IsQuasiCompact X) ∧
    ∀ ⦃X Y Z : Sheaf J (Type w)⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)

/-- If a property is stable under fibre products, so is the property "isomorphic to an object with
the property". -/
theorem isClosedUnderLimitsOfShape_isoClosure {E : Type u} [Category.{v} E] [HasPullbacks E]
    (P : ObjectProperty E)
    (hP : ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)) :
    P.isoClosure.IsClosedUnderLimitsOfShape WalkingCospan := by
  refine ⟨?_⟩
  rintro T ⟨h⟩
  obtain ⟨X, hX, ⟨eX⟩⟩ := h.prop_diag_obj WalkingCospan.left
  obtain ⟨Y, hY, ⟨eY⟩⟩ := h.prop_diag_obj WalkingCospan.right
  obtain ⟨Z, hZ, ⟨eZ⟩⟩ := h.prop_diag_obj WalkingCospan.one
  let f : X ⟶ Z := eX.inv ≫ h.diag.map WalkingCospan.Hom.inl ≫ eZ.hom
  let g : Y ⟶ Z := eY.inv ≫ h.diag.map WalkingCospan.Hom.inr ≫ eZ.hom
  let e : h.diag ≅ cospan f g := diagramIsoCospan h.diag ≪≫
    cospanExt eX eY eZ (by simp [f]) (by simp [g])
  exact ⟨pullback f g, hP f g hX hY hZ,
    ⟨h.isLimit.conePointsIsoOfNatIso (limit.isLimit (cospan f g)) e⟩⟩

/-- In a category with a small generating family and fibre products, every generating family has a
small generating subfamily. (I.7.7.1) -/
theorem exists_small_isDetecting {E : Type u} [Category.{w} E] [HasPullbacks E]
    (P₀ : ObjectProperty E) [ObjectProperty.Small.{w} P₀] (hP₀ : P₀.IsDetecting)
    (P : ObjectProperty E) (hP : P.IsDetecting) :
    ∃ Q : ObjectProperty E, Q ≤ P ∧ ObjectProperty.Small.{w} Q ∧ Q.IsDetecting := by
  let φ : Subtype P → E ⥤ Type w := fun i => coyoneda.obj (op i.1)
  have hφ : JointlyReflectIsomorphisms φ := ⟨fun {X Y} f hf => hP f fun G hG t => by
    have hb := (isIso_iff_bijective _).1 (hf ⟨G, hG⟩)
    obtain ⟨s, hs⟩ := hb.surjective t
    exact ⟨s, hs, fun s' hs' => hb.injective (hs'.trans hs.symm)⟩⟩
  obtain ⟨J, hJ, hJ'⟩ := ExposeI.exists_small_conservative.{w} φ
    (ExposeI.DetectsMono.of_isDetecting hP₀) hφ
  refine ⟨fun X => ∃ i : J, i.1.1 = X, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact i.1.2
  · refine small_of_surjective (f := fun i : J => (⟨i.1.1, i, rfl⟩ :
      Subtype fun X => ∃ i : J, i.1.1 = X)) ?_
    rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · intro X Y f hf
    have : ∀ j : J, IsIso ((φ j.1).map f) := fun j => by
      rw [isIso_iff_bijective]
      refine ⟨fun a b hab => ?_, fun t => ?_⟩
      · obtain ⟨s, -, hs⟩ := hf _ ⟨j, rfl⟩ (a ≫ f)
        exact (hs a rfl).trans (hs b hab.symm).symm
      · obtain ⟨s, hs, -⟩ := hf _ ⟨j, rfl⟩ t
        exact ⟨s, hs⟩
    exact hJ'.isIso f

/-- A locally coherent topos has a small generating full subcategory of quasi-compact objects that
is stable under fibre products. -/
theorem exists_essentiallySmall_of_isLocallyAlgebraicTopos {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (hJ : IsLocallyAlgebraicTopos J) :
    ∃ Q : ObjectProperty (Sheaf J (Type w)), ObjectProperty.EssentiallySmall.{w} Q ∧
      Q.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderLimitsOfShape WalkingCospan ∧
      Q.IsSeparating ∧ ∀ X, Q X → Sheaf.IsQuasiCompact X := by
  obtain ⟨P, hsep, hqc, hpb⟩ := hJ
  have : Balanced (Sheaf J (Type w)) := ExposeII.sheaf_balanced J
  obtain ⟨ι, G, hG⟩ := ExposeIV.sheaf_exists_isSeparating J
  obtain ⟨Q₀, hQ₀P, hQ₀, hdet⟩ := exists_small_isDetecting (ObjectProperty.ofObj G)
    (hG.isDetecting) P hsep.isDetecting
  have := isClosedUnderLimitsOfShape_isoClosure P hpb
  have hle : Q₀.limitClosure WalkingCospan ≤ P.isoClosure :=
    ObjectProperty.limitsClosure_le (hQ₀P.trans P.le_isoClosure)
  refine ⟨Q₀.limitClosure WalkingCospan, inferInstance, inferInstance, inferInstance,
    hdet.isSeparating.of_le (Q₀.le_limitsClosure _), fun X hX => ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hle X hX
  exact isQuasiCompact_of_epi e.inv (hqc Y hY)

/-- VI.2.1, (i) ⇒ (ii): a locally coherent topos is the topos of sheaves on a small site with fibre
products, in which every covering sieve contains a finite covering family. -/
theorem exists_site_of_isLocallyAlgebraicTopos {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (hJ : IsLocallyAlgebraicTopos J) :
    ∃ (D : Type w) (_ : SmallCategory D) (K : GrothendieckTopology D), HasPullbacks D ∧
      (∀ ⦃X : D⦄ (S : Sieve X), S ∈ K X → ∃ (ι : Type) (_ : Finite ι) (Y : ι → D)
        (g : ∀ k, Y k ⟶ X), Sieve.ofArrows Y g ≤ S ∧ Sieve.ofArrows Y g ∈ K X) ∧
      Nonempty (Sheaf J (Type w) ≌ Sheaf K (Type w)) := by
  obtain ⟨Q, _, _, _, hsep, hqc⟩ := exists_essentiallySmall_of_isLocallyAlgebraicTopos hJ
  -- the small category of the chosen objects
  let D := SmallModel.{w} Q.FullSubcategory
  let F : D ⥤ Sheaf J (Type w) := (equivSmallModel.{w} Q.FullSubcategory).inverse ⋙ Q.ι
  have hF : Giraud.Generating F := fun X Y a b hab => hsep _ _ fun G hG t => by
    let d : D := (equivSmallModel.{w} Q.FullSubcategory).functor.obj ⟨G, hG⟩
    let e : F.obj d ≅ G := Q.ι.mapIso ((equivSmallModel.{w} Q.FullSubcategory).unitIso.symm.app _)
    have h := hab d (e.hom ≫ t)
    rw [Category.assoc, Category.assoc, cancel_epi] at h
    exact h
  have hE := ExposeIV.exactness_sheaf J
  have hcop := hE.hasCoproducts
  have hpb : HasPullbacks Q.FullSubcategory := inferInstance
  have hpbD : HasPullbacks D :=
    Adjunction.hasLimitsOfShape_of_equivalence (equivSmallModel.{w} Q.FullSubcategory).inverse
  have := Giraud.isEquivalence_sheafFunctor hE hF
  refine ⟨D, inferInstance, Giraud.topology hE hF, hpbD, fun X S hS => ?_,
    ⟨(Giraud.sheafFunctor hE hF).asEquivalence⟩⟩
  -- finitely many arrows of a covering sieve are enough, because `F X` is quasi-compact
  let I := Σ d : D, {f : d ⟶ X // S f}
  let A : I → Sheaf J (Type w) := fun i => F.obj i.1
  have hepi : Epi (Sigma.desc fun i : I => F.map i.2.1) :=
    (Giraud.epi_desc_iff A _).2 fun Y a b hab => hS a b fun d f hf => hab ⟨d, f, hf⟩
  have hqcX : Sheaf.IsQuasiCompact (F.obj X) :=
    hqc _ ((equivSmallModel.{w} Q.FullSubcategory).inverse.obj X).property
  obtain ⟨T, hT, hTs⟩ := hqcX I A (fun i => F.map i.2.1)
    ((Sheaf.isLocallySurjective_iff_epi _).2 hepi)
  have hepi' : Epi (Sigma.desc fun i : T => F.map i.1.2.1) :=
    (Sheaf.isLocallySurjective_iff_epi _).1 hTs
  have : Finite T := hT
  obtain ⟨n, ⟨eT⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨Fin n, inferInstance, fun k => (eT.symm k).1.1, fun k => (eT.symm k).1.2.1, ?_, ?_⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    exact (eT.symm k).1.2.2
  · intro Y a b hab
    refine (Giraud.epi_desc_iff (fun i : T => F.obj i.1.1) _).1 hepi' a b fun i => ?_
    have := hab (eT.symm (eT i)).1.2.1 (Sieve.ofArrows_mk _ _ (eT i))
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- A conservative family of points passes through an equivalence of topoi. -/
theorem hasEnoughPoints_of_equivalence {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : Sheaf J (Type w) ≌ Sheaf K (Type w)) (hK : GrothendieckTopology.HasEnoughPoints.{w} K) :
    GrothendieckTopology.HasEnoughPoints.{w} J := by
  obtain ⟨P, hP, hcons⟩ := hK.exists_objectProperty
  -- the point of the first topos made from a point of the second site
  let p (Φ : GrothendieckTopology.Point.{w} K) : PointOfTopos.{w, w, w} J :=
    { pushforward := Φ.pointOfTopos.pushforward ⋙ e.inverse
      inverseImage := e.functor ⋙ Φ.pointOfTopos.inverseImage
      adj := e.toAdjunction.comp Φ.pointOfTopos.adj
      preservesFiniteLimits :=
        have := Φ.pointOfTopos.preservesFiniteLimits
        comp_preservesFiniteLimits _ _ }
  choose Ψ hΨ using fun Φ => (p Φ).exists_sitePoint_fiber_eq
  have hiso (Φ : GrothendieckTopology.Point.{w} K) :
      Nonempty ((Ψ Φ).sheafFiber (A := Type w) ≅ e.functor ⋙ Φ.sheafFiber) := by
    have h : IsIso ((Ψ Φ).sheafFiberComparison (p Φ).inverseImage (eqToIso (hΨ Φ)).hom) :=
      PointOfTopos.isIso_sheafFiberComparison (p Φ) (Ψ Φ) (eqToIso (hΨ Φ))
    exact ⟨@asIso _ _ _ _ _ h⟩
  refine ⟨⟨fun Θ => ∃ Φ : Subtype P, Ψ Φ.1 = Θ, ?_, ⟨⟨fun {X Y} f hf => ?_⟩⟩⟩⟩
  · refine small_of_surjective (f := fun Φ : Subtype P => (⟨Ψ Φ.1, Φ, rfl⟩ :
      Subtype fun Θ => ∃ Φ : Subtype P, Ψ Φ.1 = Θ)) ?_
    rintro ⟨_, Φ, rfl⟩
    exact ⟨Φ, rfl⟩
  · have hg : IsIso (e.functor.map f) := by
      refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _
        hcons.jointlyReflectIsomorphisms_type _ _ _ fun Φ => ?_
      obtain ⟨i⟩ := hiso Φ.obj
      have hf' : IsIso ((Ψ Φ.obj).sheafFiber.map f) := hf ⟨Ψ Φ.obj, ⟨Φ.obj, Φ.property⟩, rfl⟩
      exact (NatIso.isIso_map_iff i f).1 hf'
    exact isIso_of_reflects_iso f e.functor

/-- VI.9.0 (Deligne): a locally coherent topos has enough points. -/
theorem hasEnoughPoints_of_isLocallyAlgebraicTopos {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (hJ : IsLocallyAlgebraicTopos J) :
    GrothendieckTopology.HasEnoughPoints.{w} J := by
  obtain ⟨D, _, K, _, hfin, ⟨e⟩⟩ := exists_site_of_isLocallyAlgebraicTopos hJ
  have : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  exact hasEnoughPoints_of_equivalence e
    (GrothendieckTopology.hasEnoughPoints_of_exists_finite_refinement K hfin)

end SGA.SGA4.ExposeVI
