/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.InducedCategory
import SGA.Foundations.Topos.GiraudSite
import SGA.Foundations.Topos.GiraudEquivalence
import SGA.SGA4.ExposeII.SheafColimits
import SGA.SGA4.ExposeII.LeftExactLocalizations
import SGA.SGA4.ExposeIV.Topoi

/-!
# SGA 4, Exposé IV, 1.2 and 1.2.1: Giraud's theorem

A category is a topos if and only if it has finite limits, small sums that are disjoint and
universal, universally effective equivalence relations, and a small generating family.

* `giraudStatement`: 1.2, (i) ⇔ (ii).
* `isGrothendieckTopos_iff_exists_localization`: 1.2, (i) ⇔ (iv).
* `isEquivalence_sheafFunctor_of_isGrothendieckTopos`: 1.2.1, "if".
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- The sheaves of sets on a small site satisfy Giraud's exactness conditions. -/
theorem exactness_sheaf {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) :
    Giraud.Exactness.{w} (Sheaf J (Type w)) where
  hasFiniteLimits := inferInstance
  hasCoproducts := (sheaf_hasFiniteLimits_hasCoproducts J).2
  disjoint X := ExposeII.sheaf_coproductDisjoint J X
  universal _ _ hc := ExposeII.sheaf_isUniversalColimit J hc
  effective _ _ p₁ p₂ _ := ExposeII.sheaf_isUniversallyEffectiveEquivalenceRelation J p₁ p₂

/-- A topos satisfies Giraud's exactness conditions. -/
theorem exactness_of_isGrothendieckTopos {E : Type u} [Category.{v} E]
    (hE : IsGrothendieckTopos.{w} E) : Giraud.Exactness.{w} E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE
  exact (exactness_sheaf J).of_equivalence e

/-- Giraud's exactness conditions, read from `GiraudConditions`. -/
theorem exactness_of_giraudConditions {E : Type u} [Category.{w} E] (h : GiraudConditions E) :
    Giraud.Exactness.{w} E where
  hasFiniteLimits := h.hasFiniteLimits
  hasCoproducts := h.hasCoproducts
  disjoint X := (h.coproductsDisjoint _).coproductDisjoint X
  universal X c hc := h.coproductsUniversal _ X c hc
  effective _ _ p₁ p₂ hp := h.equivalenceRelationsUniversallyEffective p₁ p₂ hp

/-- IV.1.2, (ii) ⇒ (i) (Giraud). -/
theorem isGrothendieckTopos_of_giraudConditions {E : Type u} [Category.{w} E]
    (h : GiraudConditions E) : IsGrothendieckTopos.{w} E := by
  obtain ⟨ι, G, hG⟩ := h.exists_isSeparating
  let F : InducedCategory E G ⥤ E := inducedFunctor G
  have hF : Giraud.Generating F := fun X Y a b hab => hG a b fun Z hZ t => by
    obtain ⟨i⟩ := hZ
    exact hab i t
  let hE := exactness_of_giraudConditions h
  have := Giraud.isEquivalence_sheafFunctor hE hF
  exact ⟨InducedCategory E G, inferInstance, Giraud.topology hE hF,
    ⟨(Giraud.sheafFunctor hE hF).asEquivalence⟩⟩

/-- IV.1.2, (i) ⇒ (ii). -/
theorem giraudConditions_of_isGrothendieckTopos {E : Type u} [Category.{w} E]
    (hE : IsGrothendieckTopos.{w} E) : GiraudConditions E := by
  have h := exactness_of_isGrothendieckTopos hE
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE
  refine ⟨h.hasFiniteLimits, h.hasCoproducts, fun ι => ⟨fun X => h.disjoint X⟩,
    fun _ X c hc => h.universal X c hc, fun _ _ p₁ p₂ hp => h.effective p₁ p₂ hp, ?_⟩
  obtain ⟨ι, G, hG⟩ := sheaf_exists_isSeparating J
  refine ⟨ι, fun i => e.inverse.obj (G i), fun X Y a b hab => e.functor.map_injective ?_⟩
  refine hG _ _ fun Z hZ t => ?_
  obtain ⟨i⟩ := hZ
  let adj := e.symm.toAdjunction
  have h := hab _ ⟨i⟩ ((adj.homEquiv _ _).symm t)
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm] at h
  exact (adj.homEquiv _ _).symm.injective h

/-- IV.1.2, (i) ⇔ (ii) (Giraud's theorem). -/
theorem giraudStatement : GiraudStatement.{w, u} := fun _ _ =>
  ⟨giraudConditions_of_isGrothendieckTopos, isGrothendieckTopos_of_giraudConditions⟩

/-- IV.1.2, (i) ⇔ (iv): `E` is a topos if and only if, for some small category `C`, there is a fully
faithful functor from `E` to the presheaves of sets on `C` that has a left exact left adjoint. -/
theorem isGrothendieckTopos_iff_exists_localization (E : Type u) [Category.{v} E] :
    IsGrothendieckTopos.{w} E ↔ ∃ (C : Type w) (_ : SmallCategory C) (i : E ⥤ Cᵒᵖ ⥤ Type w)
      (a : (Cᵒᵖ ⥤ Type w) ⥤ E) (_ : a ⊣ i), i.Full ∧ i.Faithful ∧ PreservesFiniteLimits a := by
  constructor
  · rintro ⟨C, _, J, ⟨e⟩⟩
    exact ⟨C, inferInstance, e.functor ⋙ sheafToPresheaf J (Type w),
      presheafToSheaf J (Type w) ⋙ e.inverse,
      (sheafificationAdjunction J (Type w)).comp e.symm.toAdjunction, inferInstance, inferInstance,
      comp_preservesFiniteLimits _ _⟩
  · rintro ⟨C, _, i, a, adj, _, _, _⟩
    let J := LeftExactLocalization.topology adj
    let F : E ⥤ Sheaf J (Type w) := ObjectProperty.lift _ i fun X =>
      (LeftExactLocalization.isSheaf_iff_essImage adj _).2 (i.obj_mem_essImage X)
    have h₁ : F.Faithful := ⟨fun {X Y a b} h => i.map_injective
      (congrArg (fun t => (sheafToPresheaf _ _).map t) h)⟩
    have h₂ : F.Full := ⟨fun {X Y} φ => by
      obtain ⟨a, ha⟩ := i.map_surjective φ.hom
      exact ⟨a, (sheafToPresheaf _ _).map_injective ha⟩⟩
    have h₃ : F.EssSurj := ⟨fun G => by
      obtain ⟨X, ⟨e⟩⟩ := (LeftExactLocalization.isSheaf_iff_essImage adj _).1 G.property
      exact ⟨X, ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso e⟩⟩⟩
    have : F.IsEquivalence := { }
    exact ⟨C, inferInstance, J, ⟨F.asEquivalence⟩⟩

/-- IV.1.2.1, "if": let `E` be a topos and `F : C ⥤ E` a fully faithful functor from a small
category, whose objects generate `E`. For the topology on `C` whose covering sieves are the jointly
epimorphic ones, the functor from `E` to the sheaves on `C` is an equivalence. (SGA has for `C` a
full subcategory of any size, with the topology induced by `E`; "only if" is not proved here.) -/
theorem isEquivalence_sheafFunctor_of_isGrothendieckTopos {E : Type u} [Category.{w} E]
    (hE : IsGrothendieckTopos.{w} E) {C : Type w} [SmallCategory C] (F : C ⥤ E) [F.Full]
    [F.Faithful] (hF : Giraud.Generating F) :
    (Giraud.sheafFunctor (exactness_of_isGrothendieckTopos hE) hF).IsEquivalence :=
  Giraud.isEquivalence_sheafFunctor _ hF

end SGA.SGA4.ExposeIV
