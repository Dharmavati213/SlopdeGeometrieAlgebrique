/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.PresheafToposPointsCriterion
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.SingleObj

/-!
# SGA 4, Exposé IV, 7.2.5: the points of a classifying topos

Let `G` be a group and `B_G` the topos of `G`-sets, the presheaves on the one-object category of
`G`. SGA's 7.2.5, for the punctual topos: every fibre functor on `B_G` is isomorphic to the functor
`ω` that forgets the action (`fibreFunctorIsoEvaluation`), and the endomorphisms of `ω` are the
elements of `G` (`endPointsEmbeddingEquiv`). So `Points(B_G)` is a connected groupoid with
fundamental group `G`, and every morphism of topoi `Ĉ → B_G` comes from a functor `C ⥤ BG`
(`isEquivalence_presheafMorphismFunctor_singleObj`, with 4.6.3).

Proof. A fibre functor `F` commutes with colimits, so it is determined by the `G`-set `F(G)`
(`Presheaf.uniqueExtensionAlongULiftYoneda`), and every element of `F(W)` comes from `F(G)`. It
commutes with finite limits, so its category of elements is cofiltered
(`Functor.isCofiltered_elements`): any two elements of `F(G)` come from one (the action is
transitive), and two arrows that agree on an element agree after composition (it is free). So `F(G)`
is a torsor, isomorphic to `G`.

The group is taken in `Type`.
-/

open CategoryTheory Limits Opposite
open MorphismOfTopoi (inverseImageFunctor fullyFaithfulInverseImageFunctor)

namespace SGA.SGA4.ExposeIV

variable {G : Type} [Group G]

variable (G) in
/-- The presheaf `G` on the one-object category of `G`, represented by its object. -/
noncomputable abbrev regularPresheaf : (SingleObj G)ᵒᵖ ⥤ Type :=
  uliftYoneda.{0}.obj (SingleObj.star G)

section FibreFunctor

variable (F : ((SingleObj G)ᵒᵖ ⥤ Type) ⥤ Type) [PreservesFiniteLimits F]
  [PreservesColimitsOfSize.{0, 0} F]

omit [PreservesFiniteLimits F] in
/-- Every element of `F(W)` comes from `F(G)` along a map `G ⟶ W`. -/
lemma exists_map_regularPresheaf (W : (SingleObj G)ᵒᵖ ⥤ Type) (w : F.obj W) :
    ∃ (c : regularPresheaf G ⟶ W) (u : F.obj (regularPresheaf G)), F.map c u = w := by
  have h := isColimitOfPreserves F (Presheaf.colimitOfRepresentable.{0} W)
  obtain ⟨j, u, hu⟩ := Types.jointly_surjective_of_isColimit h w
  exact ⟨(Presheaf.coconeOfRepresentable.{0} W).ι.app j, u, hu⟩

lemma eq_uliftYoneda_map_preimage (c : regularPresheaf G ⟶ regularPresheaf G) :
    c = uliftYoneda.map ((ULiftYoneda.fullyFaithful (SingleObj G)).preimage c) :=
  ((ULiftYoneda.fullyFaithful (SingleObj G)).map_preimage c).symm

/-- The operations of `G` on `F(G)` are transitive. -/
lemma exists_map_uliftYoneda_eq (s t : F.obj (regularPresheaf G)) :
    ∃ g : SingleObj.star G ⟶ SingleObj.star G, F.map (uliftYoneda.map g) s = t := by
  have := Functor.isCofiltered_elements F
  obtain ⟨W, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs (C := F.Elements)
    (F.elementsMk (regularPresheaf G) s) (F.elementsMk (regularPresheaf G) t)
  obtain ⟨c, u, hu⟩ := exists_map_regularPresheaf F W.1 W.2
  let k₁ := (ULiftYoneda.fullyFaithful (SingleObj G)).preimage (c ≫ a.1)
  let k₂ := (ULiftYoneda.fullyFaithful (SingleObj G)).preimage (c ≫ b.1)
  have hs : F.map (uliftYoneda.map k₁) u = s := by
    rw [← eq_uliftYoneda_map_preimage, Functor.map_comp_apply, hu, a.2]
  have ht : F.map (uliftYoneda.map k₂) u = t := by
    rw [← eq_uliftYoneda_map_preimage, Functor.map_comp_apply, hu, b.2]
  refine ⟨inv k₁ ≫ k₂, ?_⟩
  rw [← hs, ← Functor.map_comp_apply, ← Functor.map_comp, IsIso.hom_inv_id_assoc, ht]

/-- The operations of `G` on `F(G)` are free. -/
lemma eq_of_map_uliftYoneda_eq (u : F.obj (regularPresheaf G))
    (g h : SingleObj.star G ⟶ SingleObj.star G)
    (hgh : F.map (uliftYoneda.map g) u = F.map (uliftYoneda.map h) u) : g = h := by
  have := Functor.isCofiltered_elements F
  let X₀ := F.elementsMk (regularPresheaf G) u
  let X₁ := F.elementsMk (regularPresheaf G) (F.map (uliftYoneda.map g) u)
  let a : X₀ ⟶ X₁ := ⟨uliftYoneda.map g, rfl⟩
  let b : X₀ ⟶ X₁ := ⟨uliftYoneda.map h, hgh.symm⟩
  obtain ⟨W, c, hc⟩ := IsCofilteredOrEmpty.cone_maps (C := F.Elements) a b
  obtain ⟨d, v, -⟩ := exists_map_regularPresheaf F W.1 W.2
  have h1 : (d ≫ c.1) ≫ uliftYoneda.map g = (d ≫ c.1) ≫ uliftYoneda.map h := by
    have := congrArg Subtype.val hc
    simp only [CategoryOfElements.comp_val] at this
    rw [Category.assoc, Category.assoc]
    exact congrArg (d ≫ ·) this
  let k := (ULiftYoneda.fullyFaithful (SingleObj G)).preimage (d ≫ c.1)
  rw [eq_uliftYoneda_map_preimage (d ≫ c.1), ← Functor.map_comp, ← Functor.map_comp] at h1
  exact (cancel_epi k).1 ((ULiftYoneda.fullyFaithful (SingleObj G)).map_injective h1)


/-- `F(G)` is not empty. -/
lemma nonempty_obj_regularPresheaf : Nonempty (F.obj (regularPresheaf G)) := by
  have := Functor.isCofiltered_elements F
  obtain ⟨W⟩ := IsCofiltered.nonempty (C := F.Elements)
  obtain ⟨-, u, -⟩ := exists_map_regularPresheaf F W.1 W.2
  exact ⟨u⟩

/-- `F(G)` is a torsor: `g ↦ g u₀` identifies the representable functor with `F` on
representables. -/
noncomputable def uliftYonedaCompFibreFunctorIso (u₀ : F.obj (regularPresheaf G)) :
    uliftYoneda.{0} ⋙ (evaluation (SingleObj G)ᵒᵖ Type).obj (op (SingleObj.star G)) ≅
      uliftYoneda.{0} ⋙ F :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso (Equiv.ofBijective
      (fun g : ULift.{0} (SingleObj.star G ⟶ X) ↦ F.map (uliftYoneda.map g.down) u₀) (by
        cases X
        refine ⟨fun g h hgh ↦ ULift.ext _ _ (eq_of_map_uliftYoneda_eq F u₀ _ _ hgh), fun t ↦ ?_⟩
        obtain ⟨g, hg⟩ := exists_map_uliftYoneda_eq F u₀ t
        exact ⟨⟨g⟩, hg⟩))) fun {X X'} f ↦ by
    ext g
    change F.map (uliftYoneda.map (g.down ≫ f)) u₀ =
      F.map (uliftYoneda.map f) (F.map (uliftYoneda.map g.down) u₀)
    rw [Functor.map_comp, Functor.map_comp_apply]

/-- **IV 7.2.5**: a fibre functor on `B_G` is isomorphic to the functor that forgets the action. -/
noncomputable def fibreFunctorIsoEvaluation :
    F ≅ (evaluation (SingleObj G)ᵒᵖ Type).obj (op (SingleObj.star G)) :=
  let u₀ := (nonempty_obj_regularPresheaf F).some
  Presheaf.uniqueExtensionAlongULiftYoneda F (uliftYonedaCompFibreFunctorIso F u₀) ≪≫
    (Presheaf.uniqueExtensionAlongULiftYoneda
      ((evaluation (SingleObj G)ᵒᵖ Type).obj (op (SingleObj.star G))) (Iso.refl _)).symm

end FibreFunctor

/-- **IV 7.2.5**: every point of the classifying topos `B_G` is isomorphic to the point
`i(*)` given by the forgetful functor. -/
instance : (pointsEmbedding (SingleObj G)).EssSurj where
  mem_essImage p := by
    have := p.preservesFiniteLimits
    have := p.adj.leftAdjoint_preservesColimits
    exact ⟨SingleObj.star G, ⟨((fullyFaithfulInverseImageFunctor _ _).preimageIso
      (X := op p) (Y := op ((pointsEmbedding (SingleObj G)).obj (SingleObj.star G)))
      (fibreFunctorIsoEvaluation p.inverseImage ≪≫ (pointsEmbeddingInverseImageIso _).symm)).unop⟩⟩

/-- **IV 7.2.5**: for a group `G`, the morphisms of topoi `Ĉ → B_G` are the functors `C ⥤ BG`:
`Hom(C, BG) ⥤ Homtop(Ĉ, B_G)` (4.6.2.1) is an equivalence. -/
theorem isEquivalence_presheafMorphismFunctor_singleObj {C : Type} [SmallCategory C] :
    (presheafMorphismFunctor (C := C) (C' := SingleObj G)).IsEquivalence :=
  isEquivalence_presheafMorphismFunctor_iff.2 (Or.inr inferInstance)

/-- **IV 7.2.5**: the endomorphisms of the forgetful fibre functor `ω` of `B_G` are the elements of
`G`. -/
noncomputable def endPointsEmbeddingEquiv :
    ((pointsEmbedding (SingleObj G)).obj (SingleObj.star G) ⟶
      (pointsEmbedding (SingleObj G)).obj (SingleObj.star G)) ≃ G :=
  (fullyFaithfulPointsEmbedding (SingleObj G)).homEquiv.symm

end SGA.SGA4.ExposeIV
