/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechPullback
import StacksFrontier.CategoryTheory.Abelian.ExtMapFunctorial

/-!
# Cohomology along closed embeddings, and composition of pulled-back classes

For a continuous map `f : X ⟶ Y`, an abelian sheaf `F` on `Y`, `G` on `X` and `g : f⁻¹ F ⟶ G`,
`TopCat.Sheaf.globalCohomologyPullbackMap g p : Hᵖ(Y, F) → Hᵖ(X, G)` is the canonical map of
`SGA.Foundations.Cohomology.CechPullback` (EGA 0_III 12.1.3.1). This file proves:

* **composition** (`TopCat.Sheaf.globalCohomologyPullbackMap_comp`): for `h : X' ⟶ X` with
  `h ≫ f = ψ` and `g' : h⁻¹ G ⟶ K`, the composite `Hᵖ(Y, F) → Hᵖ(X, G) → Hᵖ(X', K)` is the map
  attached to `ψ⁻¹ F ≅ h⁻¹ f⁻¹ F → h⁻¹ G → K` (`TopCat.Sheaf.abPullbackCompIso`, uniqueness of
  left adjoints), whose adjoint is `F ⟶ f_* G ⟶ f_* h_* K`
  (`TopCat.Sheaf.homEquiv_abPullbackCompIso_inv`); the action of composite exact functors on `Ext`
  is `Stacks.ExtFunctorial.mapExactFunctor_comp_functor`;
* **cohomology along a closed embedding**
  (`TopCat.Sheaf.bijective_globalCohomologyPullbackMap_counit`): for a closed embedding
  `i : X ⟶ P`, `Hᵖ(P, i_* G) → Hᵖ(X, G)` (through the counit `i⁻¹ i_* G ⟶ G`) is bijective.
  The direct image `i_*` is exact (`TopCat.Sheaf.shortExact_map_abPushforward`; it preserves
  epimorphisms because a section over an open missing `i(X)` vanishes) and preserves injectives,
  and the proof is dimension shifting (Godement, *Théorie des faisceaux*, II.4.9.1;
  Hartshorne III.2.10);
* **transfer of bijectivity along a square of closed embeddings**
  (`TopCat.Sheaf.bijective_globalCohomologyPullbackMap_of_square`): given a commutative square
  `i' ≫ φP = φX ≫ i` with `i`, `i'` closed embeddings, `a : φX⁻¹ F ⟶ N`, `b : φP⁻¹ (i_* F) ⟶ G'`
  and an isomorphism `θ : G' ≅ i'_* N` compatible with the adjoints of `a` and `b`, if
  `Hᵖ(P, i_* F) → Hᵖ(P', G')` is bijective then so is `Hᵖ(X, F) → Hᵖ(X', N)`.

The last statement is the cohomological half of the reduction of GAGA (SGA 1 XII.4.3; Serre,
*GAGA*, no. 13) from a closed subscheme `X ⊆ ℙⁿ` to `ℙⁿ`, with `φ` the canonical morphisms
`X^an → X`, `(ℙⁿ)^an → ℙⁿ` and `θ` the base change isomorphism `(i_* F)^an ≅ i^an_* F^an`.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian Topology

namespace TopCat.Sheaf

section Comp

variable {X' X Y : TopCat.{u}}

/-- Direct images along equal continuous maps are isomorphic. -/
def abPushforwardEqIso {f g : X ⟶ Y} (e : f = g) : abPushforward f ≅ abPushforward g := by
  subst e
  exact Iso.refl _

@[simp]
lemma abPushforwardEqIso_refl (f : X ⟶ Y) : abPushforwardEqIso (rfl : f = f) = Iso.refl _ :=
  rfl

lemma abPushforwardEqIso_trans {f g k : X ⟶ Y} (e : f = g) (e' : g = k) :
    abPushforwardEqIso e ≪≫ abPushforwardEqIso e' = abPushforwardEqIso (e.trans e') := by
  subst e e'
  rfl

lemma abPushforwardEqIso_hom_app_trans {f g k : X ⟶ Y} (e : f = g) (e' : g = k)
    (K : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (abPushforwardEqIso e).hom.app K ≫ (abPushforwardEqIso e').hom.app K =
      (abPushforwardEqIso (e.trans e')).hom.app K := by
  subst e e'
  rfl

variable (h : X' ⟶ X) (f : X ⟶ Y)

example : abPushforward (h ≫ f) = abPushforward h ⋙ abPushforward f := rfl

/-- `f⁻¹ ⋙ h⁻¹ ≅ ψ⁻¹` for `h ≫ f = ψ`: uniqueness of left adjoints of `ψ_* = f_* ∘ h_*`. -/
def abPullbackCompIso (ψ : X' ⟶ Y) (hψ : h ≫ f = ψ) :
    abPullback f ⋙ abPullback h ≅ abPullback ψ :=
  ((abAdjunction f).comp (abAdjunction h)).leftAdjointUniq
    ((abAdjunction ψ).ofNatIsoRight
      (abPushforwardEqIso hψ.symm : abPushforward ψ ≅ abPushforward h ⋙ abPushforward f))

lemma unit_abPullbackCompIso (ψ : X' ⟶ Y) (hψ : h ≫ f = ψ)
    (A : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) :
    (abAdjunction f).unit.app A ≫ (abPushforward f).map ((abAdjunction h).unit.app
      ((abPullback f).obj A)) ≫ (abPushforward f).map ((abPushforward h).map
        ((abPullbackCompIso h f ψ hψ).hom.app A)) =
      (abAdjunction ψ).unit.app A ≫ (abPushforwardEqIso hψ.symm).hom.app _ := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app ((abAdjunction f).comp (abAdjunction h))
    ((abAdjunction ψ).ofNatIsoRight
      (abPushforwardEqIso hψ.symm : abPushforward ψ ≅ abPushforward h ⋙ abPushforward f)) A
  have h2 : ((abAdjunction ψ).ofNatIsoRight
      (abPushforwardEqIso hψ.symm : abPushforward ψ ≅ abPushforward h ⋙ abPushforward f)).unit.app
        A = (abAdjunction ψ).unit.app A ≫ (abPushforwardEqIso hψ.symm).hom.app _ := by
    rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]
  refine Eq.trans ?_ (h1.trans h2)
  rw [Adjunction.comp_unit_app]
  simp only [Functor.comp_map, Category.assoc]
  rfl


variable {h f}

omit h f in
/-- The section `1` of `ℤ_X` is sent by `ℤ_X → f⁻¹ ℤ_Y` to the image of the section `1` of
`ℤ_Y` under the unit of `f⁻¹ ⊣ f_*`. -/
lemma constZToPullback_app_one {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (constZToPullback f).hom.app (op ⊤) ((constAdj X).unit.app _ (ULift.up 1)) =
      ((abAdjunction f).unit.app (constZ Y)).hom.app (op ⊤)
        ((constAdj Y).unit.app _ (ULift.up 1)) := by
  have := congrArg (fun φ ↦ φ (ULift.up 1))
    (((constAdj X).homEquiv _ _).apply_symm_apply
      ((constAdj Y).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        ((sheafSections _ _).obj (op ⊤)).map ((abAdjunction f).unit.app (constZ Y))))
  rw [Adjunction.homEquiv_unit] at this
  exact this

/-- Additive maps out of `ULift ℤ` are determined by the image of `1`. -/
lemma ulift_int_hom_ext {A : AddCommGrpCat.{u}} {φ ψ : AddCommGrpCat.of (ULift ℤ) ⟶ A}
    (h : φ (ULift.up 1) = ψ (ULift.up 1)) : φ = ψ := by
  ext ⟨k⟩
  have e : (ULift.up k : ULift ℤ) = k • ULift.up 1 := by
    apply ULift.ext
    simp
  rw [e, map_zsmul, map_zsmul, h]

/-- The canonical morphisms `ℤ_{X'} → h⁻¹ ℤ_X → h⁻¹ f⁻¹ ℤ_Y ≅ ψ⁻¹ ℤ_Y` compose to
`ℤ_{X'} → ψ⁻¹ ℤ_Y`. -/
lemma constZToPullback_comp (ψ : X' ⟶ Y) (hψ : h ≫ f = ψ) :
    constZToPullback h ≫ (abPullback h).map (constZToPullback f) ≫
      (abPullbackCompIso h f ψ hψ).hom.app (constZ Y) = constZToPullback ψ := by
  subst hψ
  have hu : (abAdjunction f).unit.app (constZ Y) ≫ (abPushforward f).map
      ((abAdjunction h).unit.app ((abPullback f).obj (constZ Y))) ≫
        (abPushforward f).map ((abPushforward h).map
          ((abPullbackCompIso h f (h ≫ f) rfl).hom.app (constZ Y))) =
      (abAdjunction (h ≫ f)).unit.app (constZ Y) :=
    (unit_abPullbackCompIso h f _ rfl (constZ Y)).trans (Category.comp_id _)
  apply ((constAdj X').homEquiv _ _).injective
  apply ulift_int_hom_ext
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [ConcreteCategory.comp_apply]
  change ((abPullback h).map (constZToPullback f) ≫
      (abPullbackCompIso h f (h ≫ f) rfl).hom.app (constZ Y)).hom.app (op ⊤)
      ((constZToPullback h).hom.app (op ⊤) ((constAdj X').unit.app _ (ULift.up 1))) =
    (constZToPullback (h ≫ f)).hom.app (op ⊤) ((constAdj X').unit.app _ (ULift.up 1))
  rw [constZToPullback_app_one, constZToPullback_app_one]
  have e4 := congrArg (fun φ ↦ φ.hom.app (op ⊤)
    ((constAdj X).unit.app (AddCommGrpCat.of (ULift ℤ)) (ULift.up 1)))
    ((abAdjunction h).unit.naturality (constZToPullback f))
  simp only [Functor.id_map, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply] at e4
  have e5 := congrArg (fun φ ↦ φ.hom.app (op ⊤)
    ((constAdj Y).unit.app (AddCommGrpCat.of (ULift ℤ)) (ULift.up 1))) hu
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at e5
  change ((abPullbackCompIso h f (h ≫ f) rfl).hom.app (constZ Y)).hom.app (op ⊤)
      (((abPullback h).map (constZToPullback f)).hom.app (op ⊤)
        (((abAdjunction h).unit.app (constZ X)).hom.app (op ⊤)
          ((constAdj X).unit.app _ (ULift.up 1)))) = _
  have e4' : ((abPullback h).map (constZToPullback f)).hom.app (op ⊤)
        (((abAdjunction h).unit.app (constZ X)).hom.app (op ⊤)
          ((constAdj X).unit.app _ (ULift.up 1))) =
      ((abAdjunction h).unit.app ((abPullback f).obj (constZ Y))).hom.app (op ⊤)
        ((constZToPullback f).hom.app (op ⊤) ((constAdj X).unit.app _ (ULift.up 1))) :=
    e4.symm
  have e5' : ((abPullbackCompIso h f (h ≫ f) rfl).hom.app (constZ Y)).hom.app (op ⊤)
        (((abAdjunction h).unit.app ((abPullback f).obj (constZ Y))).hom.app (op ⊤)
          (((abAdjunction f).unit.app (constZ Y)).hom.app (op ⊤)
            ((constAdj Y).unit.app _ (ULift.up 1)))) =
      ((abAdjunction (h ≫ f)).unit.app (constZ Y)).hom.app (op ⊤)
        ((constAdj Y).unit.app _ (ULift.up 1)) :=
    e5
  rw [e4', constZToPullback_app_one, e5']


attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- **Composition of pulled-back cohomology classes.** For continuous maps `h : X' ⟶ X`,
`f : X ⟶ Y` with `h ≫ f = ψ`, and `g : f⁻¹ F ⟶ G`, `g' : h⁻¹ G ⟶ K`, the composite
`Hᵖ(Y, F) → Hᵖ(X, G) → Hᵖ(X', K)` is the map attached to `ψ⁻¹ F ≅ h⁻¹ f⁻¹ F → h⁻¹ G → K`. -/
lemma globalCohomologyPullbackMap_comp (ψ : X' ⟶ Y) (hψ : h ≫ f = ψ)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {K : CategoryTheory.Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (g : (abPullback f).obj F ⟶ G) (g' : (abPullback h).obj G ⟶ K) {p : ℕ} (x : F.H p) :
    globalCohomologyPullbackMap g' p (globalCohomologyPullbackMap g p x) =
      globalCohomologyPullbackMap ((abPullbackCompIso h f ψ hψ).inv.app F ≫
        (abPullback h).map g ≫ g') p x := by
  rw [globalCohomologyPullbackMap_apply, globalCohomologyPullbackMap_apply,
    globalCohomologyPullbackMap_apply]
  have key := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor (abPullbackCompIso h f ψ hψ).hom
    (constZ Y) p x
  have key2 : x.mapExactFunctor (abPullback f ⋙ abPullback h) =
      ((Ext.mk₀ ((abPullbackCompIso h f ψ hψ).hom.app (constZ Y))).comp
        (x.mapExactFunctor (abPullback ψ)) (zero_add p)).comp
          (Ext.mk₀ ((abPullbackCompIso h f ψ hψ).inv.app F)) (add_zero p) := by
    rw [key, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app,
      Ext.comp_mk₀_id]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Stacks.ExtFunctorial.mapExactFunctor_comp_functor, key2,
    ← constZToPullback_comp ψ hψ]
  simp only [Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀, Category.assoc]


/-- The adjoint of the composite morphism of `globalCohomologyPullbackMap_comp`: for `ψ = h ≫ f`,
the adjoint `F ⟶ ψ_* K` of `ψ⁻¹ F ≅ h⁻¹ f⁻¹ F → h⁻¹ G → K` is `F ⟶ f_* G ⟶ f_* h_* K`. -/
lemma homEquiv_abPullbackCompIso_inv_self
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {K : CategoryTheory.Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (g : (abPullback f).obj F ⟶ G) (g' : (abPullback h).obj G ⟶ K) :
    (abAdjunction (h ≫ f)).homEquiv _ _ ((abPullbackCompIso h f (h ≫ f) rfl).inv.app F ≫
        (abPullback h).map g ≫ g') =
      (abAdjunction f).homEquiv _ _ g ≫
        (abPushforward f).map ((abAdjunction h).homEquiv _ _ g') := by
  have hu : (abAdjunction f).unit.app F ≫ (abPushforward f).map
      ((abAdjunction h).unit.app ((abPullback f).obj F)) ≫
        (abPushforward f).map ((abPushforward h).map
          ((abPullbackCompIso h f (h ≫ f) rfl).hom.app F)) =
      (abAdjunction (h ≫ f)).unit.app F :=
    (unit_abPullbackCompIso h f _ rfl F).trans (Category.comp_id _)
  have hn := (abAdjunction h).unit.naturality g
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← hu]
  simp only [Functor.map_comp, Category.assoc]
  change (abAdjunction f).unit.app F ≫ (abPushforward f).map
      ((abAdjunction h).unit.app ((abPullback f).obj F)) ≫
        (abPushforward f).map ((abPushforward h).map
          ((abPullbackCompIso h f (h ≫ f) rfl).hom.app F ≫
            (abPullbackCompIso h f (h ≫ f) rfl).inv.app F)) ≫
        (abPushforward f).map ((abPushforward h).map ((abPullback h).map g)) ≫
          (abPushforward f).map ((abPushforward h).map g') = _
  rw [Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id]
  rw [Category.id_comp]
  congr 1
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  have hn' : g ≫ (abAdjunction h).unit.app G = (abAdjunction h).unit.app ((abPullback f).obj F) ≫
      (abPushforward h).map ((abPullback h).map g) := hn
  rw [hn', Functor.map_comp, Category.assoc]


/-- The adjoint of the composite morphism of `globalCohomologyPullbackMap_comp`, for any `ψ` with
`h ≫ f = ψ`: the adjoint `F ⟶ ψ_* K` is `F ⟶ f_* G ⟶ f_* h_* K = ψ_* K`. -/
lemma homEquiv_abPullbackCompIso_inv (ψ : X' ⟶ Y) (hψ : h ≫ f = ψ)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {K : CategoryTheory.Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (g : (abPullback f).obj F ⟶ G) (g' : (abPullback h).obj G ⟶ K) :
    (abAdjunction ψ).homEquiv _ _ ((abPullbackCompIso h f ψ hψ).inv.app F ≫
        (abPullback h).map g ≫ g') =
      (abAdjunction f).homEquiv _ _ g ≫ (abPushforward f).map ((abAdjunction h).homEquiv _ _ g') ≫
        (abPushforwardEqIso hψ).hom.app K := by
  subst hψ
  exact (homEquiv_abPullbackCompIso_inv_self g g').trans (Category.comp_id _).symm

end Comp

section ClosedEmbedding

variable {X P : TopCat.{u}} {i : X ⟶ P}

/-- Sections of an abelian sheaf over the empty open form a trivial group. -/
lemma subsingleton_obj_of_eq_bot
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {U : Opens X}
    (hU : U = ⊥) : Subsingleton (G.obj.obj (op U)) := by
  have hT : IsTerminal (G.obj.obj (op U)) := TopCat.Sheaf.isTerminalOfEqEmpty ⟨G.obj, G.property⟩ hU
  refine ⟨fun a b ↦ ?_⟩
  let φa : AddCommGrpCat.of (ULift ℤ) ⟶ G.obj.obj (op U) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ a).comp AddEquiv.ulift.toAddMonoidHom)
  let φb : AddCommGrpCat.of (ULift ℤ) ⟶ G.obj.obj (op U) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ b).comp AddEquiv.ulift.toAddMonoidHom)
  have := congrArg (fun φ ↦ φ (ULift.up 1)) (hT.hom_ext φa φb)
  have h1 : (AddEquiv.ulift (ULift.up.{u} (1 : ℤ)) : ℤ) = 1 := rfl
  change (zmultiplesHom _ a) (AddEquiv.ulift (ULift.up 1)) =
    (zmultiplesHom _ b) (AddEquiv.ulift (ULift.up 1)) at this
  rwa [h1, zmultiplesHom_apply, zmultiplesHom_apply, one_smul, one_smul] at this

/-- On an empty space every abelian sheaf has trivial cohomology. -/
lemma subsingleton_H_of_isEmpty {Z : TopCat.{u}} [IsEmpty Z]
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (G.H n) := by
  have h0 : 𝟙 G = 0 := by
    apply CategoryTheory.Sheaf.hom_ext
    ext U x
    have hU : U.unop = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
    exact (subsingleton_obj_of_eq_bot G hU).elim _ _
  refine ⟨fun a b ↦ ?_⟩
  rw [← Ext.comp_mk₀_id a, ← Ext.comp_mk₀_id b, h0, Ext.mk₀_zero, Ext.comp_zero, Ext.comp_zero]

/-- The direct image along a closed embedding preserves epimorphisms of abelian sheaves. -/
lemma epi_abPushforward_map (hi : IsClosedEmbedding i)
    {G G' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (π : G ⟶ G') [Epi π] : Epi ((abPushforward i).map π) := by
  have hπ := (TopCat.Sheaf.isLocallySurjective_iff_epi (F := ⟨G.obj, G.property⟩)
    (G := ⟨G'.obj, G'.property⟩) π).mpr ‹_›
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (F := ⟨_, ((abPushforward i).obj G).property⟩)
    (G := ⟨_, ((abPushforward i).obj G').property⟩) _).mp
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hπ ⊢
  intro U t x hx
  by_cases hxr : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hxr
    obtain ⟨V', hV'le, ⟨s, hs⟩, hyV'⟩ := hπ ((Opens.map i).obj U) t y hx
    obtain ⟨W, hW, hWV'⟩ := hi.isInducing.isOpen_iff.mp V'.isOpen
    have hle : (Opens.map i).obj (⟨W, hW⟩ ⊓ U) ≤ V' := fun z hz ↦ by
      change z ∈ (V' : Set X)
      rw [← hWV']
      exact hz.1
    refine ⟨⟨W, hW⟩ ⊓ U, inf_le_right, ⟨G.obj.map (homOfLE hle).op s, ?_⟩,
      ⟨by change y ∈ (V' : Set X) at hyV'; rw [← hWV'] at hyV'; exact hyV', hx⟩⟩
    have e := NatTrans.naturality_apply π.hom (homOfLE hle).op s
    change π.hom.app _ (G.obj.map (homOfLE hle).op s) = G'.obj.map _ t
    rw [e, hs]
    change (G'.obj.map _ ≫ G'.obj.map _) t = _
    rw [← Functor.map_comp]
    rfl
  · refine ⟨U ⊓ ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩, inf_le_left, ⟨0, ?_⟩, ⟨hx, hxr⟩⟩
    have hbot : (Opens.map i).obj (U ⊓ ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩) = ⊥ := by
      ext z
      exact ⟨fun hz ↦ hz.2 ⟨z, rfl⟩, False.elim⟩
    exact (subsingleton_obj_of_eq_bot G' hbot).elim _ _


instance (f : X ⟶ P) : (abPushforward f).Additive :=
  ⟨fun {_ _ _ _} ↦ CategoryTheory.Sheaf.hom_ext rfl⟩

/-- The direct image along a closed embedding is exact: it sends short exact sequences of abelian
sheaves to short exact sequences. -/
lemma shortExact_map_abPushforward (hi : IsClosedEmbedding i)
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) : (S.map (abPushforward i)).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have : (abPushforward i).IsRightAdjoint := (abAdjunction i).isRightAdjoint
  have : PreservesLimitsOfSize.{0, 0} (abPushforward i) :=
    (abAdjunction i).rightAdjoint_preservesLimits
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
      mono_f := inferInstanceAs (Mono ((abPushforward i).map S.f))
      epi_g := epi_abPushforward_map hi S.g }

/-- The direct image of an injective abelian sheaf is injective (its left adjoint `i⁻¹` is
exact). -/
lemma injective_abPushforward_obj
    (I : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective I] :
    Injective ((abPushforward i).obj I) :=
  (abAdjunction i).map_injective I inferInstance

variable {f : X ⟶ P}

/-- In degree `0`, `globalCohomologyPullbackMap g` is `F(⊤) → G(f⁻¹ ⊤) = G(⊤)`, through the
adjoint of `g`; in particular it is bijective when that map on global sections is. -/
lemma bijective_globalCohomologyPullbackMap_zero
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (g : (abPullback f).obj F ⟶ G) (hg : Function.Bijective ((pullbackAdjoint g).app (op ⊤))) :
    Function.Bijective (globalCohomologyPullbackMap g 0) := by
  have h1 : ⇑(globalCohomologyPullbackMap g 0) =
      (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens X)) G 0) ∘
        (cohomologyPullbackMap g (top_le_map_top f) 0) ∘
          (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens P)) F 0).symm := by
    funext y
    obtain ⟨x, rfl⟩ :=
      (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens P)) F 0).surjective y
    simp only [Function.comp_apply, AddEquiv.symm_apply_apply]
    exact (addEquivH_cohomologyPullbackMap f g 0 x).symm
  have h2 : ⇑(cohomologyPullbackMap g (top_le_map_top f) 0) =
      (CategoryTheory.Sheaf.H'.equiv₀ G ⊤).symm ∘ ((pullbackAdjoint g).app (op ⊤)) ∘
        (CategoryTheory.Sheaf.H'.equiv₀ F ⊤) := by
    funext x
    apply (CategoryTheory.Sheaf.H'.equiv₀ G ⊤).injective
    rw [H'_equiv₀_cohomologyPullbackMap]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
    rw [show (homOfLE (top_le_map_top f)).op = 𝟙 (op ((Opens.map f).obj ⊤)) from rfl]
    erw [CategoryTheory.Functor.map_id]
    rfl
  rw [h1, h2]
  exact (AddEquiv.bijective _).comp ((((CategoryTheory.Sheaf.H'.equiv₀ G ⊤).symm.bijective.comp
    hg).comp (AddEquiv.bijective _)).comp (AddEquiv.bijective _))


variable (i) in
/-- The counits `i⁻¹ i_* G ⟶ G`, as a morphism of short complexes `i⁻¹ i_* S ⟶ S`. -/
def counitShortComplex
    (S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})) :
    (S.map (abPushforward i)).map (abPullback i) ⟶ S where
  τ₁ := (abAdjunction i).counit.app S.X₁
  τ₂ := (abAdjunction i).counit.app S.X₂
  τ₃ := (abAdjunction i).counit.app S.X₃
  comm₁₂ := ((abAdjunction i).counit.naturality S.f).symm
  comm₂₃ := ((abAdjunction i).counit.naturality S.g).symm

/-- The inductive step: dimension shifting along a short exact sequence with injective middle
term. -/
lemma bijective_globalCohomologyPullbackMap_counit_succ (hi : IsClosedEmbedding i)
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [Injective S.X₂] (n : ℕ)
    (h₂ : Function.Bijective (globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₂) n))
    (h₃ : Function.Bijective (globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₃) n)) :
    Function.Bijective
      (globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₁) (n + 1)) := by
  have hS' := shortExact_map_abPushforward hi hS
  have : Injective (S.map (abPushforward i)).X₂ := injective_abPushforward_obj S.X₂
  have hδ : ∀ (p : ℕ) (x : (S.map (abPushforward i)).X₃.H p),
      globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₁) (p + 1)
          (x.comp hS'.extClass rfl) =
        (globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₃) p x).comp
          hS.extClass rfl :=
    globalCohomologyPullbackMap_comp_extClass (f := i) hS' hS (counitShortComplex i S)
  have hnat (x : ((abPushforward i).obj S.X₂).H n) :
      globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₃) n
          (x.comp (Ext.mk₀ ((abPushforward i).map S.g)) (add_zero n)) =
        (globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₂) n x).comp
          (Ext.mk₀ S.g) (add_zero n) :=
    globalCohomologyPullbackMap_naturality i ((abPushforward i).map S.g) S.g _ _
      ((abAdjunction i).counit.naturality S.g) x
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' x (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    rw [hδ] at hx
    obtain ⟨w', hw'⟩ := Ext.covariant_sequence_exact₃ _ hS
      (globalCohomologyPullbackMap ((abAdjunction i).counit.app S.X₃) n z) rfl hx
    obtain ⟨w, rfl⟩ := h₂.2 w'
    have hw'' := (hnat w).trans hw'
    rw [← h₃.1 hw'', Ext.comp_assoc_of_second_deg_zero]
    erw [hS'.comp_extClass]
    rw [Ext.comp_zero]
  · intro y
    obtain ⟨z', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    obtain ⟨z, rfl⟩ := h₃.2 z'
    exact ⟨z.comp hS'.extClass rfl, hδ n z⟩

/-- **Cohomology along a closed embedding.** For a closed embedding `i : X ⟶ P` and an abelian
sheaf `G` on `X`, the map `Hⁿ(P, i_* G) → Hⁿ(X, G)` induced by the counit `i⁻¹ i_* G ⟶ G` is
bijective (the direct image `i_*` is exact and preserves injectives). -/
theorem bijective_globalCohomologyPullbackMap_counit (hi : IsClosedEmbedding i) (n : ℕ)
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Function.Bijective
      (globalCohomologyPullbackMap ((abAdjunction i).counit.app G) n) := by
  induction n generalizing G with
  | zero =>
    apply bijective_globalCohomologyPullbackMap_zero
    have h : pullbackAdjoint ((abAdjunction i).counit.app G) = 𝟙 _ := by
      rw [pullbackAdjoint, Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
      rfl
    rw [h, NatTrans.id_app]
    exact ⟨fun _ _ h ↦ h, fun y ↦ ⟨y, rfl⟩⟩
  | succ n ih =>
    let S := ShortComplex.cokernelSequence (Injective.ι G)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := by change Mono (Injective.ι G); infer_instance
        epi_g := by change Epi (cokernel.π (Injective.ι G)); infer_instance }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    exact bijective_globalCohomologyPullbackMap_counit_succ hi hS n (ih _) (ih _)

end ClosedEmbedding

section Square

/-- An isomorphism of abelian sheaves induces bijections on cohomology. -/
lemma bijective_H_map_of_isIso {Z : TopCat.{u}}
    {A B : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}} (θ : A ⟶ B)
    [IsIso θ] (n : ℕ) : Function.Bijective (CategoryTheory.Sheaf.H.map θ n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨CategoryTheory.Sheaf.H.map (inv θ) n,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [← CategoryTheory.Sheaf.H.map_comp_apply, IsIso.hom_inv_id,
      CategoryTheory.Sheaf.H.map_id_apply]
  · rw [← CategoryTheory.Sheaf.H.map_comp_apply, IsIso.inv_hom_id,
      CategoryTheory.Sheaf.H.map_id_apply]

/-- `globalCohomologyPullbackMap (g ≫ θ) = H.map θ ∘ globalCohomologyPullbackMap g`. -/
lemma globalCohomologyPullbackMap_comp_right {X Y : TopCat.{u}} {f : X ⟶ Y}
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    {G G' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (g : (abPullback f).obj F ⟶ G) (θ : G ⟶ G') {n : ℕ} (x : F.H n) :
    globalCohomologyPullbackMap (g ≫ θ) n x =
      CategoryTheory.Sheaf.H.map θ n (globalCohomologyPullbackMap g n x) := by
  have := globalCohomologyPullbackMap_naturality f (𝟙 F) θ g (g ≫ θ)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]) x
  rwa [CategoryTheory.Sheaf.H.map_id_apply] at this

variable {X P X' P' : TopCat.{u}} {i : X ⟶ P} {φX : X' ⟶ X} {φP : P' ⟶ P} {i' : X' ⟶ P'}

/-- **Transfer of bijectivity along a square of closed embeddings.** Let `i' ≫ φP = φX ≫ i` be a
commutative square of continuous maps with `i`, `i'` closed embeddings, `a : φX⁻¹ F ⟶ N` and
`b : φP⁻¹ (i_* F) ⟶ G'`, and let `θ : G' ⟶ i'_* N` be an isomorphism whose composite with the
adjoint `i_* F ⟶ φP_* G'` of `b` is the direct image along `i` of the adjoint `F ⟶ φX_* N` of
`a` (followed by `c`, the identification `i_* φX_* = φP_* i'_*` given by `w`). If
`Hⁿ(P, i_* F) → Hⁿ(P', G')` is bijective, then so is
`Hⁿ(X, F) → Hⁿ(X', N)`. -/
theorem bijective_globalCohomologyPullbackMap_of_square (w : i' ≫ φP = φX ≫ i)
    (hi : IsClosedEmbedding i) (hi' : IsClosedEmbedding i')
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {N : CategoryTheory.Sheaf (Opens.grothendieckTopology X') AddCommGrpCat.{u}}
    (a : (abPullback φX).obj F ⟶ N)
    {G' : CategoryTheory.Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}}
    (b : (abPullback φP).obj ((abPushforward i).obj F) ⟶ G')
    (θ : G' ⟶ (abPushforward i').obj N) [IsIso θ]
    (c : (abPushforward i).obj ((abPushforward φX).obj N) ⟶
      (abPushforward φP).obj ((abPushforward i').obj N))
    (hc : c = (abPushforwardEqIso w.symm).hom.app N)
    (hθ : (abAdjunction φP).homEquiv _ _ b ≫ (abPushforward φP).map θ =
      (abPushforward i).map ((abAdjunction φX).homEquiv _ _ a) ≫ c)
    (n : ℕ) (h : Function.Bijective (globalCohomologyPullbackMap b n)) :
    Function.Bijective (globalCohomologyPullbackMap a n) := by
  subst hc
  let εF : (abPullback i).obj ((abPushforward i).obj F) ⟶ F := (abAdjunction i).counit.app F
  let εN : (abPullback i').obj ((abPushforward i').obj N) ⟶ N := (abAdjunction i').counit.app N
  -- the two composites `Hⁿ(P, i_* F) → Hⁿ(X', N)` agree
  have key : (abPullbackCompIso φX i (φX ≫ i) rfl).inv.app ((abPushforward i).obj F) ≫
        (abPullback φX).map εF ≫ a =
      (abPullbackCompIso i' φP (φX ≫ i) w).inv.app ((abPushforward i).obj F) ≫
        (abPullback i').map (b ≫ θ) ≫ εN := by
    apply ((abAdjunction (φX ≫ i)).homEquiv _ _).injective
    rw [homEquiv_abPullbackCompIso_inv, homEquiv_abPullbackCompIso_inv]
    have e1 : (abAdjunction i).homEquiv _ _ εF = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
    have e2 : (abAdjunction i').homEquiv _ _ εN = 𝟙 _ := by
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
    rw [e1, e2, Adjunction.homEquiv_naturality_right, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, reassoc_of% hθ]
    have hc : ∀ {f g : X' ⟶ P} (e : f = g) {A} (m : A ⟶ (abPushforward g).obj N),
        (m ≫ (abPushforwardEqIso e.symm).hom.app N) ≫ 𝟙 _ ≫ (abPushforwardEqIso e).hom.app N =
          m := by
      intro f g e A m
      subst e
      simp
    exact (Category.comp_id _).trans
      (hc w ((abPushforward i).map ((abAdjunction φX).homEquiv _ _ a))).symm
  have hpath (x : ((abPushforward i).obj F).H n) :
      globalCohomologyPullbackMap a n (globalCohomologyPullbackMap εF n x) =
        globalCohomologyPullbackMap εN n
          (CategoryTheory.Sheaf.H.map θ n (globalCohomologyPullbackMap b n x)) := by
    rw [globalCohomologyPullbackMap_comp (φX ≫ i) rfl, key,
      ← globalCohomologyPullbackMap_comp (φX ≫ i) w, globalCohomologyPullbackMap_comp_right]
  have hcomp : ⇑(globalCohomologyPullbackMap a n) ∘ ⇑(globalCohomologyPullbackMap εF n) =
      ⇑(globalCohomologyPullbackMap εN n) ∘ ⇑(CategoryTheory.Sheaf.H.map θ n) ∘
        ⇑(globalCohomologyPullbackMap b n) :=
    funext hpath
  have hεF := bijective_globalCohomologyPullbackMap_counit hi n F
  rw [← Function.Bijective.of_comp_iff _ hεF, hcomp]
  exact (bijective_globalCohomologyPullbackMap_counit hi' n N).comp
    ((bijective_H_map_of_isIso θ n).comp h)

end Square

end TopCat.Sheaf
