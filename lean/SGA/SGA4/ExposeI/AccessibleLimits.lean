/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.AccessibleFunctors
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.IndYoneda

/-!
# SGA 4 I 9.6 (ii)–9.9: large colimits commute with small limits

Let `I` be an ordered set large compared to a cardinal `π`, and `J` a small category with at most `π`
arrows.

* 9.8 for `F = Set`: for `h : J × I ⥤ Set`, the canonical map `colim_i lim_j h(j, i) →
  lim_j colim_i h(j, i)` is bijective (`colimitLimitToLimitColimit_bijective_of_large`); so
  `colim : (I ⥤ Set) ⥤ Set` preserves limits of shape `J` (`colim_preservesLimitsOfShape_of_large`).
  The proof is mathlib's for finite `J` and filtered `I` (`FilteredColimitCommutesFiniteLimit`), with
  "bounded subsets of size at most `π`" in place of finite ones.
* 9.8 for a category `F` with a jointly conservative family of objects whose `Hom(Gₛ, -)` preserve
  colimits of shape `I` (SGA: `F` `π`-accessible): `colim_preservesLimitsOfShape_of_conservative`.
* 9.6 (ii): a limit of shape `J` of `κ`-accessible functors is `κ`-accessible, for `F = Set`
  (`isAccessibleFor_limit_of_types`) and for such an `F` (`isAccessibleFor_limit_of_conservative`);
  `lim` preserves the colimits that `colim` commutes with (`lim_preservesColimitsOfShape_of_colim`).
* 9.7 for limits in `Set` (`isAccessibleFunctor_limit_of_types`).
* 9.9: a colimit of shape `J` of `κ`-accessible objects is `κ`-accessible
  (`isAccessibleObject_colimit`).
* 9.10 for 9.6 (ii) in `Set` and for 9.9: the same with "preaccessible"
  (`isPreaccessibleFor_limit_of_types`, `isPreaccessibleFor_coyoneda_colimit`).
-/

universe w

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits.Types Limits Cardinal Functor
open CategoryTheory.Limits.Types.FilteredColimit CategoryTheory.Prod

namespace SGA.SGA4.ExposeI

variable {J : Type w} [SmallCategory J] {I : Type w} [PartialOrder I] {π : Cardinal.{w}}

/-- In an ordered set large compared to `π`, a family indexed by a type of cardinality at most `π`,
together with finitely many more elements, has an upper bound. -/
lemma IsLargeComparedTo.exists_ge {α : Type w} (h : IsLargeComparedTo I π) (hα : #α ≤ π)
    (f : α → I) (t : Finset I) : ∃ m, (∀ a, f a ≤ m) ∧ ∀ x ∈ t, x ≤ m := by
  obtain ⟨⟨hne, hdir⟩, hb⟩ := h
  have h1 : BddAbove (Set.range f) := hb _ (Cardinal.mk_range_le.trans hα)
  have h2 : BddAbove (t : Set I) := t.finite_toSet.bddAbove
  obtain ⟨m, hm⟩ := h1.union h2
  exact ⟨m, fun a ↦ hm (Or.inl ⟨a, rfl⟩), fun x hx ↦ hm (Or.inr hx)⟩

variable (F : J × I ⥤ Type w)

/-- The objects of `J` are at most as many as its arrows. -/
lemma mk_obj_le_mk_arrows : #J ≤ #(Σ (a b : J), a ⟶ b) :=
  Cardinal.mk_le_of_injective (f := fun j : J ↦ (⟨j, j, 𝟙 j⟩ : Σ (a b : J), a ⟶ b))
    fun _ _ h ↦ congrArg Sigma.fst h

theorem colimitLimitToLimitColimit_injective_of_large (hI : IsLargeComparedTo I π)
    (hJ : #J ≤ π) : Function.Injective (colimitLimitToLimitColimit F) := by
  classical
  have : IsFiltered I := hI.isFiltered
  intro x y h
  obtain ⟨kx, x, rfl⟩ := jointly_surjective' x
  obtain ⟨ky, y, rfl⟩ := jointly_surjective' y
  dsimp at x y
  have h (j : J) :
      (colimit.ι ((curry.obj F).obj j) kx)
        ((limit.π ((curry.obj (swap I J ⋙ F)).obj kx) j) x) =
      (colimit.ι ((curry.obj F).obj j) ky)
        ((limit.π ((curry.obj (swap I J ⋙ F)).obj ky) j) y) := by
    simpa using! ConcreteCategory.congr_arg (limit.π (curry.obj F ⋙ colim) j) h
  simp only [colimit_eq_iff] at h
  let k j := (h j).choose
  let f : ∀ j, kx ⟶ k j := fun j => (h j).choose_spec.choose
  let g : ∀ j, ky ⟶ k j := fun j => (h j).choose_spec.choose_spec.choose
  have w :
    ∀ j, F.map (𝟙 j ×ₘ f j) (limit.π ((curry.obj (swap I J ⋙ F)).obj kx) j x) =
        F.map (𝟙 j ×ₘ g j) (limit.π ((curry.obj (swap I J ⋙ F)).obj ky) j y) :=
    fun j => (h j).choose_spec.choose_spec.choose_spec
  obtain ⟨m, hm, hxy⟩ := hI.exists_ge hJ k {kx, ky}
  have hkx : kx ≤ m := hxy kx (by simp)
  have hky : ky ≤ m := hxy ky (by simp)
  apply colimit_sound' (homOfLE hkx) (homOfLE hky)
  ext j
  simp only [Functor.comp_map]
  have e1 : (homOfLE hkx : kx ⟶ m) = f j ≫ homOfLE (hm j) := Subsingleton.elim _ _
  have e2 : (homOfLE hky : ky ⟶ m) = g j ≫ homOfLE (hm j) := Subsingleton.elim _ _
  rw [e1, e2]
  simpa [-curry_obj_obj_obj] using! congrArg (F.map (𝟙 j ×ₘ homOfLE (hm j))) (w j)


theorem colimitLimitToLimitColimit_surjective_of_large (hI : IsLargeComparedTo I π)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ π) : Function.Surjective (colimitLimitToLimitColimit F) := by
  classical
  have : IsFiltered I := hI.isFiltered
  intro x
  have z := fun j => jointly_surjective' (limit.π (curry.obj F ⋙ Limits.colim) j x)
  let k : J → I := fun j => (z j).choose
  let y : ∀ j, F.obj (j, k j) := fun j => (z j).choose_spec.choose
  have e : ∀ j,
      colimit.ι ((curry.obj F).obj j) (k j) (y j) = limit.π (curry.obj F ⋙ Limits.colim) j x :=
    fun j => (z j).choose_spec.choose_spec
  clear_value k y
  clear z
  obtain ⟨k', hk', -⟩ := hI.exists_ge ((mk_obj_le_mk_arrows (J := J)).trans hJ) k ∅
  have g : ∀ j, k j ⟶ k' := fun j => homOfLE (hk' j)
  have w :
    ∀ {j j' : J} (f : j ⟶ j'),
      colimit.ι ((curry.obj F).obj j') k' (F.map (𝟙 j' ×ₘ g j') (y j')) =
        colimit.ι ((curry.obj F).obj j') k' (F.map (f ×ₘ g j) (y j)) := by
    intro j j' f
    nth_rw 2 [← Bifunctor.diagonal']
    simp only [← curry_obj_obj_map, ← curry_obj_obj_obj, comp_apply, colimit.w_apply]
    rw [e, ← limit.w_apply _ f, ← e]
    simp [← comp_apply, -types_comp_apply]
  simp_rw [colimit_eq_iff] at w
  let kf : ∀ {j j'} (_ : j ⟶ j'), I := fun f => (w f).choose
  let gf : ∀ {j j'} (f : j ⟶ j'), k' ⟶ kf f := fun f => (w f).choose_spec.choose
  let hf : ∀ {j j'} (f : j ⟶ j'), k' ⟶ kf f := fun f =>
    (w f).choose_spec.choose_spec.choose
  have wf :
    ∀ {j j'} (f : j ⟶ j'),
      F.map (𝟙 j' ×ₘ (g j' ≫ gf f)) (y j') = F.map (f ×ₘ (g j ≫ hf f)) (y j) :=
    fun {j j'} f => by
    have q :
      ((curry.obj F).obj j').map (gf f) (F.map (𝟙 j' ×ₘ g j') (y j')) =
        ((curry.obj F).obj j').map (hf f) (F.map (f ×ₘ g j) (y j)) :=
      (w f).choose_spec.choose_spec.choose_spec
    convert! q using 1
    · simp [← comp_apply, -types_comp_apply]
    · simp [← comp_apply, -types_comp_apply, ← F.map_comp]
  clear_value kf gf hf
  clear w
  obtain ⟨k'', hk'', -⟩ := hI.exists_ge hJ (fun p : Σ (a b : J), a ⟶ b ↦ kf p.2.2) ∅
  let i : ∀ {j j'} (f : j ⟶ j'), kf f ⟶ k'' := fun {j} {j'} f => homOfLE (hk'' ⟨j, j', f⟩)
  have s : ∀ {j₁ j₂ j₃ j₄} (f : j₁ ⟶ j₂) (f' : j₃ ⟶ j₄), gf f ≫ i f = hf f' ≫ i f' :=
    fun _ _ ↦ Subsingleton.elim _ _
  clear_value i
  fconstructor
  · apply colimit.ι (curry.obj (swap I J ⋙ F) ⋙ Limits.lim) k'' _
    dsimp
    apply Limit.mk
    swap
    · exact fun j => F.map (𝟙 j ×ₘ (g j ≫ gf (𝟙 j) ≫ i (𝟙 j))) (y j)
    · dsimp
      intro j j' f
      simp only [← comp_apply, ← Functor.map_comp, prod_comp, id_comp, comp_id]
      calc
        F.map (f ×ₘ (g j ≫ gf (𝟙 j) ≫ i (𝟙 j))) (y j) =
            F.map (f ×ₘ (g j ≫ hf f ≫ i f)) (y j) := by
          rw [s (𝟙 j) f]
        _ =
            F.map (𝟙 j' ×ₘ i f) (F.map (f ×ₘ (g j ≫ hf f)) (y j)) := by
          rw [← comp_apply, ← Functor.map_comp, prod_comp, comp_id, assoc]
        _ =
            F.map (𝟙 j' ×ₘ i f) (F.map (𝟙 j' ×ₘ (g j' ≫ gf f)) (y j')) := by
          rw [← wf f]
        _ = F.map (𝟙 j' ×ₘ (g j' ≫ gf f ≫ i f)) (y j') := by
          rw [← comp_apply, ← Functor.map_comp, prod_comp, id_comp, assoc]
        _ = F.map (𝟙 j' ×ₘ (g j' ≫ gf (𝟙 j') ≫ i (𝟙 j'))) (y j') := by
          rw [s f (𝟙 j'), ← s (𝟙 j') (𝟙 j')]
  · apply limit_ext
    intro j
    simp only [comp_obj, colim_obj, lim_obj, Bifunctor.map_id_comp, id_eq, ← comp_apply, assoc,
      ι_colimitLimitToLimitColimit_π, curry_obj_obj_obj, swap_obj]
    generalize_proofs _ _ h
    dsimp
    rw [← dsimp% e j, dsimp% Limit.π_mk _ _ h]
    dsimp only [comp_obj, colim_obj, ← curry_obj_obj_obj]
    rw [colimit_eq_iff]
    refine ⟨k'', 𝟙 k'', g j ≫ gf (𝟙 j) ≫ i (𝟙 j), ?_⟩
    simp

/-- **I.9.8** for `F = Set`: if `I` is an ordered set large compared to `π` and `J` a small category
with at most `π` arrows, the canonical map `colim_i lim_j h(j, i) → lim_j colim_i h(j, i)` is
bijective. -/
theorem colimitLimitToLimitColimit_bijective_of_large (hI : IsLargeComparedTo I π)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ π) : Function.Bijective (colimitLimitToLimitColimit F) :=
  ⟨colimitLimitToLimitColimit_injective_of_large F hI ((mk_obj_le_mk_arrows (J := J)).trans hJ),
    colimitLimitToLimitColimit_surjective_of_large F hI hJ⟩


/-- **I.9.8** for `F = Set`, as a preservation statement: if `I` is an ordered set large compared to
`π` and `J` has at most `π` arrows, `colim : (I ⥤ Set) ⥤ Set` preserves limits of shape `J`. -/
theorem colim_preservesLimitsOfShape_of_large (hI : IsLargeComparedTo I π)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ π) :
    PreservesLimitsOfShape J (colim : (I ⥤ Type w) ⥤ Type w) := by
  refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨IsLimit.ofIsoLimit (limit.isLimit _) ?_⟩⟩⟩
  have : IsIso (colimitLimitToLimitColimitCone F) := by
    have : IsIso (colimitLimitToLimitColimitCone F).hom := by
      have : IsIso (colimitLimitToLimitColimit (uncurry.obj F)) :=
        (isIso_iff_bijective _).mpr (colimitLimitToLimitColimit_bijective_of_large _ hI hJ)
      suffices IsIso (colimitLimitToLimitColimit (uncurry.obj F) ≫
          lim.map (whiskerRight (currying.unitIso.app F).inv colim)) by
        apply IsIso.comp_isIso
      infer_instance
    apply Cone.cone_iso_of_hom_iso
  symm
  trans colim.mapCone (limit.cone F)
  · exact Functor.mapIso _ (hc.uniqueUpToIso (limit.isLimit F))
  · exact asIso (colimitLimitToLimitColimitCone F)


section Limits

variable {J' : Type w} [SmallCategory J'] {I' : Type w} [SmallCategory I']

/-- If `colim` over `I` preserves limits of shape `J`, then `lim` over `J` preserves colimits of shape
`I`: both say that the canonical map `colim_i lim_j → lim_j colim_i` is an isomorphism. -/
lemma lim_preservesColimitsOfShape_of_colim {C : Type*} [Category.{w} C] [HasLimitsOfShape J' C]
    [HasColimitsOfShape I' C] [PreservesLimitsOfShape J' (colim : (I' ⥤ C) ⥤ C)] :
    PreservesColimitsOfShape I' (lim : (J' ⥤ C) ⥤ C) := by
  refine ⟨fun {G} ↦ ?_⟩
  have e : colimit.post G lim =
      colim.map (limitIsoFlipCompLim G.flip).inv ≫ (colimitLimitIso G.flip).hom := by
    apply colimit.hom_ext
    intro i
    apply limit.hom_ext
    intro j
    simp
    have h := ι_colimitLimitIso_limit_π G.flip i j
    change _ = _ ≫ (colimit.ι (limit G.flip) i ≫ (colimitLimitIso G.flip).hom ≫
      limit.π (colimit G.flip.flip) j)
    rw [h, limitObjIsoLimitCompEvaluation_inv_π_app_assoc]
    rfl
  have : IsIso (colimit.post G lim) := by rw [e]; infer_instance
  exact preservesColimit_of_isIso_post lim G

end Limits

/-- **I.9.6 (ii)** for `F = Set`: if `J` has at most `κ` arrows, a limit of shape `J` of `κ`-accessible
functors `E ⥤ Set` is `κ`-accessible. -/
theorem isAccessibleFor_limit_of_types {E : Type*} [Category.{w} E] (D : J ⥤ E ⥤ Type w)
    {κ : Cardinal.{w}} (hE : SatisfiesL E κ) (hD : ∀ j, IsAccessibleFor (D.obj j) κ)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ κ) : IsAccessibleFor (limit D) κ := by
  refine ⟨hE, fun I _ hI ↦ ?_⟩
  have := colim_preservesLimitsOfShape_of_large (I := I) hI hJ
  have := lim_preservesColimitsOfShape_of_colim (C := Type w) (J' := J) (I' := I)
  have (j : J) : PreservesColimitsOfShape I (D.flip ⋙ (evaluation J (Type w)).obj j) :=
    (hD j).2 I hI
  have : PreservesColimitsOfShape I D.flip := preservesColimitsOfShape_of_evaluation _ _ this
  exact preservesColimitsOfShape_of_natIso (limitIsoFlipCompLim D).symm

/-- **I.9.7** for limits in `Set`: a small limit of accessible functors `E ⥤ Set` is accessible, if
the source satisfies some `L_κ` (automatic when the diagram is not empty). -/
theorem isAccessibleFunctor_limit_of_types {E : Type*} [Category.{w} E] (D : J ⥤ E ⥤ Type w)
    {κ₀ : Cardinal.{w}} (hE : SatisfiesL E κ₀) (hD : ∀ j, IsAccessibleFunctor.{w} (D.obj j)) :
    IsAccessibleFunctor.{w} (limit D) := by
  choose κ hκ using hD
  have hb : BddAbove (Set.range κ) := Cardinal.bddAbove_of_small
  refine ⟨max (max κ₀ (⨆ j, κ j)) #(Σ (a b : J), a ⟶ b),
    isAccessibleFor_limit_of_types D (hE.mono ((le_max_left _ _).trans (le_max_left _ _)))
      (fun j ↦ (hκ j).mono (((le_ciSup hb j).trans (le_max_right _ _)).trans (le_max_left _ _)))
      (le_max_right _ _)⟩

/-- **I.9.8**: let `F` have limits of shape `J` and colimits of shape `I`, where `I` is an ordered set
large compared to `π` and `J` has at most `π` arrows, and let `(Gₛ)` be a family of objects of `F`
whose functors `Hom(Gₛ, -)` preserve colimits of shape `I` and are jointly conservative (SGA: `F`
`π`-accessible). Then `colim : (I ⥤ F) ⥤ F` preserves limits of shape `J`: the canonical map
`colim_i lim_j h(j, i) → lim_j colim_i h(j, i)` is an isomorphism. -/
theorem colim_preservesLimitsOfShape_of_conservative {C : Type*} [Category.{w} C]
    [HasLimitsOfShape J C] [HasColimitsOfShape I C] (hI : IsLargeComparedTo I π)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ π) {ι : Type*} (G : ι → C)
    (hG : ∀ s, PreservesColimitsOfShape I (coyoneda.obj (Opposite.op (G s))))
    (hcons : ∀ {A B : C} (φ : A ⟶ B),
      (∀ s, IsIso ((coyoneda.obj (Opposite.op (G s))).map φ)) → IsIso φ) :
    PreservesLimitsOfShape J (colim : (I ⥤ C) ⥤ C) := by
  have := colim_preservesLimitsOfShape_of_large (I := I) hI hJ
  refine ⟨fun {D} ↦ ?_⟩
  have : IsIso (limit.post D colim) := by
    refine hcons _ fun s ↦ ?_
    let h := coyoneda.obj (Opposite.op (G s))
    have : PreservesColimitsOfShape I h := hG s
    have : PreservesLimitsOfShape J (colim ⋙ h) :=
      preservesLimitsOfShape_of_natIso (preservesColimitNatIso (J := I) h).symm
    have e := limit.post_post D colim h
    have e' : h.map (limit.post D colim) =
        limit.post D (colim ⋙ h) ≫ inv (limit.post (D ⋙ colim) h) := by
      rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [e']
    infer_instance
  exact preservesLimit_of_isIso_post colim D

/-- **I.9.6 (ii)**: let `F` satisfy `L_κ`, have limits of shape `J` (with at most `κ` arrows), and
have a family of `κ`-accessible objects whose functors `Hom(Gₛ, -)` are jointly conservative (SGA:
`F` `κ`-accessible). Then a limit of shape `J` of `κ`-accessible functors `E ⥤ F` is
`κ`-accessible. -/
theorem isAccessibleFor_limit_of_conservative {E : Type*} [Category.{w} E] {C : Type*}
    [Category.{w} C] [HasLimitsOfShape J C] (D : J ⥤ E ⥤ C) {κ : Cardinal.{w}}
    (hE : SatisfiesL E κ) (hC : SatisfiesL C κ) (hD : ∀ j, IsAccessibleFor (D.obj j) κ)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ κ) {ι : Type*} (G : ι → C)
    (hG : ∀ s, IsAccessibleObject (G s) κ)
    (hcons : ∀ {A B : C} (φ : A ⟶ B),
      (∀ s, IsIso ((coyoneda.obj (Opposite.op (G s))).map φ)) → IsIso φ) :
    IsAccessibleFor (limit D) κ := by
  refine ⟨hE, fun I _ hI ↦ ?_⟩
  have := hC I hI
  have := colim_preservesLimitsOfShape_of_conservative (I := I) (J := J) hI hJ G
    (fun s ↦ (hG s).2 I hI) hcons
  have := lim_preservesColimitsOfShape_of_colim (C := C) (J' := J) (I' := I)
  have (j : J) : PreservesColimitsOfShape I (D.flip ⋙ (evaluation J C).obj j) := (hD j).2 I hI
  have : PreservesColimitsOfShape I D.flip := preservesColimitsOfShape_of_evaluation _ _ this
  exact preservesColimitsOfShape_of_natIso (limitIsoFlipCompLim D).symm

/-- The arrows of `Jᵒᵖ` are those of `J`. -/
def arrowsOpEquiv : (Σ (a b : Jᵒᵖ), a ⟶ b) ≃ (Σ (a b : J), a ⟶ b) where
  toFun p := ⟨p.2.1.unop, p.1.unop, p.2.2.unop⟩
  invFun p := ⟨Opposite.op p.2.1, Opposite.op p.1, p.2.2.op⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **I.9.9**: in a category satisfying `L_κ`, a colimit of shape `J` (with at most `κ` arrows) of
`κ`-accessible objects is `κ`-accessible: `Hom(colim X, -)` is the limit of the `Hom(X_j, -)`
(9.6 (ii) for `Set`). -/
theorem isAccessibleObject_colimit {C : Type*} [Category.{w} C] (X : J ⥤ C) [HasColimit X]
    {κ : Cardinal.{w}} (hC : SatisfiesL C κ) (hX : ∀ j, IsAccessibleObject (X.obj j) κ)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ κ) : IsAccessibleObject (colimit X) κ := by
  have hJ' : #(Σ (a b : Jᵒᵖ), a ⟶ b) ≤ κ := by
    rw [Cardinal.mk_congr arrowsOpEquiv]
    exact hJ
  exact (isAccessibleFor_limit_of_types (X.op ⋙ coyoneda) hC (fun j ↦ hX j.unop) hJ').of_iso
    (coyonedaOpColimitIsoLimitCoyoneda X).symm

/-- The comparison `colim f(Xᵢ) → f(colim Xᵢ)` is a monomorphism for `g ≅ f` if it is for `f`. -/
lemma mono_colimit_post_of_iso {E : Type*} [Category.{w} E] {C : Type*} [Category.{w} C]
    {I : Type w} [SmallCategory I] {f g : E ⥤ C} (e : f ≅ g) (X : I ⥤ E) [HasColimit X]
    [HasColimit (X ⋙ f)] [HasColimit (X ⋙ g)] [Mono (colimit.post X f)] :
    Mono (colimit.post X g) := by
  have h : colimit.post X g =
      colimMap (whiskerLeft X e.inv) ≫ colimit.post X f ≫ e.hom.app (colimit X) := by
    apply colimit.hom_ext
    intro i
    simp only [colimit.ι_post, ι_colimMap_assoc, whiskerLeft_app, colimit.ι_post_assoc,
      NatTrans.naturality, Iso.inv_hom_id_app_assoc]
  rw [h]
  infer_instance

/-- **I.9.10** for 9.6 (ii) in `Set`: a limit of shape `J` (with at most `κ` arrows) of
`κ`-preaccessible functors `E ⥤ Set` is `κ`-preaccessible. -/
theorem isPreaccessibleFor_limit_of_types {E : Type*} [Category.{w} E] (D : J ⥤ E ⥤ Type w)
    {κ : Cardinal.{w}} (hE : SatisfiesL E κ) (hD : ∀ j, IsPreaccessibleFor (D.obj j) κ)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ κ) : IsPreaccessibleFor (limit D) κ := by
  refine ⟨hE, fun I _ hI X _ _ ↦ ?_⟩
  have := colim_preservesLimitsOfShape_of_large (I := I) hI hJ
  have := lim_preservesColimitsOfShape_of_colim (C := Type w) (J' := J) (I' := I)
  have hmono : Mono (colimit.post X D.flip) := by
    have (j : J) : Mono ((colimit.post X D.flip).app j) := by
      have hj : (colimit.post X D.flip).app j =
          (colimitObjIsoColimitCompEvaluation (X ⋙ D.flip) j).hom ≫
            colimit.post X (D.obj j) := by
        rw [← Iso.inv_comp_eq]
        apply colimit.hom_ext
        intro i
        rw [colimitObjIsoColimitCompEvaluation_ι_inv_assoc, ← NatTrans.comp_app, colimit.ι_post]
        exact (colimit.ι_post X (D.obj j) i).symm
      have := (hD j).2 I hI X
      rw [hj]
      infer_instance
    exact NatTrans.mono_of_mono_app _
  have : Mono (colimit.post X (D.flip ⋙ lim)) := by
    rw [← colimit.post_post]
    infer_instance
  exact mono_colimit_post_of_iso (limitIsoFlipCompLim D).symm X

/-- Preaccessibility of functors to sets is invariant under isomorphism. -/
lemma IsPreaccessibleFor.of_iso_types {E : Type*} [Category.{w} E] {f g : E ⥤ Type w}
    {κ : Cardinal.{w}} (e : f ≅ g) (h : IsPreaccessibleFor f κ) : IsPreaccessibleFor g κ :=
  ⟨h.1, fun I _ hI X _ _ ↦ by
    have := h.2 I hI X
    exact mono_colimit_post_of_iso e X⟩

/-- **I.9.10** for 9.9: in a category satisfying `L_κ`, a colimit of shape `J` (with at most `κ`
arrows) of `κ`-preaccessible objects is `κ`-preaccessible. -/
theorem isPreaccessibleFor_coyoneda_colimit {C : Type*} [Category.{w} C] (X : J ⥤ C)
    [HasColimit X] {κ : Cardinal.{w}} (hC : SatisfiesL C κ)
    (hX : ∀ j, IsPreaccessibleFor (coyoneda.obj (Opposite.op (X.obj j))) κ)
    (hJ : #(Σ (a b : J), a ⟶ b) ≤ κ) :
    IsPreaccessibleFor (coyoneda.obj (Opposite.op (colimit X))) κ := by
  have hJ' : #(Σ (a b : Jᵒᵖ), a ⟶ b) ≤ κ := by
    rw [Cardinal.mk_congr arrowsOpEquiv]
    exact hJ
  exact (isPreaccessibleFor_limit_of_types (X.op ⋙ coyoneda) hC (fun j ↦ hX j.unop) hJ').of_iso_types
    (coyonedaOpColimitIsoLimitCoyoneda X).symm

end SGA.SGA4.ExposeI
