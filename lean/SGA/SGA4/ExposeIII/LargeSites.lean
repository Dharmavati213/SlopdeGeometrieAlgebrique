/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeII.UniverseSites
import SGA.SGA4.ExposeIII.AdjointTriple
import SGA.SGA4.ExposeIII.InducedTopologies

/-!
# SGA 4 III 2.5, 3.4, 5.1, 5.2: more on large sites

* `pullbackCocontinuousIso`, `preservesFiniteLimits_sheafPullback`: III 2.5, last part. For `v` left adjoint to `u`, the inverse image along `v` is `u^s`,
  so `u^s` keeps finite limits.
* `isUSite_and_isCocontinuous_iff`: III 3.4 with the condition on sizes.
* `sieveEquiv`: III 5.1. The sieves of an object `Z` of `C/X` are the sieves of its source in `C`. `X` is any presheaf.
* `slice_isContinuous`, `slice_isCocontinuous`, `sliceTopology_eq_inducedTopology`,
  `mem_inducedTopology_slice_iff`, `mem_sliceTopology_map_iff`, `isUSite_slice`:
  III 5.2 (1)–(4) for any site, large or not.
-/

universe w w' v v₁ v₂ u u₁ u₂

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

section Adjoint

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (A : Type w) [Category.{w'} A] {v : C ⥤ D} {u : D ⥤ C} (adj : v ⊣ u) [v.IsCocontinuous J K] [u.IsContinuous K J]
  [∀ F : Cᵒᵖ ⥤ A, v.op.HasPointwiseRightKanExtension F] [HasWeakSheafify J A] [∀ F : Dᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]

/-- III.2.5, last part: let `v : C → D` be left adjoint to `u : D → C`, with `v` cocontinuous and `u` continuous. Then the inverse image `v^*` is `u^s`. -/
noncomputable def pullbackCocontinuousIso : v.sheafPullbackCocontinuous A J K ≅ u.sheafPullback A K J :=
  ((v.sheafAdjunctionPullbackCocontinuous A J K).ofNatIsoRight (pushforwardCocontinuousIso J K A adj)).leftAdjointUniq
    (u.sheafAdjunctionContinuous A K J)

include adj in
/-- III.2.5, last part: under the same conditions, `u^s` keeps finite limits. -/
theorem preservesFiniteLimits_sheafPullback [HasSheafify J A] [HasFiniteLimits A] : PreservesFiniteLimits (u.sheafPullback A K J) :=
  preservesFiniteLimits_of_natIso (pullbackCocontinuousIso J K A adj)

end Adjoint

section Sizes

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D)

/-- III.3.4: let `u : C → D` be a functor which keeps fibre products. Then (i) ⇔ (ii):
(i) a) every covering sieve of an object `u(X)` contains a covering family of arrows from objects of `C`, b) there is a small set `G` of objects of `C` such
that every object `u(X)` has a covering by objects of `u(G)`, by arrows that come from `C`;
(ii) the induced topology has a small generating set of objects, and `u` is continuous and cocontinuous for it. In SGA, `u` is the inclusion of a full
subcategory. -/
theorem isUSite_and_isCocontinuous_iff [HasPullbacks C] (u : C ⥤ D) [PreservesLimitsOfShape WalkingCospan u] :
    ((∀ ⦃X : C⦄ (T : Sieve (u.obj X)), T ∈ K (u.obj X) → (T.functorPullback u).functorPushforward u ∈ K (u.obj X)) ∧
      ∃ G : ObjectProperty C, ObjectProperty.Small.{w} G ∧ ∀ X : C, (ExposeII.sieveFrom G X).functorPushforward u ∈ K (u.obj X)) ↔
    (∃ G : ObjectProperty C, ObjectProperty.Small.{w} G ∧ ExposeII.IsTopologicallyGenerating (u.inducedTopology K) G) ∧
      u.IsContinuous (u.inducedTopology K) K ∧ u.IsCocontinuous (u.inducedTopology K) K := by
  rw [isCocontinuous_inducedTopology_iff]
  refine ⟨fun ⟨ha, G, hG, hb⟩ => ⟨⟨G, hG, fun X => (mem_inducedTopology_iff_functorPushforward u _).2 (hb X)⟩, inferInstance, ha⟩,
    fun ⟨⟨G, hG, hb⟩, _, ha⟩ => ⟨ha, G, hG, fun X => (mem_inducedTopology_iff_functorPushforward u _).1 (hb X)⟩⟩

end Sizes

section Slices

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (X : Cᵒᵖ ⥤ Type v)

/-- The functor `j_X : C/X → C`, `X` a presheaf. -/
abbrev sliceForget : CostructuredArrow (yoneda (C := C)) X ⥤ C :=
  CostructuredArrow.proj yoneda X

variable {X}

/-- An arrow of `C` to the source of an object of `C/X` is the image of an arrow of `C/X`. -/
def sliceLift (Z : CostructuredArrow (yoneda (C := C)) X) {W : C} (g : W ⟶ Z.left) :
    CostructuredArrow.mk (yoneda.map g ≫ Z.hom) ⟶ Z :=
  CostructuredArrow.homMk g rfl

/-- An arrow of `C/X` is the lift of its image. -/
theorem sliceLift_left {Y Z : CostructuredArrow (yoneda (C := C)) X} (f : Y ⟶ Z) :
    ∃ e : Y ≅ CostructuredArrow.mk (yoneda.map f.left ≫ Z.hom), e.hom ≫ sliceLift Z f.left = f ∧ e.hom.left = 𝟙 _ :=
  ⟨CostructuredArrow.isoMk (Iso.refl _) (by
    change yoneda.map (𝟙 _) ≫ yoneda.map f.left ≫ Z.hom = Y.hom
    rw [CategoryTheory.Functor.map_id, Category.id_comp, CostructuredArrow.w]),
    by ext; exact Category.id_comp _, rfl⟩

/-- A sieve contains an arrow of `C/X` iff it contains the lift of its image. -/
theorem mem_sliceLift_iff {Y Z : CostructuredArrow (yoneda (C := C)) X} (S : Sieve Z) (f : Y ⟶ Z) : S (sliceLift Z f.left) ↔ S f := by
  obtain ⟨e, he, -⟩ := sliceLift_left f
  refine ⟨fun h => he ▸ S.downward_closed h e.hom, fun h => ?_⟩
  have h' : e.inv ≫ f = sliceLift Z f.left := (Iso.inv_comp_eq e).2 he.symm
  exact h' ▸ S.downward_closed h e.inv

/-- The image in `C` of a sieve of `C/X`. -/
theorem mem_functorPushforward_slice_iff {Z : CostructuredArrow (yoneda (C := C)) X} (S : Sieve Z) {W : C} (g : W ⟶ Z.left) :
    S.functorPushforward (sliceForget X) g ↔ S (sliceLift Z g) := by
  refine ⟨?_, fun h => ⟨_, sliceLift Z g, 𝟙 W, h, (Category.id_comp g).symm⟩⟩
  rintro ⟨Y, f, k, hf, rfl⟩
  let Y' : CostructuredArrow (yoneda (C := C)) X := CostructuredArrow.mk (yoneda.map k ≫ Y.hom)
  have h : S (sliceLift Y k ≫ f) := S.downward_closed hf _
  rw [← mem_sliceLift_iff] at h
  exact h

/-- III.5.1: the sieves of an object `Z` of `C/X` are the sieves, in `C`, of the source of `Z`. -/
def sieveEquiv (Z : CostructuredArrow (yoneda (C := C)) X) : Sieve Z ≃o Sieve Z.left where
  toFun S := S.functorPushforward (sliceForget X)
  invFun T := T.functorPullback (sliceForget X)
  left_inv S := by
    ext Y f
    exact (mem_functorPushforward_slice_iff S f.left).trans (mem_sliceLift_iff S f)
  right_inv T := by
    ext W g
    exact mem_functorPushforward_slice_iff _ g
  map_rel_iff' {S S'} := by
    refine ⟨fun h Y f hf => ?_, fun h => Sieve.functorPushforward_monotone _ _ h⟩
    rw [← mem_sliceLift_iff, ← mem_functorPushforward_slice_iff] at hf ⊢
    exact h _ hf

/-- The image of a base change of a sieve of `C/X` is the base change of its image. -/
theorem functorPushforward_pullback_slice {Y Z : CostructuredArrow (yoneda (C := C)) X} (f : Y ⟶ Z) (S : Sieve Z) :
    (S.pullback f).functorPushforward (sliceForget X) = (S.functorPushforward (sliceForget X)).pullback f.left := by
  ext W g
  rw [mem_functorPushforward_slice_iff]
  change S (sliceLift Y g ≫ f) ↔ S.functorPushforward (sliceForget X) (g ≫ f.left)
  rw [mem_functorPushforward_slice_iff, ← mem_sliceLift_iff]
  rfl

variable (X)

/-- The topology of `C/X`: a sieve is covering iff its image in `C` is covering. -/
def sliceTopology : GrothendieckTopology (CostructuredArrow (yoneda (C := C)) X) where
  sieves Z := {S | S.functorPushforward (sliceForget X) ∈ J Z.left}
  top_mem' Z := by
    have : (⊤ : Sieve Z).functorPushforward (sliceForget X) = ⊤ := (sieveEquiv Z).map_top
    change _ ∈ J Z.left
    rw [this]
    exact J.top_mem _
  pullback_stable' Z Y S f hS := by
    change _ ∈ J Y.left
    rw [functorPushforward_pullback_slice]
    exact J.pullback_stable f.left hS
  transitive' Z S hS R hR := by
    refine J.transitive hS _ fun W g hg => ?_
    have h := hR ((mem_functorPushforward_slice_iff S g).1 hg)
    change _ ∈ J W at h
    rwa [functorPushforward_pullback_slice] at h

theorem mem_sliceTopology_iff (Z : CostructuredArrow (yoneda (C := C)) X) (S : Sieve Z) :
    S ∈ sliceTopology J X Z ↔ S.functorPushforward (sliceForget X) ∈ J Z.left :=
  Iff.rfl

/-- III.5.2 (2): the functor `j_X` is cocontinuous. -/
instance slice_isCocontinuous : (sliceForget X).IsCocontinuous (sliceTopology J X) J where
  cover_lift {Z T} hT := by
    have h : (T.functorPullback (sliceForget X)).functorPushforward (sliceForget X) = T := (sieveEquiv Z).right_inv T
    rw [mem_sliceTopology_iff, h]
    exact hT

/-- A sheaf on `C` gives a sheaf on `C/X`. -/
theorem isSheaf_slice (F : Cᵒᵖ ⥤ Type w) (hF : Presieve.IsSheaf J F) : Presieve.IsSheaf (sliceTopology J X) ((sliceForget X).op ⋙ F) := by
  intro Z S hS x hx
  let x' : Presieve.FamilyOfElements F (S.functorPushforward (sliceForget X)).arrows := fun W g hg =>
    x (sliceLift Z g) ((mem_functorPushforward_slice_iff S g).1 hg)
  have hx' : x'.Compatible := by
    intro Y₁ Y₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    have h := hx (Y₁ := CostructuredArrow.mk (yoneda.map f₁ ≫ Z.hom)) (Y₂ := CostructuredArrow.mk (yoneda.map f₂ ≫ Z.hom))
      (Z := CostructuredArrow.mk (yoneda.map (g₁ ≫ f₁) ≫ Z.hom))
      (CostructuredArrow.homMk g₁ (by simp))
      (CostructuredArrow.homMk g₂ (by
        change yoneda.map g₂ ≫ yoneda.map f₂ ≫ Z.hom = yoneda.map (g₁ ≫ f₁) ≫ Z.hom
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hcomm]))
      ((mem_functorPushforward_slice_iff S f₁).1 hf₁) ((mem_functorPushforward_slice_iff S f₂).1 hf₂)
      (by ext; exact hcomm)
    exact h
  have hfam (Y : CostructuredArrow (yoneda (C := C)) X) (f : Y ⟶ Z) (hf : S f) :
      x' f.left ((mem_functorPushforward_slice_iff S f.left).2 ((mem_sliceLift_iff S f).2 hf)) = x f hf := by
    obtain ⟨e, he, he'⟩ := sliceLift_left f
    have h := hx (𝟙 Y) e.hom hf ((mem_sliceLift_iff S f).2 hf) (by rw [Category.id_comp, he])
    have h₁ : ((sliceForget X).op ⋙ F).map (𝟙 Y).op (x f hf) = x f hf := by
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    have h₂ : ((sliceForget X).op ⋙ F).map e.hom.op (x (sliceLift Z f.left) ((mem_sliceLift_iff S f).2 hf)) =
        x (sliceLift Z f.left) ((mem_sliceLift_iff S f).2 hf) := by
      have hid (k : Y.left ⟶ Y.left) (hk : k = 𝟙 _) (a : F.obj (op Y.left)) : F.map k.op a = a := by
        subst hk
        rw [op_id, CategoryTheory.Functor.map_id]
        rfl
      exact hid e.hom.left he' _
    exact (h₂.symm.trans h.symm).trans h₁
  obtain ⟨t, ht, huniq⟩ := hF _ ((mem_sliceTopology_iff J X Z S).1 hS) x' hx'
  refine ⟨t, fun Y f hf => ?_, fun t' ht' => huniq t' fun W g hg => ?_⟩
  · exact (ht f.left ((mem_functorPushforward_slice_iff S f.left).2 ((mem_sliceLift_iff S f).2 hf))).trans (hfam Y f hf)
  · exact ht' (sliceLift Z g) ((mem_functorPushforward_slice_iff S g).1 hg)

/-- III.5.2 (2): the functor `j_X` is continuous. -/
instance slice_isContinuous : (sliceForget X).IsContinuous (sliceTopology J X) J where
  op_comp_isSheaf_of_types F := isSheaf_slice J X F.obj ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)

/-- III.5.2 (1): the topology of `C/X` defined by the images of sieves is the topology induced by `j_X`. -/
theorem sliceTopology_eq_inducedTopology : sliceTopology J X = (sliceForget X).inducedTopology J := by
  refine le_antisymm ((le_inducedTopology_iff (K := J) (sliceForget X) (sliceTopology J X)).2 inferInstance) fun Z S hS => ?_
  exact (coverPreserving_of_isContinuous ((sliceForget X).inducedTopology J) J (sliceForget X)).cover_preserve hS

/-- III.5.2 (1): a sieve of `C/X` covers for the topology induced by `j_X` iff its image in `C` covers. -/
theorem mem_inducedTopology_slice_iff (Z : CostructuredArrow (yoneda (C := C)) X) (S : Sieve Z) :
    S ∈ (sliceForget X).inducedTopology J Z ↔ S.functorPushforward (sliceForget X) ∈ J Z.left := by
  rw [← sliceTopology_eq_inducedTopology, mem_sliceTopology_iff]

/-- III.5.2 (3), for every site: let `m : Y → X` be a map of presheaves. The topology of `C/Y` is
also induced by `j_m : C/Y → C/X`: a sieve of `C/Y` covers iff its image in `C/X` does. -/
theorem mem_sliceTopology_map_iff {Y : Cᵒᵖ ⥤ Type v} (m : Y ⟶ X)
    (Z : CostructuredArrow (yoneda (C := C)) Y) (S : Sieve Z) :
    S ∈ sliceTopology J Y Z ↔
      S.functorPushforward (CostructuredArrow.map m) ∈
        sliceTopology J X ((CostructuredArrow.map m).obj Z) := by
  rw [mem_sliceTopology_iff, mem_sliceTopology_iff]
  exact Iff.of_eq (congrArg (· ∈ J Z.left) (Sieve.functorPushforward_comp
    (CostructuredArrow.map m) (sliceForget X) S))

variable {J} in
/-- III.5.2 (4): if `C` is a `𝒰`-site, then `C/X` is one, for every presheaf `X`. -/
theorem isUSite_slice (hJ : ExposeII.IsUSite J) : ExposeII.IsUSite (sliceTopology J X) := by
  obtain ⟨P, hP, hgen⟩ := hJ
  let Q : ObjectProperty (CostructuredArrow (yoneda (C := C)) X) :=
    ObjectProperty.ofObj fun y : Σ Y : Subtype P, X.obj (op Y.1) => CostructuredArrow.mk (yonedaEquiv.symm y.2)
  refine ⟨Q, ?_, fun Z => ?_⟩
  · have : Small.{v} (Subtype P) := hP
    infer_instance
  · rw [mem_sliceTopology_iff]
    refine J.superset_covering ?_ (hgen Z.left)
    rintro W _ ⟨Y, a, b, hb, rfl⟩
    refine (Sieve.functorPushforward _ _).downward_closed ?_ a
    rw [mem_functorPushforward_slice_iff]
    have hQ (φ : yoneda.obj Y ⟶ X) : Q (CostructuredArrow.mk φ) := by
      obtain ⟨y, rfl⟩ := yonedaEquiv.symm.surjective φ
      exact ObjectProperty.ofObj_apply (fun y : Σ Y : Subtype P, X.obj (op Y.1) => CostructuredArrow.mk (yonedaEquiv.symm y.2)) ⟨⟨Y, hb⟩, y⟩
    exact ⟨_, 𝟙 _, sliceLift Z b, hQ _, Category.id_comp _⟩

end Slices

end SGA.SGA4.ExposeIII
