/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageMap
import SGA.Foundations.Etale.RepresentableGluing

/-!
# Sections of an inverse image over a quasi-compact étale scheme

Let `A'` be the inverse image of a sheaf of sets `A` along `m : T' ⟶ T` (`IsInverseImageMap`), and `K` a quasi-compact étale
scheme over `T'`.

* `Etale.coprod`: the disjoint union of a family of étale schemes; the sections of a sheaf on it can be glued
  (`Etale.exists_section_coprod`).
* `IsInverseImageMap.exists_cover`: a section of `A'` over `K` comes from one section of `A` over one affine étale scheme, on
  an étale cover of `K`.
* `IsInverseImageMap.exists_cover_map_eq`: if two sections of `A` have the same image over `K`, they are equal on one affine
  étale scheme, through which an étale cover of `K` factors.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {T T' : Scheme.{u}}

section Coprod

variable {ι : Type u} (W : ι → T.Etale)

instance etale_sigmaDesc_hom : Etale (Sigma.desc fun i ↦ (W i).hom) :=
  IsZariskiLocalAtSource.sigmaDesc fun i ↦ (W i).prop

/-- The disjoint union of a family of étale schemes over `T`. -/
def Etale.coprod : T.Etale := Etale.mk (Sigma.desc fun i ↦ (W i).hom)

/-- The inclusions. -/
def Etale.coprodι (i : ι) : W i ⟶ Etale.coprod W :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i ↦ (W i).left) i) (Sigma.ι_desc _ _)

lemma Etale.exists_coprodι_eq (x : (Etale.coprod W).left) : ∃ i v, (Etale.coprodι W i).left v = x :=
  exists_sigmaι_eq (W := fun i ↦ (W i).left) x

/-- The map from a disjoint union. -/
def Etale.coprodDesc {V : T.Etale} (a : ∀ i, W i ⟶ V) : Etale.coprod W ⟶ V :=
  MorphismProperty.Over.homMk (Sigma.desc fun i ↦ (a i).left) (by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Sigma.ι_desc_assoc]
    exact (MorphismProperty.Over.w (a i)).trans (Sigma.ι_desc (fun i ↦ (W i).hom) i).symm)

lemma Etale.coprodι_desc {V : T.Etale} (a : ∀ i, W i ⟶ V) (i : ι) :
    Etale.coprodι W i ≫ Etale.coprodDesc W a = a i :=
  MorphismProperty.Over.Hom.ext (Sigma.ι_desc _ _)

lemma Etale.isAffine_coprod [Finite ι] (h : ∀ i, IsAffine (W i).left) : IsAffine (Etale.coprod W).left :=
  inferInstanceAs (IsAffine (∐ fun i ↦ (W i).left : Scheme.{u}))

/-- Sections on the pieces of a disjoint union can be glued. -/
lemma Etale.exists_section_coprod (A : Sheaf T.smallEtaleTopology (Type u)) (x : ∀ i, A.obj.obj (op (W i))) :
    ∃ t : A.obj.obj (op (Etale.coprod W)), ∀ i, A.obj.map (Etale.coprodι W i).op t = x i := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  have hcov : Sieve.ofArrows _ (Etale.coprodι W) ∈ T.smallEtaleTopology _ := by
    rw [ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨i, y, hy⟩ := Etale.exists_coprodι_eq W x
      exact Set.mem_iUnion.2 ⟨i, y, hy⟩
  have hS := (Presieve.isSheafFor_iff_generate _).2 (hA _ hcov)
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hS x (fun i j Z gi gj h ↦ by
    have h' : gi.left ≫ Sigma.ι (fun i ↦ (W i).left) i = gj.left ≫ Sigma.ι (fun i ↦ (W i).left) j :=
      congrArg (fun k ↦ k.left) h
    by_cases hij : i = j
    · subst hij
      have : gi = gj := MorphismProperty.Over.Hom.ext ((cancel_mono _).1 h')
      rw [this]
    · have : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne ⟨h'⟩ hij
      exact (subsingleton_obj_of_isEmpty A).elim _ _)
  exact ⟨t, ht⟩

end Coprod

lemma etale_etaleHom_left {W V : T.Etale} (a : V ⟶ W) : Etale a.left := by
  have hWe : Etale W.hom := W.prop
  have hVe : Etale (a.left ≫ W.hom) := by
    have e : a.left ≫ W.hom = V.hom := MorphismProperty.Over.w a
    rw [e]; exact V.prop
  exact Etale.of_comp a.left W.hom

/-- An affine open neighbourhood of a point of an étale scheme. -/
lemma Etale.exists_isAffine_nbhd (W : T.Etale) (w : W.left) :
    ∃ (V : T.Etale) (a : V ⟶ W), IsAffine V.left ∧ w ∈ Set.range a.left := by
  obtain ⟨O, hO, hw, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) trivial
  have hWe : Etale W.hom := W.prop
  exact ⟨Etale.mk (O.ι ≫ W.hom), MorphismProperty.Over.homMk O.ι rfl, hO, ⟨w, hw⟩, rfl⟩

/-- A quasi-compact étale scheme with étale schemes over it whose images cover is covered by the disjoint union of finitely
many of them. -/
lemma Etale.exists_finite_cover {K : T.Etale} (hK : CompactSpace K.left) {ι : Type u} (V : ι → T.Etale)
    (a : ∀ i, V i ⟶ K) (h : ∀ k : K.left, ∃ i, k ∈ Set.range (a i).left) :
    ∃ t : Set ι, t.Finite ∧ Surjective (Etale.coprodDesc (fun i : t ↦ V i.1) fun i ↦ a i.1).left := by
  have ho (i : ι) : IsOpen (Set.range (a i).left) := by
    have := etale_etaleHom_left (a i)
    exact (a i).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ Set.range (a i).left) ho
    fun k _ ↦ Set.mem_iUnion.2 (h k)
  refine ⟨t, t.finite_toSet, ⟨fun k ↦ ?_⟩⟩
  obtain ⟨i, hi, v, hv⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ k))
  refine ⟨(Etale.coprodι (fun i : (t : Set ι) ↦ V i.1) ⟨i, hi⟩).left v, ?_⟩
  refine Eq.trans ?_ hv
  have h₁ := congrArg (fun b ↦ b.left)
    (Etale.coprodι_desc (fun i : (t : Set ι) ↦ V i.1) (fun i ↦ a i.1) ⟨i, hi⟩)
  exact congr($h₁ v)

namespace IsInverseImageMap

variable {m : T' ⟶ T} {A : Sheaf T.smallEtaleTopology (Type u)} {A' : T'.Etaleᵒᵖ ⥤ Type u}
  (hA' : Presieve.IsSheaf T'.smallEtaleTopology A')
  {α : ∀ W : T.Etale, A.obj.obj (op W) → A'.obj (op ((Etale.pullback m).obj W))}
  (H : IsInverseImageMap m A.obj A' α)

include H

include hA' in
/-- A section of the inverse image over a quasi-compact étale scheme comes from a section over one affine étale scheme, on a
cover. -/
theorem exists_cover {K : T'.Etale} (hK : CompactSpace K.left) (x' : A'.obj (op K)) :
    ∃ (V : T'.Etale) (a : V ⟶ K) (W : T.Etale) (k : V ⟶ (Etale.pullback m).obj W) (x : A.obj.obj (op W)),
      IsAffine V.left ∧ IsAffine W.left ∧ Surjective a.left ∧ A'.map a.op x' = A'.map k.op (α W x) := by
  have key (p : K.left) : ∃ (V : T'.Etale) (a : V ⟶ K) (W : T.Etale) (k : V ⟶ (Etale.pullback m).obj W)
      (x : A.obj.obj (op W)), IsAffine V.left ∧ IsAffine W.left ∧ p ∈ Set.range a.left ∧
        A'.map a.op x' = A'.map k.op (α W x) := by
    obtain ⟨V, a, W, k, x, ⟨v, hv⟩, hx⟩ := H.exists_local K x' p
    obtain ⟨W₁, b, hW₁, w, hw⟩ := Etale.exists_isAffine_nbhd W (pullback.fst W.hom m (k.left v))
    obtain ⟨V₁, c, l, ⟨v₁, hv₁⟩, hl⟩ := exists_etale_lift_of_left_eq k b v w hw
    obtain ⟨V₂, d, hV₂, v₂, hv₂⟩ := Etale.exists_isAffine_nbhd V₁ v₁
    refine ⟨V₂, d ≫ c ≫ a, W₁, d ≫ l, A.obj.map b.op x, hV₂, hW₁, ⟨v₂, ?_⟩, ?_⟩
    · refine (Scheme.Hom.comp_apply d.left (c ≫ a).left v₂).trans ((congrArg _ hv₂).trans ?_)
      exact (Scheme.Hom.comp_apply c.left a.left v₁).trans ((congrArg _ hv₁).trans hv)
    · rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx, ← H.naturality, op_comp,
        Functor.map_comp_apply]
      exact congrArg (A'.map d.op) (map_map_eq_of_comp_eq hl.symm _)
  choose V a W k x hV hW ha hx using key
  obtain ⟨t, ht, hts⟩ := Etale.exists_finite_cover hK V a fun p ↦ ⟨p, ha p⟩
  have : Finite t := ht.to_subtype
  let V₀ : t → T'.Etale := fun p ↦ V p.1
  let W₀ : t → T.Etale := fun p ↦ W p.1
  obtain ⟨x₀, hx₀⟩ := Etale.exists_section_coprod W₀ A fun p ↦ x p.1
  let k₀ : Etale.coprod V₀ ⟶ (Etale.pullback m).obj (Etale.coprod W₀) :=
    Etale.coprodDesc V₀ fun p ↦ k p.1 ≫ (Etale.pullback m).map (Etale.coprodι W₀ p)
  refine ⟨Etale.coprod V₀, Etale.coprodDesc V₀ fun p ↦ a p.1, Etale.coprod W₀, k₀, x₀,
    Etale.isAffine_coprod V₀ fun p ↦ hV p.1, Etale.isAffine_coprod W₀ fun p ↦ hW p.1, hts, ?_⟩
  have hcov : Sieve.ofArrows _ (Etale.coprodι V₀) ∈ T'.smallEtaleTopology _ := by
    rw [ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨i, y, hy⟩ := Etale.exists_coprodι_eq V₀ x
      exact Set.mem_iUnion.2 ⟨i, y, hy⟩
  refine ((Presieve.isSheafFor_iff_generate _).2 (hA' _ hcov)).isSeparatedFor.ext ?_
  rintro _ _ ⟨p⟩
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Etale.coprodι_desc,
    Etale.coprodι_desc, hx, op_comp, Functor.map_comp_apply, H.naturality, hx₀]

/-- If two sections of `A` become equal over a quasi-compact étale scheme, they are equal on one affine étale scheme, through
which a cover factors. -/
theorem exists_cover_map_eq {W : T.Etale} {x y : A.obj.obj (op W)} {K : T'.Etale} (hK : CompactSpace K.left)
    (k : K ⟶ (Etale.pullback m).obj W) (h : A'.map k.op (α W x) = A'.map k.op (α W y)) :
    ∃ (V : T'.Etale) (a : V ⟶ K) (N : T.Etale) (b : N ⟶ W) (l : V ⟶ (Etale.pullback m).obj N),
      IsAffine N.left ∧ Surjective a.left ∧ l ≫ (Etale.pullback m).map b = a ≫ k ∧
        A.obj.map b.op x = A.obj.map b.op y := by
  have key (p : K.left) : ∃ (V : T'.Etale) (a : V ⟶ K) (N : T.Etale) (b : N ⟶ W)
      (l : V ⟶ (Etale.pullback m).obj N), IsAffine N.left ∧ p ∈ Set.range a.left ∧
        l ≫ (Etale.pullback m).map b = a ≫ k ∧ A.obj.map b.op x = A.obj.map b.op y := by
    obtain ⟨V, a, N, b, l, ⟨v, hv⟩, hl, hxy⟩ := H.exists_map_eq k h p
    obtain ⟨N₁, c, hN₁, n, hn⟩ := Etale.exists_isAffine_nbhd N (pullback.fst N.hom m (l.left v))
    obtain ⟨V₁, d, l₁, ⟨v₁, hv₁⟩, hl₁⟩ := exists_etale_lift_of_left_eq l c v n hn
    refine ⟨V₁, d ≫ a, N₁, c ≫ b, l₁, hN₁, ⟨v₁, ?_⟩, ?_, ?_⟩
    · exact (Scheme.Hom.comp_apply d.left a.left v₁).trans ((congrArg _ hv₁).trans hv)
    · rw [Functor.map_comp, reassoc_of% hl₁, hl, Category.assoc]
    · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hxy]
  choose V a N b l hN ha hl hxy using key
  obtain ⟨t, ht, hts⟩ := Etale.exists_finite_cover hK V a fun p ↦ ⟨p, ha p⟩
  have : Finite t := ht.to_subtype
  let V₀ : t → T'.Etale := fun p ↦ V p.1
  let N₀ : t → T.Etale := fun p ↦ N p.1
  let b₀ : Etale.coprod N₀ ⟶ W := Etale.coprodDesc N₀ fun p ↦ b p.1
  let l₀ : Etale.coprod V₀ ⟶ (Etale.pullback m).obj (Etale.coprod N₀) :=
    Etale.coprodDesc V₀ fun p ↦ l p.1 ≫ (Etale.pullback m).map (Etale.coprodι N₀ p)
  have hA := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  refine ⟨Etale.coprod V₀, Etale.coprodDesc V₀ fun p ↦ a p.1, Etale.coprod N₀, b₀, l₀,
    Etale.isAffine_coprod N₀ fun p ↦ hN p.1, hts, ?_, ?_⟩
  · refine MorphismProperty.Over.Hom.ext (Sigma.hom_ext _ _ fun p ↦ ?_)
    have h₁ : Etale.coprodι V₀ p ≫ l₀ ≫ (Etale.pullback m).map b₀ =
        Etale.coprodι V₀ p ≫ (Etale.coprodDesc V₀ fun p ↦ a p.1) ≫ k := by
      rw [← Category.assoc, ← Category.assoc, Etale.coprodι_desc, Etale.coprodι_desc, Category.assoc, ← Functor.map_comp,
        Etale.coprodι_desc, hl]
    exact congrArg (fun r ↦ r.left) h₁
  · have hcov : Sieve.ofArrows _ (Etale.coprodι N₀) ∈ T.smallEtaleTopology _ := by
      rw [ofArrows_mem_smallEtaleTopology_iff]
      exact Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨i, y, hy⟩ := Etale.exists_coprodι_eq N₀ x
        exact Set.mem_iUnion.2 ⟨i, y, hy⟩
    refine ((Presieve.isSheafFor_iff_generate _).2 (hA _ hcov)).isSeparatedFor.ext ?_
    rintro _ _ ⟨p⟩
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, Etale.coprodι_desc, hxy]

end IsInverseImageMap

end AlgebraicGeometry.Scheme
