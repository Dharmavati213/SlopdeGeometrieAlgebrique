/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.StratumTorsors

/-!
# SGA 1, Exposé XIII, 2.4 2): charts of sheaves of groups

* `StratumChart.restrict`: the restriction of a chart to an étale neighbourhood.
* `StratumChart.exists_isGroup`: near each point over `T`, the elements of a chart of a sheaf of groups form a group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X U : Scheme.{u}} {i : U ⟶ X} {V : U.Etale}

namespace StratumChart

section Restrict

variable {A : Sheaf U.smallEtaleTopology (Type u)} {W₀ : X.Etale} (C : StratumChart i V A W₀) {W : X.Etale} (b : W ⟶ W₀)

/-- The restriction of a chart. -/
noncomputable def restrict : StratumChart i V A W where
  S := Set.range fun s : C.S ↦ A.obj.map ((overCover i V).map b).op s.1
  finS := by
    have hS : Finite C.S := C.finS
    exact Set.finite_range _
  goodS p := IsGoodAt.range (IsGoodAt.map ((overCover i V).map b) (C.goodS _))
  L := {n | n ≫ overCoverSnd i V W = overCoverSnd i V W ∧ ∃ m ∈ C.L, n ≫ (overCover i V).map b = (overCover i V).map b ≫ m}
  finL := by
    have hL : Finite C.L := C.finL
    let L' : Set ((overCover i V).obj W ⟶ (overCover i V).obj W) :=
      {n | n ≫ overCoverSnd i V W = overCoverSnd i V W ∧ ∃ m ∈ C.L, n ≫ (overCover i V).map b = (overCover i V).map b ≫ m}
    choose f hf hf' using fun n : L' ↦ n.2.2
    have hfin : Finite L' := Finite.of_injective (fun n ↦ (⟨f n, hf n⟩ : C.L)) fun n n' h ↦ Subtype.ext
      (overCover_hom_ext' i V b (n.2.1.trans n'.2.1.symm) ((hf' n).trans ((congrArg (fun m : C.L ↦ (overCover i V).map b ≫ m.1) h).trans (hf' n').symm)))
    exact Set.toFinite L'
  comp_snd l hl := hl.1
  cover Z c d hcd z := by
    obtain ⟨m, hm, N, k, hk, h⟩ := C.cover (c ≫ (overCover i V).map b) (d ≫ (overCover i V).map b) (by
      rw [Category.assoc, Category.assoc, overCover_map_snd, reassoc_of% hcd]) z
    obtain ⟨n, hn, hnb⟩ := C.exists_lift hm b
    refine ⟨n, ⟨hn, m, hm, hnb⟩, N, k, hk, overCover_hom_ext' i V b ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, Category.assoc, hn, hcd]
    · rw [Category.assoc, Category.assoc, Category.assoc, hnb, h, Category.assoc]
  uniq Z a hZ l hl l' hl' h := by
    obtain ⟨hl₁, m, hm, hl₂⟩ := hl
    obtain ⟨hl'₁, m', hm', hl'₂⟩ := hl'
    have hmm : m = m' := C.uniq (a ≫ (overCover i V).map b) hZ m hm m' hm' (by
      rw [Category.assoc, Category.assoc, ← hl₂, ← hl'₂, ← Category.assoc, ← Category.assoc, h])
    exact overCover_hom_ext' i V b (hl₁.trans hl'₁.symm) (by rw [hl₂, hl'₂, hmm])
  map_mem l hl := by
    obtain ⟨hl₁, m, hm, hl₂⟩ := hl
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨A.obj.map m.op s.1, C.map_mem m hm _ s.2⟩, ?_⟩
    change A.obj.map ((overCover i V).map b).op (A.obj.map m.op s.1) = A.obj.map l.op (A.obj.map ((overCover i V).map b).op s.1)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl₂]
  comp_mem l hl l' hl' := by
    obtain ⟨hl₁, m, hm, hl₂⟩ := hl
    obtain ⟨hl'₁, m', hm', hl'₂⟩ := hl'
    refine ⟨by rw [Category.assoc, hl'₁, hl₁], m ≫ m', C.comp_mem m hm m' hm', ?_⟩
    rw [Category.assoc, hl'₂, ← Category.assoc, hl₂, Category.assoc]

end Restrict

variable {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)} {W₀ : X.Etale}
  (C : StratumChart i V (groupSheaf hF) W₀) [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] {T : Set X}
  (hT : IsConnectedAlong (V.hom ≫ i) T)

include C hT in
/-- Near each point over `T`, the elements of a chart of a sheaf of groups form a group. -/
theorem exists_isGroup (w : W₀.left) (hw : W₀.hom w ∈ T) : ∃ (W : X.Etale) (a : W ⟶ W₀) (C' : StratumChart i V (groupSheaf hF) W),
    w ∈ Set.range a.left ∧ C'.IsGroup := by
  have hS : Finite C.S := C.finS
  let y : Option (C.S × C.S) → F.obj (op ((overCover i V).obj W₀))
    | none => 1
    | some (s, s') => C.gval s * C.gval s'
  obtain ⟨W, a, ha, h⟩ := exists_common_nbhd (J := Option (C.S × C.S))
    (P := fun j W a ↦ ∃ s : C.S, F.map ((overCover i V).map a).op (y j) = F.map ((overCover i V).map a).op (C.gval s)) w
    (by
      rintro j W W' a k ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [Functor.map_comp, op_comp, Functor.map_comp_apply, hs, ← Functor.map_comp_apply])
    (fun j ↦ by
      obtain ⟨s, W, a, ha, hs⟩ := hT.exists_eq_nbhd C.goodS (𝟙 W₀) w hw (y j)
      refine ⟨W, a, ha, s, ?_⟩
      rw [Category.comp_id] at hs
      exact hs)
  refine ⟨W, a, C.restrict a, ha, ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs⟩ := h none
    have h₁ : F.map ((overCover i V).map a).op (y none) = 1 := map_one (F.map ((overCover i V).map a).op).hom
    exact ⟨s, hs.symm.trans h₁⟩
  · rintro _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
    obtain ⟨t, ht⟩ := h (some (s, s'))
    have h₁ : F.map ((overCover i V).map a).op (y (some (s, s'))) =
        F.map ((overCover i V).map a).op (C.gval s) * F.map ((overCover i V).map a).op (C.gval s') :=
      map_mul (F.map ((overCover i V).map a).op).hom _ _
    exact ⟨t, ht.symm.trans h₁⟩

end StratumChart

end SGA.SGA1.ExposeXIII
