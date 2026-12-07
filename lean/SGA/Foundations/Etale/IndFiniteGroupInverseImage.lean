/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroup
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.Foundations.Etale.TorsorHomLift

/-!
# The inverse image of an ind-finite sheaf of groups

* `SectionMap.IsInverseImage.exists_finite_set`: finitely many sections of an inverse image come, near a point, from sections over one étale scheme.
* `IsIndFiniteGroup.inverseImage`: the inverse image of an ind-finite sheaf of groups is ind-finite.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X X' : Scheme.{u}} {m : X' ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {Φ : SectionMap m (F ⋙ CategoryTheory.forget GrpCat) (F' ⋙ CategoryTheory.forget GrpCat)}

/-- Finitely many sections of an inverse image come, near a point, from sections over the same étale scheme. -/
lemma SectionMap.IsInverseImage.exists_finite_set (H : Φ.IsInverseImage) {U : X'.Etale} {s : Set (F'.obj (op U))} (hs : s.Finite) (z : U.left) :
    ∃ (V : X'.Etale) (a : V ⟶ U) (z₁ : V.left) (W : X.Etale) (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (t : Set (F.obj (op W))),
      a.left z₁ = z ∧ t.Finite ∧ ∀ x ∈ s, ∃ y ∈ t, F'.map a.op x = Φ.gapp k hk y := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨U, 𝟙 U, z, Etale.top X, U.hom ≫ m, Category.comp_id _, ∅, rfl, Set.finite_empty, fun x hx ↦ hx.elim⟩
  | insert _ _ ih =>
    rename_i x s _ _
    obtain ⟨V, a, z₁, W, k, hk, t, hz, ht, h⟩ := ih
    obtain ⟨V₂, a₂, W₂, k₂, hk₂, y, ⟨z₂, hz₂⟩, hy⟩ := H.exists_local V (F'.map a.op x) z₁
    have h₁ := Etale.comp_hom_eq a₂ hk
    let l := Etale.overProdLift _ h₁ _ hk₂
    have hl := Etale.overProdLift_hom _ h₁ _ hk₂
    have hl₁ : l ≫ (Etale.fibreFst W W₂).left = a₂.left ≫ k := Etale.overProdLift_fst _ h₁ _ hk₂
    have hl₂ : l ≫ (Etale.fibreSnd W W₂).left = k₂ := Etale.overProdLift_snd _ h₁ _ hk₂
    refine ⟨V₂, a₂ ≫ a, z₂, Etale.fibreProd W W₂, l, hl, insert (F.map (Etale.fibreSnd W W₂).op y) (F.map (Etale.fibreFst W W₂).op '' t), ?_,
      (ht.image _).insert _, ?_⟩
    · change (a₂.left ≫ a.left) z₂ = z
      rw [Scheme.Hom.comp_apply, hz₂, hz]
    · rintro x' (rfl | hx')
      · refine ⟨_, Set.mem_insert _ _, ?_⟩
        refine Eq.trans ?_ (hy.trans (Φ.app_map l hl (Etale.fibreSnd W W₂) k₂ hk₂ hl₂ y).symm)
        exact Functor.map_comp_apply F' a.op a₂.op x'
      · obtain ⟨y', hy', e⟩ := h x' hx'
        refine ⟨_, Set.mem_insert_of_mem _ ⟨y', hy', rfl⟩, ?_⟩
        refine Eq.trans ?_ (Φ.map_app_eq k hk a₂ (Etale.fibreFst W W₂) l hl hl₁ y')
        exact (Functor.map_comp_apply F' a.op a₂.op x').trans (congrArg (F'.map a₂.op) e)

/-- The inverse image of an ind-finite sheaf of groups is ind-finite. -/
theorem IsIndFiniteGroup.inverseImage (h : IsIndFiniteGroup F) (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) : IsIndFiniteGroup F' := by
  intro U s hs z
  obtain ⟨V, a, z₁, W, k, hk, t, hz, ht, hst⟩ := H.exists_finite_set hs z
  obtain ⟨W₁, b, ⟨y, hy⟩, hfin⟩ := h W t ht (k z₁)
  obtain ⟨V₁, a₁, k₁, z₂, hk₁, hkb, hz₂, -⟩ := Etale.exists_lift_of_apply_eq k hk b z₁ y hy
  refine ⟨V₁, a₁ ≫ a, ⟨z₂, ?_⟩, ?_⟩
  · change (a₁.left ≫ a.left) z₂ = z
    rw [Scheme.Hom.comp_apply, hz₂, hz]
  let ψ : F.obj (op W₁) →* F'.obj (op V₁) := MonoidHom.mk' (fun g ↦ Φ.gapp k₁ hk₁ g) fun g g' ↦ hΦ k₁ hk₁ g g'
  have hle : Subgroup.closure (F'.map (a₁ ≫ a).op '' s) ≤ (Subgroup.closure (F.map b.op '' t)).map ψ := by
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y', hy', e⟩ := hst x hx
    refine ⟨F.map b.op y', ⟨y', hy', rfl⟩, ?_⟩
    have e₁ : F'.map a₁.op (Φ.gapp k hk y') = Φ.gapp k₁ hk₁ (F.map b.op y') := Φ.map_app_eq k hk a₁ b k₁ hk₁ hkb y'
    refine Eq.trans e₁.symm ?_
    rw [← e]
    exact (Functor.map_comp_apply F' a.op a₁.op x).symm
  have : Finite ((Subgroup.closure (F.map b.op '' t)).map ψ) := by
    have : ((Subgroup.closure (F.map b.op '' t)).map ψ : Set (F'.obj (op V₁))).Finite := by
      rw [Subgroup.coe_map]
      exact Set.Finite.image _ (Set.toFinite _)
    exact this.to_subtype
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end AlgebraicGeometry.Scheme
