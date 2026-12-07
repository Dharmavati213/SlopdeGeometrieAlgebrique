/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageGroup
import SGA.Foundations.Etale.InverseImageTorsor

/-!
# Maps out of an inverse image

* `IsInverseImageMap.exists_groupHom`: a family of group homomorphisms `G(W) → B'(W ×_T T')` extends to the inverse image of
  the sheaf of groups `G`.
* `IsInverseImageMap.groupHom_injective`: the map of inverse images defined by an injective map is injective.
* `Torsor.exists_equivariant_extension`: to define an equivariant map from a torsor `P` to a sheaf with an action, it is
  enough to define it on local sections of `P`.
-/

universe w v u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ GrpCat.{w}} (P : Torsor J G)
  {A : Cᵒᵖ ⥤ Type w} (hA : Presieve.IsSheaf J A) (act : ∀ U : C, G.obj (op U) → A.obj (op U) → A.obj (op U))
  (act_mul : ∀ (U : C) (g g' : G.obj (op U)) (a : A.obj (op U)), act U (g * g') a = act U g (act U g' a))
  (act_map : ∀ {U V : C} (f : V ⟶ U) (g : G.obj (op U)) (a : A.obj (op U)),
    A.map f.op (act U g a) = act V (G.map f.op g) (A.map f.op a))
  {B : Cᵒᵖ ⥤ Type w} (ι : B ⟶ P.obj) (θ : B ⟶ A)
  (hB : ∀ U : C, ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → Nonempty (B.obj (op V)))
  (hθ : ∀ (U : C) (g : G.obj (op U)) (x y : B.obj (op U)), ι.app _ y = g • ι.app _ x → θ.app _ y = act U g (θ.app _ x))

include hA act_mul act_map hB hθ in
/-- Let `P` be a torsor under `G`, `B ⟶ P` a presheaf which locally has sections, and `A` a sheaf with an action of `G`. A
map `B ⟶ A` such that `θ(y) = g θ(x)` if `y = g x` in `P` extends to an equivariant map `P ⟶ A`. -/
theorem exists_equivariant_extension : ∃ Θ : P.obj ⟶ A,
    (∀ (U : C) (x : B.obj (op U)), Θ.app _ (ι.app _ x) = θ.app _ x) ∧
      ∀ (U : C) (g : G.obj (op U)) (p : P.obj.obj (op U)), Θ.app _ (g • p) = act U g (Θ.app _ p) := by
  have key {U : C} (p : P.obj.obj (op U)) : ∃! a : A.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (x : B.obj (op V)),
      A.map f.op a = act V (P.diff (ι.app _ x) (P.obj.map f.op p)) (θ.app _ x) := by
    obtain ⟨S, hS, hne⟩ := hB U
    have hindep {V : C} (p : P.obj.obj (op V)) (x y : B.obj (op V)) :
        act V (P.diff (ι.app _ x) p) (θ.app _ x) = act V (P.diff (ι.app _ y) p) (θ.app _ y) := by
      rw [hθ V (P.diff (ι.app _ x) (ι.app _ y)) x y (P.diff_smul _ _).symm, ← act_mul, P.diff_mul_diff]
    have hnat {V W : C} (f : W ⟶ V) (p : P.obj.obj (op V)) (x : B.obj (op V)) :
        A.map f.op (act V (P.diff (ι.app _ x) p) (θ.app _ x)) =
          act W (P.diff (ι.app _ (B.map f.op x)) (P.obj.map f.op p)) (θ.app _ (B.map f.op x)) := by
      rw [act_map, P.map_diff, NatTrans.naturality_apply, NatTrans.naturality_apply]
    let x (V : C) (f : V ⟶ U) (hf : S f) : B.obj (op V) := (hne f hf).some
    obtain ⟨a, ha, hau⟩ := hA S hS
      (fun V f hf ↦ act V (P.diff (ι.app _ (x V f hf)) (P.obj.map f.op p)) (θ.app _ (x V f hf)))
      fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ by
        change A.map g₁.op (act _ _ _) = A.map g₂.op (act _ _ _)
        rw [hnat, hnat, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, w]
        exact hindep _ _ _
    refine ⟨a, fun V f y ↦ ?_, fun b hb ↦ hau b fun V f hf ↦ hb f _⟩
    refine (hA _ (J.pullback_stable f hS)).isSeparatedFor.ext fun W g hg ↦ ?_
    have hg' : S (g ≫ f) := hg
    have h₁ : A.map (g ≫ f).op a = _ := ha (g ≫ f) hg'
    rw [← Functor.map_comp_apply, ← op_comp, h₁, hnat, ← Functor.map_comp_apply, ← op_comp]
    exact hindep _ _ _
  choose Θ hΘ hΘu using fun (U : C) (p : P.obj.obj (op U)) ↦ key p
  refine ⟨{ app := fun U ↦ ↾fun p ↦ Θ U.unop p, naturality := fun U V f ↦ ?_ }, fun U x ↦ ?_, fun U g p ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    change Θ V.unop (P.obj.map f p) = A.map f (Θ U.unop p)
    refine (hΘu V.unop (P.obj.map f p) _ fun W h x ↦ ?_).symm
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact hΘ U.unop p (h ≫ f.unop) x
  · change Θ U (ι.app _ x) = θ.app _ x
    have h := hΘ U (ι.app _ x) (𝟙 U) x
    rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
    refine h.trans ?_
    change act U (P.diff (ι.app _ x) (ι.app _ x)) (θ.app _ x) = _
    exact (hθ U _ x x (P.diff_smul _ _).symm).symm
  · change Θ U (g • p) = act U g (Θ U p)
    refine (hΘu U (g • p) _ fun V f x ↦ ?_).symm
    rw [act_map, hΘ U p f x, ← act_mul, P.map_smul', P.diff_smul_right]

end CategoryTheory.Torsor

namespace AlgebraicGeometry.Scheme.IsInverseImageMap

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {G B : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' B' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {α : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}

/-- A family of group homomorphisms to a sheaf extends to the inverse image. -/
theorem exists_groupHom (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat))
    (hB' : Presieve.IsSheaf T'.smallEtaleTopology (B' ⋙ CategoryTheory.forget GrpCat))
    (H : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)
      fun W g ↦ α W g)
    (β : ∀ W : T.Etale, G.obj (op W) →* B'.obj (op ((Etale.pullback m).obj W)))
    (hβ : ∀ ⦃W W' : T.Etale⦄ (q : W' ⟶ W) (x : G.obj (op W)),
      B'.map ((Etale.pullback m).map q).op (β W x) = β W' (G.map q.op x)) :
    ∃ φ : G' ⟶ B', ∀ (W : T.Etale) (g : G.obj (op W)), φ.app _ (α W g) = β W g := by
  let H₁ : IsInverseImageMap m (PresheafOfGroups.toSheaf G hG).obj (PresheafOfGroups.toSheaf G' hG').obj
    (fun W g ↦ α W g) := H
  let b : PresheafOfGroups.toSheaf G hG ⟶ (etalePushforward m).obj (PresheafOfGroups.toSheaf B' hB') :=
    ObjectProperty.homMk (P := Presheaf.IsSheaf _)
      { app W := ↾fun x ↦ β W.unop x
        naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ (hβ φ.unop x).symm }
  let ψ₀ := ((etaleAdjunction m).homEquiv _ _).symm b
  have hψ₀ (W : T.Etale) (g : G.obj (op W)) :
      ψ₀.hom.app (op ((Etale.pullback m).obj W)) (etaleUnitApp m (PresheafOfGroups.toSheaf G hG) W g) = β W g := by
    have h := ((etaleAdjunction m).homEquiv _ _).apply_symm_apply b
    rw [Adjunction.homEquiv_unit] at h
    exact Sheaf.hom_app_congr _ h (op W) g
  let ψ : PresheafOfGroups.toSheaf G' hG' ⟶ PresheafOfGroups.toSheaf B' hB' := inv H₁.toHom ≫ ψ₀
  have hψ (W : T.Etale) (g : G.obj (op W)) : ψ.hom.app _ (α W g) = β W g := by
    have h₁ := Sheaf.hom_app_congr _ (IsIso.hom_inv_id_assoc H₁.toHom ψ₀)
      (op ((Etale.pullback m).obj W)) (etaleUnitApp m _ W g)
    have h₂ : H₁.toHom.hom.app _ (etaleUnitApp m _ W g) = α W g := H₁.toHom_unit W g
    exact (congrArg (ψ.hom.app _) h₂.symm).trans (h₁.trans (hψ₀ W g))
  have hk {V : T'.Etale} {W : T.Etale} (k : V ⟶ (Etale.pullback m).obj W) (g : G.obj (op W)) :
      (show B'.obj (op V) from ψ.hom.app (op V) (G'.map k.op (α W g))) = B'.map k.op (β W g) :=
    (NatTrans.naturality_apply ψ.hom k.op (α W g)).trans (congrArg _ (hψ W g))
  have hmul {U : T'.Etaleᵒᵖ} (x y : G'.obj U) : (show B'.obj U from ψ.hom.app U (show G'.obj U from x * y)) =
      (show B'.obj U from ψ.hom.app U x) * (show B'.obj U from ψ.hom.app U y) := by
    let R : Sieve U.unop :=
      { arrows V f := B'.map f.op (show B'.obj U from ψ.hom.app U (show G'.obj U from x * y)) =
          B'.map f.op ((show B'.obj U from ψ.hom.app U x) * (show B'.obj U from ψ.hom.app U y))
        downward_closed := by
          intro V V' f hf g
          rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
    have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨V, a, W, k, x₁, y₁, ⟨v, hv⟩, hx, hy⟩ := H₁.exists_common H₁ x y u
      refine ⟨V, a, v, ?_, hv⟩
      have hx' : G'.map a.op x = G'.map k.op (α W x₁) := hx
      have hy' : G'.map a.op y = G'.map k.op (α W y₁) := hy
      have e₁ (z : G'.obj U) (z₁ : G.obj (op W)) (hz : G'.map a.op z = G'.map k.op (α W z₁)) :
          B'.map a.op (show B'.obj U from ψ.hom.app U z) = B'.map k.op (β W z₁) := by
        refine (NatTrans.naturality_apply ψ.hom a.op z).symm.trans ?_
        exact (congrArg (ψ.hom.app (op V)) hz).trans (hk k z₁)
      have e₂ := e₁ (x * y) ((show G.obj (op W) from x₁) * (show G.obj (op W) from y₁)) (by
        rw [map_mul, map_mul, map_mul, hx', hy'])
      change B'.map a.op (show B'.obj U from ψ.hom.app U (show G'.obj U from x * y)) = _
      rw [e₂, map_mul, map_mul, map_mul, e₁ x x₁ hx', e₁ y y₁ hy']
    exact (hB' R hR).isSeparatedFor.ext fun V f hf ↦ hf
  exact ⟨{ app U := GrpCat.ofHom (X := G'.obj U) (Y := B'.obj U)
             (MonoidHom.mk' (fun x ↦ ψ.hom.app U x) fun x y ↦ hmul x y)
           naturality U V f := by
             ext x
             exact NatTrans.naturality_apply ψ.hom f x }, hψ⟩

/-- The map of inverse images defined by an injective map of sheaves of groups is injective. -/
theorem groupHom_injective (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ CategoryTheory.forget GrpCat))
    {β : ∀ W : T.Etale, B.obj (op W) →* B'.obj (op ((Etale.pullback m).obj W))}
    (H : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)
      fun W g ↦ α W g)
    (H' : IsInverseImageMap m (B ⋙ CategoryTheory.forget GrpCat) (B' ⋙ CategoryTheory.forget GrpCat)
      fun W g ↦ β W g)
    {φ : G ⟶ B} (hφ : ∀ W, Function.Injective (φ.app W)) {φ' : G' ⟶ B'}
    (h : ∀ (W : T.Etale) (g : G.obj (op W)), φ'.app _ (α W g) = β W (φ.app _ g)) (U : T'.Etaleᵒᵖ) :
    Function.Injective (φ'.app U) := by
  intro x y hxy
  let R : Sieve U.unop :=
    { arrows V f := G'.map f.op x = G'.map f.op y
      downward_closed := fun {_ _ f} hf g ↦ by rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
  have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨V, a, W, k, x₁, y₁, ⟨v, rfl⟩, hx, hy⟩ := H.exists_common H x y u
    have hx' : G'.map a.op x = G'.map k.op (α W x₁) := hx
    have hy' : G'.map a.op y = G'.map k.op (α W y₁) := hy
    have e₁ (z : G.obj (op W)) : φ'.app (op V) (G'.map k.op (α W z)) = B'.map k.op (β W (φ.app _ z)) :=
      (NatTrans.naturality_apply φ' k.op _).trans (congrArg _ (h W z))
    have e₂ : B'.map k.op (β W (φ.app _ x₁)) = B'.map k.op (β W (φ.app _ y₁)) := by
      rw [← e₁, ← e₁, ← hx', ← hy', NatTrans.naturality_apply φ', NatTrans.naturality_apply φ']
      exact congrArg _ hxy
    obtain ⟨V', b, V₁, a₁, l, ⟨v', rfl⟩, hl, h₂⟩ := H'.exists_map_eq k e₂ v
    have h₃ : G.map a₁.op x₁ = G.map a₁.op y₁ := by
      apply hφ
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact h₂
    refine ⟨V', b ≫ a, v', ?_, Scheme.Hom.comp_apply b.left a.left v'⟩
    have e₃ (z : G.obj (op W)) : G'.map b.op (G'.map k.op (α W z)) = G'.map l.op (α V₁ (G.map a₁.op z)) := by
      have h₄ : G'.map ((Etale.pullback m).map a₁).op (α W z) = α V₁ (G.map a₁.op z) := H.naturality a₁ z
      rw [← h₄, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl]
    change G'.map (b ≫ a).op x = G'.map (b ≫ a).op y
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx', hy', e₃, e₃, h₃]
  exact (hG' R hR).isSeparatedFor.ext fun V f hf ↦ hf

end AlgebraicGeometry.Scheme.IsInverseImageMap
