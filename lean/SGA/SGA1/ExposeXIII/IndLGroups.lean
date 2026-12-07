/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorClassInverseImage
import SGA.Foundations.Etale.TorsorReduction
import SGA.SGA1.ExposeXIII.SpecializationTorsorsGeneric

/-!
# SGA 1, Exposé XIII, 1.14: locally constant sheaves of ind-`L`-groups

Let `L` be a set of prime numbers. A group is an ind-`L`-group if finitely many elements always generate a finite `L`-group.

* `IsLocallyConstantIndLGroup`: a locally constant sheaf of ind-`L`-groups.
* `nonempty_section_of_isOneAspherical_of_isIndLGroup`: on a quasi-compact and quasi-separated scheme which is `1`-aspherical for `L`, every torsor
  under a constant ind-`L`-group is trivial. Indeed the torsor comes from a torsor under a finite subgroup.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Def

/-- An ind-`L`-group: finitely many elements generate a finite `L`-group. -/
def IsIndLGroup (L : Set ℕ) (C : Type*) [Group C] : Prop :=
  ∀ s : Set C, s.Finite → IsLGroup L (Subgroup.closure s)

/-- A finite `L`-group is an ind-`L`-group. -/
lemma IsLGroup.isIndLGroup {L : Set ℕ} {C : Type*} [Group C] (hC : IsLGroup L C) : IsIndLGroup L C :=
  fun s _ ↦ hC.of_injective (Subgroup.closure s).subtype Subtype.val_injective

variable {X : Scheme.{u}} (L : Set ℕ) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- A locally constant sheaf of ind-`L`-groups. -/
def IsLocallyConstantIndLGroup : Prop :=
  ∀ x : X, ∃ (V : Scheme.{u}) (e : V ⟶ X) (_ : Etale e) (C : Type u) (_ : Group C), x ∈ Set.range e ∧ IsIndLGroup L C ∧
    Nonempty (ConstantGroup (restrictGroup F e) C)

variable {L F}

/-- A locally constant sheaf of finite `L`-groups is a locally constant sheaf of ind-`L`-groups. -/
lemma IsLocallyConstantLGroup.isLocallyConstantIndLGroup (hL : IsLocallyConstantLGroup L F) : IsLocallyConstantIndLGroup L F := fun x ↦ by
  obtain ⟨V, e, he, C, hC, hx, hL, hγ⟩ := hL x
  exact ⟨V, e, he, C, hC, hx, hL.isIndLGroup, hγ⟩

/-- The inverse image of a locally constant sheaf of ind-`L`-groups. -/
theorem IsLocallyConstantIndLGroup.inverseImage (hL : IsLocallyConstantIndLGroup L F) {X' : Scheme.{u}} {m : X' ⟶ X}
    {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) :
    IsLocallyConstantIndLGroup L F' := by
  intro x'
  obtain ⟨V, e, he, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL (m x')
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := m) v x' hv
  have h₁ := H.restrict e (pullback.snd e m) (pullback.fst e m) pullback.condition
  have h₂ : SectionMap.IsGroupMap (G := restrictGroup F e) (G' := restrictGroup F' (pullback.snd e m)) _ :=
    h.restrict e (pullback.snd e m) (pullback.fst e m) pullback.condition
  exact ⟨_, pullback.snd e m, inferInstance, C, inferInstance, ⟨z, hz⟩, hC,
    nonempty_constantGroup_of_sectionMap (G := restrictGroup F e) (G' := restrictGroup F' (pullback.snd e m)) h₁ h₂ γ⟩

end Def

section Constant

variable {X : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {C : Type u} [Group C] (γ : ConstantGroup G C)

include γ in
/-- A constant sheaf of groups is a constant sheaf of sets. -/
theorem nonempty_constantSheaf_iso_of_constantGroup (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) :
    Nonempty ((constantSheaf X.smallEtaleTopology (Type u)).obj C ≅ groupSheaf hG) := by
  let GS : Sheaf X.smallEtaleTopology (Type u) := groupSheaf hG
  let φ : (Functor.const X.Etaleᵒᵖ).obj C ⟶ GS.obj :=
    { app U := ↾fun c ↦ γ.γ U.unop c
      naturality U V f := by
        ext c
        exact (γ.map_γ f.unop c).symm }
  have h₁ : Presheaf.IsLocallyInjective X.smallEtaleTopology φ := by
    refine ⟨fun {U} x y hxy ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    have : x = y := γ.γ_injective U.unop u hxy
    subst this
    exact ⟨U.unop, 𝟙 _, u, rfl, rfl⟩
  have h₂ : Presheaf.IsLocallySurjective X.smallEtaleTopology φ := by
    refine ⟨fun {U} g ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := γ.exists_local U g u
    exact ⟨V, a, v, ⟨c, hc.symm⟩, hv⟩
  have hW : X.smallEtaleTopology.W φ := GrothendieckTopology.W_of_isLocallyBijective _ φ
  have h₃ : IsIso ((presheafToSheaf X.smallEtaleTopology (Type u)).map φ) := (GrothendieckTopology.W_iff _ φ).1 hW
  exact ⟨asIso ((presheafToSheaf X.smallEtaleTopology (Type u)).map φ) ≪≫
    asIso ((sheafificationAdjunction X.smallEtaleTopology (Type u)).counit.app GS)⟩

/-- A locally constant sheaf of ind-`L`-groups is a locally constant sheaf of sets. -/
theorem IsLocallyConstantIndLGroup.isLocallyConstantSheaf {L : Set ℕ} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hL : IsLocallyConstantIndLGroup L F)
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) : Scheme.IsLocallyConstantSheaf (groupSheaf hF) := by
  intro x
  obtain ⟨V, e, he, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL x
  obtain ⟨i⟩ := nonempty_constantSheaf_iso_of_constantGroup γ (isSheaf_restrictGroup hF e)
  exact ⟨V, e, he, v, hv, C, ⟨(Scheme.etalePullbackIsoRestrict e).app (groupSheaf hF) ≪≫ i.symm⟩⟩

/-- The sections of a constant group which are locally in a subgroup. -/
def constantSubgroupAt (C₀ : Subgroup C) (W : X.Etale) : Subgroup (G.obj (op W)) where
  carrier := {g | ∀ w : W.left, ∃ (V : X.Etale) (a : V ⟶ W) (c : C), c ∈ C₀ ∧ w ∈ Set.range a.left ∧ G.map a.op g = γ.γ V c}
  one_mem' w := ⟨W, 𝟙 W, 1, one_mem _, ⟨w, rfl⟩, by rw [map_one, map_one]⟩
  mul_mem' {g g'} hg hg' w := by
    obtain ⟨V, a, c, hc, ⟨v, hv⟩, h⟩ := hg w
    obtain ⟨V', a', c', hc', ⟨v', hv'⟩, h'⟩ := hg' w
    obtain ⟨Z, p, q, z, hpq, hp, hq⟩ := Scheme.Etale.exists_fibreProd_of_left_eq a a' v v' (hv.trans hv'.symm)
    refine ⟨Z, p ≫ a, c * c', mul_mem hc hc', ⟨z, ?_⟩, ?_⟩
    · exact (Scheme.Hom.comp_apply p.left a.left z).trans ((congrArg _ hp).trans hv)
    · have e₁ : G.map (p ≫ a).op g = γ.γ Z c := by rw [op_comp, Functor.map_comp_apply, h, γ.map_γ]
      have e₂ : G.map (p ≫ a).op g' = γ.γ Z c' := by rw [hpq, op_comp, Functor.map_comp_apply, h', γ.map_γ]
      rw [map_mul, map_mul, e₁, e₂]
  inv_mem' {g} hg w := by
    obtain ⟨V, a, c, hc, hv, h⟩ := hg w
    exact ⟨V, a, c⁻¹, inv_mem hc, hv, by rw [map_inv, map_inv, h]⟩

lemma map_mem_constantSubgroupAt (C₀ : Subgroup C) {W V : X.Etale} (a : V ⟶ W) {g : G.obj (op W)} (hg : g ∈ constantSubgroupAt γ C₀ W) :
    G.map a.op g ∈ constantSubgroupAt γ C₀ V := fun v ↦ by
  obtain ⟨N, b, c, hc, ⟨n, hn⟩, h⟩ := hg (a.left v)
  obtain ⟨Z, p, q, z, hpq, hp, hq⟩ := Scheme.Etale.exists_fibreProd_of_left_eq a b v n hn.symm
  refine ⟨Z, p, c, hc, ⟨z, hp⟩, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, hpq, op_comp, Functor.map_comp_apply, h, γ.map_γ]

/-- The constant subgroup given by a subgroup of the value of a constant group. -/
def constantSubgroup (C₀ : Subgroup C) : X.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj W := GrpCat.of (constantSubgroupAt γ C₀ W.unop)
  map a := GrpCat.ofHom (X := constantSubgroupAt γ C₀ _) (Y := constantSubgroupAt γ C₀ _)
    (((G.map a).hom.comp (constantSubgroupAt γ C₀ _).subtype).codRestrict _
      fun g ↦ map_mem_constantSubgroupAt γ C₀ a.unop g.2)
  map_id W := by
    ext (g : constantSubgroupAt γ C₀ W.unop)
    have h : G.map (𝟙 W) g.1 = g.1 := ConcreteCategory.congr_hom (G.map_id W) g.1
    exact congrArg (Subtype.val : constantSubgroupAt γ C₀ W.unop → _) (Subtype.ext h : _ = g)
  map_comp a b := by
    ext (g : constantSubgroupAt γ C₀ _)
    exact ConcreteCategory.congr_hom (G.map_comp a b) g.1

/-- The inclusion of a constant subgroup. -/
def constantSubgroupι (C₀ : Subgroup C) : constantSubgroup γ C₀ ⟶ G where
  app W := GrpCat.ofHom (X := constantSubgroupAt γ C₀ W.unop) (constantSubgroupAt γ C₀ W.unop).subtype

theorem isSheaf_constantSubgroup (C₀ : Subgroup C) (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) :
    Presieve.IsSheaf X.smallEtaleTopology (constantSubgroup γ C₀ ⋙ forget GrpCat) := by
  intro W R hR a ha
  let a' : Presieve.FamilyOfElements (G ⋙ forget GrpCat) R.arrows := fun V f hf ↦ (show constantSubgroupAt γ C₀ V from a f hf).1
  obtain ⟨t, ht, htu⟩ := hG R hR a' fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congrArg (Subtype.val : constantSubgroupAt γ C₀ Z → _) (ha g₁ g₂ h₁ h₂ w)
  have htm : t ∈ constantSubgroupAt γ C₀ W := fun w ↦ by
    obtain ⟨V, f, v, hf, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR w
    obtain ⟨N, b, c, hc, ⟨n, hn⟩, h⟩ := (show constantSubgroupAt γ C₀ V from a f hf).2 v
    refine ⟨N, b ≫ f, c, hc, ⟨n, (Scheme.Hom.comp_apply b.left f.left n).trans ((congrArg _ hn).trans hv)⟩, ?_⟩
    have h₁ : G.map f.op t = (show constantSubgroupAt γ C₀ V from a f hf).1 := ht f hf
    rw [op_comp, Functor.map_comp_apply, h₁, h]
  refine ⟨(⟨t, htm⟩ : constantSubgroupAt γ C₀ W), fun V f hf ↦ Subtype.ext (ht f hf), fun y hy ↦ ?_⟩
  exact Subtype.ext (htu (show constantSubgroupAt γ C₀ W from y).1 fun V f hf ↦ congrArg (Subtype.val : constantSubgroupAt γ C₀ V → _) (hy f hf))

/-- The constant subgroup is a constant group. -/
def constantSubgroupConstantGroup (C₀ : Subgroup C) : ConstantGroup (constantSubgroup γ C₀) C₀ where
  γ W := ((γ.γ W).comp C₀.subtype).codRestrict (constantSubgroupAt γ C₀ W) fun c w ↦
    ⟨W, 𝟙 W, c, c.2, ⟨w, rfl⟩, γ.map_γ (𝟙 W) c⟩
  map_γ a c := Subtype.ext (γ.map_γ a c)
  exists_local W g w := by
    obtain ⟨V, a, c, hc, hw, h⟩ := (show constantSubgroupAt γ C₀ W from g).2 w
    exact ⟨V, a, ⟨c, hc⟩, hw, Subtype.ext h⟩
  eq_one W w c h := Subtype.ext (γ.eq_one W w c (congrArg (Subtype.val : constantSubgroupAt γ C₀ W → _) h))

/-- A section of a constant group over a quasi-compact étale scheme is in the constant subgroup of a finitely generated subgroup. -/
lemma exists_mem_constantSubgroupAt (U : X.Etale) [CompactSpace U.left] (g : G.obj (op U)) :
    ∃ s : Set C, s.Finite ∧ g ∈ constantSubgroupAt γ (Subgroup.closure s) U := by
  choose V a c hV hc using γ.exists_local U g
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : U.left ↦ Set.range (a x).left) (fun x ↦ by
    have := Scheme.etale_etaleHom_left (a x)
    exact (a x).left.isOpenMap.isOpen_range) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hV x⟩
  refine ⟨c '' t, t.finite_toSet.image c, fun w ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ w))
  obtain ⟨hxt, hx⟩ := Set.mem_iUnion.1 hx
  exact ⟨V x, a x, c x, Subgroup.subset_closure ⟨x, hxt, rfl⟩, hx, hc x⟩

/-- On a quasi-compact and quasi-separated scheme which is `1`-aspherical for `L`, every torsor under a constant ind-`L`-group is trivial. -/
theorem nonempty_section_of_isOneAspherical_of_isIndLGroup [CompactSpace X] [QuasiSeparatedSpace X] {L : Set ℕ}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) (γ : ConstantGroup G C) (hC : IsIndLGroup L C) (hX : IsOneAspherical L X)
    (P : Torsor X.smallEtaleTopology G) : Nonempty (P.obj.obj (op (Scheme.Etale.top X))) := by
  have hid := SectionMap.isGroupMap_id (G := G)
  obtain ⟨U, N, hU, hN, a, b, c, s, hs, hred⟩ := Scheme.exists_reduction (m := 𝟙 X) hG hG
    ((SectionMap.isInverseImage_id (A := G ⋙ forget GrpCat)).isInverseImageMap_hom hid) P
  obtain ⟨t, ht, hst⟩ := exists_mem_constantSubgroupAt γ U s
  let C₀ := Subgroup.closure t
  let E := constantSubgroup γ C₀
  have hE : Presieve.IsSheaf X.smallEtaleTopology (E ⋙ forget GrpCat) := isSheaf_constantSubgroup γ C₀ hG
  let pr (W : X.Etale) : (Scheme.Etale.pullback (𝟙 X)).obj W ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom (𝟙 X))
    (pullback.condition.trans (Category.comp_id _))
  obtain ⟨P₀, ⟨ψ⟩⟩ := hred E (constantSubgroupι γ C₀) (⟨s, hst⟩ : constantSubgroupAt γ C₀ U) rfl (Subtype.ext hs) E hE
    (fun W ↦ (E.map (pr W).op).hom) (fun W W' q x ↦ by
      change E.map _ (E.map (pr W).op x) = E.map (pr W').op (E.map q.op x)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      congr 3
      exact congrArg Quiver.Hom.op (MorphismProperty.Over.Hom.ext (Scheme.Etale.pullback_map_left_fst (𝟙 X) q)))
    (constantSubgroupι γ C₀) fun W x ↦ rfl
  obtain ⟨x⟩ := nonempty_section_of_isOneAspherical hE (constantSubgroupConstantGroup γ C₀) (hC t ht) hX P₀
  exact ⟨ψ.hom.app _ x⟩

end Constant

end SGA.SGA1.ExposeXIII
