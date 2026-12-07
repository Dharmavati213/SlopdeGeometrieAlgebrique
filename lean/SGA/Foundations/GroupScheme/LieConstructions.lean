/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctor
import SGA.Foundations.GroupScheme.LieBracket

/-!
# Lie algebras of kernels, products and groups of characters

We keep the setting of `SGA.Foundations.GroupScheme.LieBracket`.

* `Lie.mapEquiv`: isomorphic group functors have isomorphic Lie modules.
* `LieKer`: for `φ : G ⟶ H`, the Lie module of the kernel of `φ` is the kernel of `Lie(φ)`. If `G`
  and `H` are good, so is the kernel; if moreover `G` is very good, so is the kernel.
* `prodGroup G H`, `LieProd`: `Lie(G × H) = Lie(G) × Lie(H)`, as Lie algebras (SGA 3 II 3.8).
* `charFunctor O M`, `LieChar.equiv`: for a commutative group `M`, the group functor
  `T ↦ Hom(M, O(T)ˣ)` has Lie module `Hom(M, O(T))`; a character `1 + t D` corresponds to `D` (SGA 3
  II 5.1). The bracket is zero.

## References

* SGA 3, Exposé II, 3.8, 5.1, 5.2.1.
-/

set_option linter.unusedSectionVars false

universe s w v u

open Opposite

namespace CategoryTheory

open SquareZero

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

section Iso

variable {O}

/-- Condition (E) is preserved by isomorphisms of functors. -/
lemma ConditionE.of_iso {X Y : Cᵒᵖ ⥤ Type s} (e : X ≅ Y) [ConditionE O X] : ConditionE O Y where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    have hi : Function.Injective (e.inv.app (op (I O T (M × N)))) :=
      Function.LeftInverse.injective (g := e.hom.app _) fun z ↦ congr($(e.inv_hom_id_app _) z)
    refine hi (ConditionE.ext (O := O) ?_ ?_)
    · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h₁]
    · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h₂]
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    obtain ⟨x, hx₁, hx₂⟩ := ConditionE.exists_lift (O := O) (X := X) (e.inv.app _ a)
      (e.inv.app _ b) (by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h])
    refine ⟨e.hom.app _ x, ?_, ?_⟩
    · rw [← NatTrans.naturality_apply, hx₁]
      exact congr($(e.inv_hom_id_app _) a)
    · rw [← NatTrans.naturality_apply, hx₂]
      exact congr($(e.inv_hom_id_app _) b)

variable {G H : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)]
  [ConditionE O (H ⋙ forget GrpCat)] {T : C} {M : Type w} [AddCommGroup M]
  [Module (O.obj (op T)) M] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]

/-- Isomorphic group functors have isomorphic Lie modules. -/
noncomputable def Lie.mapEquiv (e : G ≅ H) : Lie O G T M ≃ₗ[O.obj (op T)] Lie O H T M :=
  LinearEquiv.ofLinearMap (Lie.mapHomₗ e.hom) (Lie.mapHomₗ e.inv)
    (LinearMap.ext fun x ↦ Lie.ext (congr($(e.inv_hom_id_app _) x.val)))
    (LinearMap.ext fun x ↦ Lie.ext (congr($(e.hom_inv_id_app _) x.val)))

lemma Lie.mapEquiv_apply (e : G ≅ H) (x : Lie O G T M) :
    Lie.mapEquiv e x = Lie.mapHom e.hom x := rfl

end Iso

section Split

variable {O}
variable {G H : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)]
  [ConditionE O (H ⋙ forget GrpCat)] {T T' : C}

/-- The condition for `Lie(G)` to be a good module, in terms of elements of `Lie(G)`. -/
lemma IsDualSplit.of_lie
    (h₀ : ∀ {T : C} (z : Lie O G T (O.obj (op T))),
      t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z = 0 → z = 0)
    (h₁ : ∀ {T : C} (y : Lie O G (dual O T) (O.obj (op (dual O T)))),
      Lie.dualRestrict (zero O T (O.obj (op T))) y = 0 →
        ∃ z : Lie O G T (O.obj (op T)), t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z = y) :
    IsDualSplit O (lieModule O G) where
  eq_zero {T z} h := (toLieModule O G).symm.injective (h₀ ((toLieModule O G).symm z) h)
  exists_eq {T y} hy := by
    obtain ⟨z, hz⟩ := h₁ ((toLieModule O G).symm y) hy
    exact ⟨toLieModule O G z, hz⟩

lemma Lie.eq_zero_of_smul [IsDualSplit O (lieModule O G)] {z : Lie O G T (O.obj (op T))}
    (h : t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z = 0) : z = 0 :=
  (toLieModule O G).injective (IsDualSplit.eq_zero (O := O) (F := lieModule O G) h)

lemma Lie.exists_smul_eq [IsDualSplit O (lieModule O G)]
    (y : Lie O G (dual O T) (O.obj (op (dual O T))))
    (hy : Lie.dualRestrict (zero O T (O.obj (op T))) y = 0) :
    ∃ z : Lie O G T (O.obj (op T)), t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z = y :=
  IsDualSplit.exists_eq (O := O) (F := lieModule O G) y hy

omit [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (H ⋙ forget GrpCat)] in
/-- The map `Lie(G) → Lie(H)` is compatible with base change. -/
lemma Lie.mapHom_dualRestrict (φ : G ⟶ H) (f : T' ⟶ T) (x : Lie O G T (O.obj (op T))) :
    Lie.mapHom φ (Lie.dualRestrict f x) = Lie.dualRestrict f (Lie.mapHom φ x) :=
  Lie.ext (NatTrans.naturality_apply φ _ x.val)

lemma Lie.mapHom_smul (φ : G ⟶ H) (a : O.obj (op T)) (x : Lie O G T (O.obj (op T))) :
    Lie.mapHom φ (a • x) = a • Lie.mapHom φ x := Lie.mapHom_map φ _ x

/-- `Lie(φ)(t z) = t Lie(φ)(z)`. -/
lemma Lie.mapHom_smul_dualRestrict (φ : G ⟶ H) (z : Lie O G T (O.obj (op T))) :
    Lie.mapHom φ (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z) =
      t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) (Lie.mapHom φ z) := by
  rw [Lie.mapHom_smul, Lie.mapHom_dualRestrict]

end Split

namespace LieKer

variable {O}
variable {G H : Cᵒᵖ ⥤ GrpCat.{s}} (φ : G ⟶ H)

/-- The kernel of a morphism of group functors, as a group functor. -/
abbrev ker : Cᵒᵖ ⥤ GrpCat.{s} := (SubgroupFunctor.ker φ).toPresheaf

/-- The inclusion of the kernel. -/
abbrev incl : ker φ ⟶ G := (SubgroupFunctor.ker φ).incl

lemma incl_injective (U : Cᵒᵖ) : Function.Injective ((incl φ).app U) :=
  Subtype.val_injective

variable [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (H ⋙ forget GrpCat)]

/-- The kernel satisfies (E). -/
instance : ConditionE O (ker φ ⋙ forget GrpCat) where
  ext h₁ h₂ := Subtype.ext (ConditionE.ext (O := O) (X := G ⋙ forget GrpCat)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    let a' : (φ.app (op (I O T M))).hom.ker := a
    let b' : (φ.app (op (I O T N))).hom.ker := b
    obtain ⟨x, hx₁, hx₂⟩ := ConditionE.exists_lift (O := O) (X := G ⋙ forget GrpCat)
      a'.1 b'.1 (congrArg Subtype.val h)
    let x' : G.obj (op (I O T (M × N))) := x
    have n₁ : gres H (mapLin O (LinearMap.fst (O.obj (op T)) M N)) ((φ.app _).hom x') =
        (φ.app _).hom a'.1 :=
      (NatTrans.naturality_apply φ _ _).symm.trans (congrArg (φ.app _).hom hx₁)
    have n₂ : gres H (mapLin O (LinearMap.snd (O.obj (op T)) M N)) ((φ.app _).hom x') =
        (φ.app _).hom b'.1 :=
      (NatTrans.naturality_apply φ _ _).symm.trans (congrArg (φ.app _).hom hx₂)
    have hx : (φ.app _).hom x' = 1 := ConditionE.ext (O := O) (X := H ⋙ forget GrpCat)
      (n₁.trans (a'.2.trans (map_one (gres H (mapLin O _))).symm))
      (n₂.trans (b'.2.trans (map_one (gres H (mapLin O _))).symm))
    exact ⟨(⟨x', hx⟩ : (φ.app _).hom.ker), Subtype.ext hx₁, Subtype.ext hx₂⟩

variable {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]

lemma mapHom_incl_injective :
    Function.Injective (Lie.mapHom (O := O) (T := T) (M := M) (incl φ)) :=
  Lie.mapHom_injective _ (incl_injective φ)

omit [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (H ⋙ forget GrpCat)] in
/-- The Lie group of the kernel is the kernel of the map of Lie groups. -/
lemma exists_incl_eq_iff (x : Lie O G T M) :
    (∃ y : Lie O (ker φ) T M, Lie.mapHom (incl φ) y = x) ↔ Lie.mapHom φ x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact Lie.ext (show (φ.app (op (I O T M))).hom.ker from y.val).2
  · intro hx
    let y : (φ.app (op (I O T M))).hom.ker := ⟨x.val, congrArg Lie.val hx⟩
    exact ⟨Lie.mk (G := ker φ) y (Subtype.ext x.res_zero_val), Lie.ext rfl⟩

variable [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]

/-- `Lie(Ker φ) = Ker(Lie φ)`. -/
noncomputable def equiv :
    Lie O (ker φ) T M ≃ₗ[O.obj (op T)] LinearMap.ker (Lie.mapHomₗ (O := O) (T := T) (M := M) φ) :=
  LinearEquiv.ofBijective ((Lie.mapHomₗ (incl φ)).codRestrict _ fun y ↦
    LinearMap.mem_ker.mpr ((exists_incl_eq_iff φ _).mp ⟨y, rfl⟩))
    ⟨fun x y h ↦ mapHom_incl_injective φ congr(($h).1), fun x ↦ by
      obtain ⟨y, hy⟩ := (exists_incl_eq_iff φ x.1).mpr x.2
      exact ⟨y, Subtype.ext hy⟩⟩

variable [IsDualSplit O (lieModule O G)] [IsDualSplit O (lieModule O H)]

omit M in
/-- The kernel of a morphism of good group functors is good. -/
instance : IsDualSplit O (lieModule O (ker φ)) := IsDualSplit.of_lie
  (fun {T} z h ↦ by
    have h' : Lie.mapHom (incl φ) z = 0 := Lie.eq_zero_of_smul (by
      rw [← Lie.mapHom_smul_dualRestrict, h, map_zero])
    exact mapHom_incl_injective φ (h'.trans (map_zero _).symm))
  (fun {T} y hy ↦ by
    obtain ⟨z, hz⟩ := Lie.exists_smul_eq (Lie.mapHom (incl φ) y) (by
      rw [← Lie.mapHom_dualRestrict, hy, map_zero])
    have hφ : Lie.mapHom φ z = 0 := Lie.eq_zero_of_smul (by
      rw [← Lie.mapHom_smul_dualRestrict, hz]
      exact (exists_incl_eq_iff φ _).mp ⟨y, rfl⟩)
    obtain ⟨z', rfl⟩ := (exists_incl_eq_iff φ z).mpr hφ
    exact ⟨z', mapHom_incl_injective φ (by rw [Lie.mapHom_smul_dualRestrict, hz])⟩)

omit [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)] M in
/-- The kernel of a morphism from a very good group functor to a good one is very good. -/
instance [VeryGoodGroup O G] : VeryGoodGroup O (ker φ) :=
  VeryGoodGroup.of_injective (incl φ) (incl_injective φ)

end LieKer

section Product

variable (G H : Cᵒᵖ ⥤ GrpCat.{s})

/-- The product of two group functors. -/
def prodGroup : Cᵒᵖ ⥤ GrpCat.{s} where
  obj U := GrpCat.of (G.obj U × H.obj U)
  map f := GrpCat.ofHom ((G.map f).hom.prodMap (H.map f).hom)
  map_id U := GrpCat.hom_ext <| MonoidHom.ext fun x ↦
    Prod.ext congr(($(G.map_id U)).hom x.1) congr(($(H.map_id U)).hom x.2)
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun x ↦
    Prod.ext congr(($(G.map_comp f g)).hom x.1) congr(($(H.map_comp f g)).hom x.2)

/-- The first projection. -/
def prodGroupFst : prodGroup G H ⟶ G where
  app U := GrpCat.ofHom (MonoidHom.fst (G.obj U) (H.obj U))

/-- The second projection. -/
def prodGroupSnd : prodGroup G H ⟶ H where
  app U := GrpCat.ofHom (MonoidHom.snd (G.obj U) (H.obj U))

namespace LieProd

variable {O} {G H}
variable [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (H ⋙ forget GrpCat)]

/-- The product of two functors that satisfy (E) satisfies (E) (SGA 3 II 3.8 bis). -/
instance : ConditionE O (prodGroup G H ⋙ forget GrpCat) where
  ext {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ := by
    have p₁ := Prod.ext_iff.mp (show (_ : G.obj (op (I O T M)) × H.obj (op (I O T M))) = _ from h₁)
    have p₂ := Prod.ext_iff.mp (show (_ : G.obj (op (I O T N)) × H.obj (op (I O T N))) = _ from h₂)
    exact Prod.ext (ConditionE.ext (O := O) (X := G ⋙ forget GrpCat) p₁.1 p₂.1)
      (ConditionE.ext (O := O) (X := H ⋙ forget GrpCat) p₁.2 p₂.2)
  exists_lift {T M N _ _ _ _ _ _ _ _} a b h := by
    let a' : G.obj (op (I O T M)) × H.obj (op (I O T M)) := a
    let b' : G.obj (op (I O T N)) × H.obj (op (I O T N)) := b
    have p := Prod.ext_iff.mp (show (_ : G.obj (op T) × H.obj (op T)) = _ from h)
    obtain ⟨x, hx₁, hx₂⟩ := ConditionE.exists_lift (O := O) (X := G ⋙ forget GrpCat)
      a'.1 b'.1 p.1
    obtain ⟨y, hy₁, hy₂⟩ := ConditionE.exists_lift (O := O) (X := H ⋙ forget GrpCat)
      a'.2 b'.2 p.2
    exact ⟨((x, y) : G.obj (op (I O T (M × N))) × H.obj (op (I O T (M × N)))),
      Prod.ext hx₁ hy₁, Prod.ext hx₂ hy₂⟩

variable {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]

/-- `Lie(G × H) = Lie(G) × Lie(H)` (SGA 3 II 3.8). -/
noncomputable def equiv :
    Lie O (prodGroup G H) T M ≃ₗ[O.obj (op T)] Lie O G T M × Lie O H T M :=
  LinearEquiv.ofBijective
    ((Lie.mapHomₗ (prodGroupFst G H)).prod (Lie.mapHomₗ (prodGroupSnd G H)))
    ⟨fun _ _ h ↦ Lie.ext (Prod.ext congr(($h).1.val) congr(($h).2.val)), fun p ↦
      ⟨Lie.mk (G := prodGroup G H)
        ((p.1.val, p.2.val) : G.obj (op (I O T M)) × H.obj (op (I O T M)))
        (Prod.ext p.1.res_zero_val p.2.res_zero_val), rfl⟩⟩

lemma equiv_apply (x : Lie O (prodGroup G H) T M) :
    equiv x = (Lie.mapHom (prodGroupFst G H) x, Lie.mapHom (prodGroupSnd G H) x) := rfl

lemma ext_fst_snd {x y : Lie O (prodGroup G H) T M}
    (h₁ : Lie.mapHom (prodGroupFst G H) x = Lie.mapHom (prodGroupFst G H) y)
    (h₂ : Lie.mapHom (prodGroupSnd G H) x = Lie.mapHom (prodGroupSnd G H) y) : x = y :=
  (equiv (O := O) (G := G) (H := H)).injective (Prod.ext h₁ h₂)

variable [IsDualSplit O (lieModule O G)] [IsDualSplit O (lieModule O H)]

omit M in
/-- The product of two good group functors is good. -/
instance : IsDualSplit O (lieModule O (prodGroup G H)) := IsDualSplit.of_lie
  (fun {T} z h ↦ by
    refine ext_fst_snd (y := 0) ?_ ?_
    · rw [map_zero]
      exact Lie.eq_zero_of_smul (by rw [← Lie.mapHom_smul_dualRestrict, h, map_zero])
    · rw [map_zero]
      exact Lie.eq_zero_of_smul (by rw [← Lie.mapHom_smul_dualRestrict, h, map_zero]))
  (fun {T} y hy ↦ by
    obtain ⟨z₁, hz₁⟩ := Lie.exists_smul_eq (Lie.mapHom (prodGroupFst G H) y) (by
      rw [← Lie.mapHom_dualRestrict, hy, map_zero])
    obtain ⟨z₂, hz₂⟩ := Lie.exists_smul_eq (Lie.mapHom (prodGroupSnd G H) y) (by
      rw [← Lie.mapHom_dualRestrict, hy, map_zero])
    have e := (equiv (O := O) (G := G) (H := H)).apply_symm_apply (z₁, z₂)
    refine ⟨(equiv (O := O) (G := G) (H := H)).symm (z₁, z₂), ext_fst_snd ?_ ?_⟩
    · rw [Lie.mapHom_smul_dualRestrict]
      exact (congrArg (fun x ↦ t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) x)
        congr(($e).1)).trans hz₁
    · rw [Lie.mapHom_smul_dualRestrict]
      exact (congrArg (fun x ↦ t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) x)
        congr(($e).2)).trans hz₂)

omit M in
/-- The bracket of `Lie(G × H)` is computed on both factors. -/
theorem equiv_bracket (x y : Lie O (prodGroup G H) T (O.obj (op T))) :
    equiv ⁅x, y⁆ = (⁅(equiv x).1, (equiv y).1⁆, ⁅(equiv x).2, (equiv y).2⁆) :=
  Prod.ext (Lie.mapHom_bracket (prodGroupFst G H) x y) (Lie.mapHom_bracket (prodGroupSnd G H) x y)

omit [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (H ⋙ forget GrpCat)]
  [IsDualSplit O (lieModule O G)] [IsDualSplit O (lieModule O H)] M in
/-- The product of two very good group functors is very good. -/
instance [VeryGoodGroup O G] [VeryGoodGroup O H] : VeryGoodGroup O (prodGroup G H) where
  conditionE := inferInstance
  isDualSplit := inferInstance
  bracket_self x := ext_fst_snd
    ((Lie.mapHom_bracket (prodGroupFst G H) x x).trans
      ((VeryGoodGroup.bracket_self _).trans (map_zero _).symm))
    ((Lie.mapHom_bracket (prodGroupSnd G H) x x).trans
      ((VeryGoodGroup.bracket_self _).trans (map_zero _).symm))

end LieProd

end Product

section Characters

variable (M : Type w) [CommGroup M]

/-- The group functor of characters `T ↦ Hom(M, O(T)ˣ)` of a commutative group `M`. -/
def charFunctor : Cᵒᵖ ⥤ GrpCat.{w} where
  obj U := GrpCat.of (M →* (O.obj U)ˣ)
  map f := GrpCat.ofHom (MonoidHom.compHom (Units.map (O.map f).hom.toMonoidHom))
  map_id U := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ MonoidHom.ext fun m ↦ Units.ext
    congr(($(O.map_id U)).hom ((show M →* (O.obj U)ˣ from x) m).1)
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ MonoidHom.ext fun m ↦ Units.ext
    congr(($(O.map_comp f g)).hom ((show M →* (O.obj _)ˣ from x) m).1)

namespace LieChar

variable {O M} [IsSplit O] {T : C}

/-- The value of a character on `m`, as a function. -/
def value (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : M) : O.obj (op (dual O T)) :=
  ((show M →* (O.obj (op (dual O T)))ˣ from x.val) m).1

lemma value_injective : Function.Injective (value (O := O) (M := M) (T := T)) :=
  fun _ _ h ↦ Lie.ext (MonoidHom.ext fun m ↦ Units.ext (congrFun h m))

lemma res_zero_value (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : M) :
    res O (zero O T (O.obj (op T))) (value x m) = 1 := by
  have h : (show M →* (O.obj (op T))ˣ from
    gres (charFunctor O M) (zero O T (O.obj (op T))) x.val) = 1 := x.res_zero_val
  exact congrArg Units.val congr($h m)

lemma exists_value_eq (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : M) :
    ∃ d : O.obj (op T), value x m = 1 + coord T (O.obj (op T)) d := by
  obtain ⟨⟨a, d⟩, h⟩ := (IsSplit.bijective (O := O) T (O.obj (op T))).2 (value x m)
  change res O (ρ O T (O.obj (op T))) a + coord T (O.obj (op T)) d = value x m at h
  have h₀ := res_zero_value x m
  rw [← h, map_add, res_zero_ρ, res_zero_coord, add_zero] at h₀
  exact ⟨d, by rw [← h, h₀, map_one]⟩

lemma coord_injective : Function.Injective (coord (O := O) T (O.obj (op T))) := by
  intro a b h
  have := (IsSplit.bijective (O := O) T (O.obj (op T))).1 (a₁ := (0, a)) (a₂ := (0, b))
    (by simpa using h)
  exact congr(($this).2)

/-- The function `D` such that the character is `1 + t D`. -/
noncomputable def fun' (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : M) : O.obj (op T) :=
  (exists_value_eq x m).choose

lemma value_eq (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : M) :
    value x m = 1 + coord T (O.obj (op T)) (fun' x m) := (exists_value_eq x m).choose_spec

lemma fun'_eq {x : Lie O (charFunctor O M) T (O.obj (op T))} {m : M} {d : O.obj (op T)}
    (h : value x m = 1 + coord T (O.obj (op T)) d) : fun' x m = d := by
  rw [value_eq] at h
  exact coord_injective (add_left_cancel h)

/-- The additive map `D : M → O(T)` such that the character is `1 + t D`. -/
noncomputable def toAddHom (x : Lie O (charFunctor O M) T (O.obj (op T))) :
    Additive M →+ O.obj (op T) where
  toFun m := fun' x m.toMul
  map_zero' := fun'_eq (by
    have : value x 1 = 1 :=
      congrArg Units.val (map_one (show M →* (O.obj (op (dual O T)))ˣ from x.val))
    exact this.trans (by rw [map_zero, add_zero]))
  map_add' m n := fun'_eq (by
    have : value x (m.toMul * n.toMul) = value x m.toMul * value x n.toMul :=
      congrArg Units.val (map_mul (show M →* (O.obj (op (dual O T)))ˣ from x.val) _ _)
    refine this.trans ?_
    rw [value_eq, value_eq, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, coord_mul_coord,
      add_zero, map_add, add_assoc])

variable [ConditionE O (charFunctor O M ⋙ forget GrpCat)]

/-- The linear map from `Lie(G)(T)` to the additive maps `M → O(T)`. -/
noncomputable def linearMap : Lie O (charFunctor O M) T (O.obj (op T)) →ₗ[O.obj (op T)]
    (Additive M →+ O.obj (op T)) where
  toFun x := toAddHom x
  map_add' x y := AddMonoidHom.ext fun m ↦ fun'_eq (by
    change value x m.toMul * value y m.toMul =
      1 + coord T _ (fun' x m.toMul + fun' y m.toMul)
    rw [value_eq, value_eq, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, coord_mul_coord,
      add_zero, map_add, add_assoc])
  map_smul' a x := AddMonoidHom.ext fun m ↦ fun'_eq (by
    change res O (scale O a) (value x m.toMul) = 1 + coord T _ (a * fun' x m.toMul)
    rw [value_eq, map_add, map_one, coord_eq, map_mul, ← res_comp, scale_ρ, res_scale_t, coord_eq,
      map_mul]
    ring)

/-- The character `1 + t D` of `M`, for an additive map `D : M → O(T)`. -/
def ofAddHom (D : Additive M →+ O.obj (op T)) : M →* (O.obj (op (dual O T)))ˣ :=
  MonoidHom.toHomUnits
    { toFun m := 1 + coord T (O.obj (op T)) (D (Additive.ofMul m))
      map_one' := by
        change 1 + coord T _ (D 0) = 1
        rw [map_zero, map_zero, add_zero]
      map_mul' m n := by
        change 1 + coord T _ (D (Additive.ofMul m + Additive.ofMul n)) = _
        rw [map_add, map_add, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
          coord_mul_coord, add_zero, add_assoc] }

/-- The Lie module of the functor of characters of `M` is `Hom(M, O(T))`: the character `1 + t D`
corresponds to `D` (SGA 3 II 5.1). -/
noncomputable def equiv : Lie O (charFunctor O M) T (O.obj (op T)) ≃ₗ[O.obj (op T)]
    (Additive M →+ O.obj (op T)) :=
  LinearEquiv.ofBijective linearMap
    ⟨fun x y h ↦ value_injective (funext fun m ↦ by
      have : fun' x m = fun' y m := congr($h (Additive.ofMul m))
      rw [value_eq, value_eq, this]), fun D ↦
      ⟨Lie.mk (G := charFunctor O M) (ofAddHom D) (MonoidHom.ext fun m ↦ Units.ext (by
        change res O (zero O T _) (1 + coord T (O.obj (op T)) (D (Additive.ofMul m))) = 1
        rw [map_add, map_one, res_zero_coord, add_zero])),
        AddMonoidHom.ext fun _ ↦ fun'_eq rfl⟩⟩

/-- The defining formula for `equiv`. -/
lemma value_eq_equiv (x : Lie O (charFunctor O M) T (O.obj (op T))) (m : M) :
    value x m = 1 + coord T (O.obj (op T)) (equiv x (Additive.ofMul m)) := value_eq x m

/-- The bracket of the Lie algebra of characters is zero. -/
lemma bracket_eq_zero [IsDualSplit O (lieModule O (charFunctor O M))]
    (x y : Lie O (charFunctor O M) T (O.obj (op T))) : ⁅x, y⁆ = 0 :=
  Lie.bracket_eq_zero_of_comm (fun _ a b ↦ mul_comm (G := M →* (O.obj _)ˣ) a b) x y

end LieChar

end Characters

end CategoryTheory
