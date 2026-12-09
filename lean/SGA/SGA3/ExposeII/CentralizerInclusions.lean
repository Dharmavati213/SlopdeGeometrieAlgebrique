/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.IdealsOfSubgroups

/-!
# SGA 3, Exposé II, 5.3.3: the inclusions of groups

Let `K` be a subgroup functor of a group functor `G`, and let `G` act on `Lie(G)` by the adjoint
representation. SGA: "One evidently has `Centr_G(K) ⊂ Centr_G(Lie(K/S))` and
`Norm_G(K) ⊂ Norm_G(Lie(K/S))`."

* `lieImage K`: `Lie(K)` as a family of subsets of the module `Lie(G)`; an element of `Lie(G)` is in
  it exactly when, as a point of `G` with values in the dual numbers, it lies in `K`
  (`mem_lieImage_iff`).
* `LinearAction.normalizer`: for a linear action of `G` on `F` and a family `E` of subsets of `F`,
  the points of `G` that map `E` onto itself after every base change.
* `centralizer_le_centralizer_lieImage`, `normalizer_le_normalizer_lieImage`: the two inclusions.

The inclusions of Lie algebras that SGA deduces from them with 5.3.1 are in `IdealsOfSubgroups`
(`bracket_eq_zero_of_mem_centralizer`, `exists_bracket_of_mem_normalizer`).
-/

universe s t' w v u

open CategoryTheory Opposite SquareZero

namespace CategoryTheory.LinearAction

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {G : Cᵒᵖ ⥤ GrpCat.{s}} {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}
  (A : LinearAction G F)

/-- The normalizer of a family `E` of subsets of `F`, for a linear action of `G` on `F`: the points
`g` of `G` such that, after every base change, `x ∈ E` exactly when `g x ∈ E` (SGA 3 II 5.3, with
`ρ(g) E = E`). -/
def normalizer (E : ∀ U, Set (F.obj U)) : SubgroupFunctor G where
  obj U :=
    { carrier := {g | ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : F.obj V),
        A.act V ((G.map f).hom g) x ∈ E V ↔ x ∈ E V}
      mul_mem' := fun {g h} hg hh V f x ↦ by
        rw [_root_.map_mul, _root_.map_mul, Module.End.mul_apply, hg f, hh f]
      one_mem' := fun V f x ↦ by rw [_root_.map_one, _root_.map_one, Module.End.one_apply]
      inv_mem' := fun {g} hg V f x ↦ by
        rw [_root_.map_inv, ← hg f, ← Module.End.mul_apply, ← _root_.map_mul, mul_inv_cancel,
          _root_.map_one, Module.End.one_apply] }
  map_mem {U V} f g hg W f' x := by
    have := hg (f ≫ f') x
    rwa [G.map_comp] at this

lemma mem_normalizer_obj (E : ∀ U, Set (F.obj U)) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (A.normalizer E).obj U ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : F.obj V),
      A.act V ((G.map f).hom g) x ∈ E V ↔ x ∈ E V := Iff.rfl

end CategoryTheory.LinearAction

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} [ConditionE O (G ⋙ forget GrpCat)] (K : SubgroupFunctor G)

/-- `Lie(K)` as a family of subsets of the module `Lie(G)`: the image of `Lie(K) → Lie(G)`. -/
def lieImage (U : Cᵒᵖ) : Set ((lieModule O G).obj U) :=
  Set.range fun Y : Lie O K.toPresheaf U.unop (O.obj (op U.unop)) ↦
    toLieModule O G (Lie.mapHom K.incl Y)

variable {K}

/-- An element of `Lie(G)` lies in `Lie(K)` exactly when, as a point of `G` with values in the dual
numbers, it lies in `K`. -/
lemma mem_lieImage_iff {U : Cᵒᵖ} (X : Lie O G U.unop (O.obj (op U.unop))) :
    toLieModule O G X ∈ lieImage (O := O) K U ↔ X.val ∈ K.obj (op (dual O U.unop)) := by
  constructor
  · rintro ⟨Y, hY⟩
    have h : Lie.mapHom K.incl Y = X := (toLieModule O G).injective hY
    rw [← h, Lie.val_mapHom]
    exact Y.val.2
  · intro h
    exact ⟨Lie.mk ⟨X.val, h⟩ (Subtype.ext X.res_zero_val), rfl⟩

variable (K)

/-- **II.5.3.3**, `Centr_G(K) ⊂ Centr_G(Lie(K/S))`, for the adjoint action of `G` on `Lie(G)`. -/
theorem centralizer_le_centralizer_lieImage :
    K.centralizer ≤ (adjointAction O G).centralizer (lieImage (O := O) K) := by
  intro U g hg V f e he
  obtain ⟨Y, rfl⟩ := he
  change toLieModule O G (Lie.Ad O G V.unop _ ((G.map f).hom g) (Lie.mapHom K.incl Y)) = _
  refine congrArg (toLieModule O G) (Lie.ext ?_)
  rw [Lie.val_Ad]
  have hc := (K.mem_centralizer_obj g).1 hg (f ≫ (ρ O V.unop (O.obj (op V.unop))).op)
    (Lie.mapHom K.incl Y).val Y.val.2
  have e : gres G (ρ O V.unop (O.obj (op V.unop))) ((G.map f).hom g) =
      (G.map (f ≫ (ρ O V.unop (O.obj (op V.unop))).op)).hom g := by
    rw [G.map_comp]
    rfl
  rw [e, hc.eq, mul_inv_cancel_right]

/-- **II.5.3.3**, `Norm_G(K) ⊂ Norm_G(Lie(K/S))`, for the adjoint action of `G` on `Lie(G)`. -/
theorem normalizer_le_normalizer_lieImage :
    K.normalizer ≤ (adjointAction O G).normalizer (lieImage (O := O) K) := by
  intro U g hg V f e
  let X : Lie O G V.unop (O.obj (op V.unop)) := (toLieModule O G).symm e
  have hX : e = toLieModule O G X := rfl
  rw [hX]
  change toLieModule O G (Lie.Ad O G V.unop _ ((G.map f).hom g) X) ∈ _ ↔ _
  rw [mem_lieImage_iff, mem_lieImage_iff, Lie.val_Ad]
  have e : gres G (ρ O V.unop (O.obj (op V.unop))) ((G.map f).hom g) =
      (G.map (f ≫ (ρ O V.unop (O.obj (op V.unop))).op)).hom g := by
    rw [G.map_comp]
    rfl
  rw [e]
  exact (K.mem_normalizer_obj g).1 hg (f ≫ (ρ O V.unop (O.obj (op V.unop))).op) X.val

end SGA.SGA3.ExposeII
