/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesDirectImageComparison

/-!
# Morphisms of direct images that become algebra morphisms after inverse image

Consider two commutative squares of locally ringed spaces over the same `φP : P' ⟶ P`
```
X₁' --i₁'--> P'        X₂' --i₂'--> P'
|φ₁          |φP       |φ₂          |φP
v            v         v            v
X₁  --i₁-->  P         X₂  --i₂-->  P
```
with direct image comparisons `θ₁ : φP^* i₁_* 𝒪 ⟶ i₁'_* 𝒪`, `θ₂`
(`LocallyRingedSpace.Modules.directImageComparison`), a morphism `u' : X₁' ⟶ X₂'` over `P'` and a
morphism of `𝒪_P`-modules `φ : i₂_* 𝒪_{X₂} ⟶ i₁_* 𝒪_{X₁}` with `φP^*(φ) ≫ θ₁ = θ₂ ≫ u'^♯`. If
`φ₁^♯ : Γ(i₁⁻¹ V, 𝒪_{X₁}) → Γ(φ₁⁻¹ i₁⁻¹ V, 𝒪_{X₁'})` is injective, then `φ` is multiplicative and
unital on sections over `V` (`directImageAlgebraHom`), and compatible with the structure maps from
`Γ(V, 𝒪_P)` (`directImageAlgebraHom_c_app`).

In the other direction, two morphisms `u₁, u₂ : Y₁ ⟶ Y₂` over `X` with the same direct image map
`u^♯` have the same stalk maps on sections of `q₂_* 𝒪`
(`stalkMap_germ_eq_of_directImageUnitMap_eq`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

open SheafOfModules

section Algebra

variable {P P' X₁ X₂ X₁' X₂' : LocallyRingedSpace.{u}} {i₁ : X₁ ⟶ P} {i₂ : X₂ ⟶ P}
  {i₁' : X₁' ⟶ P'} {i₂' : X₂' ⟶ P'} {φP : P' ⟶ P} {φ₁ : X₁' ⟶ X₁} {φ₂ : X₂' ⟶ X₂}
  (w₁ : i₁' ≫ φP = φ₁ ≫ i₁) (w₂ : i₂' ≫ φP = φ₂ ≫ i₂) {u' : X₁' ⟶ X₂'}
  (eu' : u' ≫ i₂' = i₁')
  (φ : (pushforward i₂).obj (unit X₂.ringCatSheaf) ⟶ (pushforward i₁).obj (unit X₁.ringCatSheaf))

/-- `φ` on sections over `V`, as a map `Γ(i₂⁻¹ V, 𝒪_{X₂}) → Γ(i₁⁻¹ V, 𝒪_{X₁})`. -/
def directImageSectionsMap (V : Opens P) (r : X₂.presheaf.obj (op ((Opens.map i₂.base).obj V))) :
    X₁.presheaf.obj (op ((Opens.map i₁.base).obj V)) :=
  φ.val.app (op V) r

variable (hφ : (pullback φP).map φ ≫ directImageComparison w₁ =
    directImageComparison w₂ ≫ directImageUnitMap u' eu')

include hφ in
/-- The adjoint form of `φP^*(φ) ≫ θ₁ = θ₂ ≫ u'^♯`. -/
lemma comp_directImageComparisonAdjoint :
    φ ≫ directImageComparisonAdjoint w₁ = directImageComparisonAdjoint w₂ ≫
      (pushforward φP).map (directImageUnitMap u' eu') := by
  have := congrArg ((pullbackPushforwardAdjunction φP).homEquiv _ _) hφ
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at this
  simpa only [directImageComparison, Equiv.apply_symm_apply] using this

include hφ in
/-- If `φP^*(φ) ≫ θ₁ = θ₂ ≫ u'^♯`, then `φ₁^♯ (φ r) = u'^♯ (φ₂^♯ r)` on sections. -/
lemma directImageComparisonAdjointRingHom_directImageSectionsMap (V : Opens P)
    (r : X₂.presheaf.obj (op ((Opens.map i₂.base).obj V))) :
    directImageComparisonAdjointRingHom w₁ V (directImageSectionsMap φ V r) =
      directImageUnitMapRingHom u' eu' ((Opens.map φP.base).obj V)
        (directImageComparisonAdjointRingHom w₂ V r) := by
  have h := congrArg (fun k ↦ k.val.app (op V) r)
    (comp_directImageComparisonAdjoint w₁ w₂ eu' φ hφ)
  rw [← directImageComparisonAdjoint_val_app_eq, ← directImageComparisonAdjoint_val_app_eq,
    ← directImageUnitMap_val_app_eq]
  exact h

include hφ in
/-- `φ` as a ring homomorphism on sections over `V`. -/
def directImageAlgebraHom (V : Opens P)
    (hinj : Function.Injective (φ₁.c.app (op ((Opens.map i₁.base).obj V)))) :
    X₂.presheaf.obj (op ((Opens.map i₂.base).obj V)) →+*
      X₁.presheaf.obj (op ((Opens.map i₁.base).obj V)) where
  toFun := directImageSectionsMap φ V
  map_zero' := map_zero (φ.val.app (op V)).hom
  map_add' := map_add (φ.val.app (op V)).hom
  map_one' := by
    apply injective_directImageComparisonAdjointRingHom w₁ V hinj
    rw [directImageComparisonAdjointRingHom_directImageSectionsMap w₁ w₂ eu' φ hφ]
    simp only [map_one]
  map_mul' s t := by
    apply injective_directImageComparisonAdjointRingHom w₁ V hinj
    rw [directImageComparisonAdjointRingHom_directImageSectionsMap w₁ w₂ eu' φ hφ, map_mul, map_mul,
      map_mul, directImageComparisonAdjointRingHom_directImageSectionsMap w₁ w₂ eu' φ hφ,
      directImageComparisonAdjointRingHom_directImageSectionsMap w₁ w₂ eu' φ hφ]

include hφ in
/-- `φ` is compatible with the structure maps from `Γ(V, 𝒪_P)`. -/
lemma directImageAlgebraHom_c_app (V : Opens P)
    (hinj : Function.Injective (φ₁.c.app (op ((Opens.map i₁.base).obj V))))
    (a : P.presheaf.obj (op V)) :
    directImageAlgebraHom w₁ w₂ eu' φ hφ V hinj (i₂.c.app (op V) a) = i₁.c.app (op V) a := by
  have h₁ : directImageSectionsMap φ V
        ((show X₂.presheaf.obj (op ((Opens.map i₂.base).obj V)) from i₂.c.app (op V) a) * 1) =
      (show X₁.presheaf.obj (op ((Opens.map i₁.base).obj V)) from i₁.c.app (op V) a) *
        directImageSectionsMap φ V 1 := (φ.val.app (op V)).hom.map_smul a
        (1 : X₂.presheaf.obj (op ((Opens.map i₂.base).obj V)))
  have h₂ : directImageSectionsMap φ V 1 = 1 :=
    map_one (directImageAlgebraHom w₁ w₂ eu' φ hφ V hinj)
  rw [mul_one, h₂, mul_one] at h₁
  exact h₁

/-- `φ` on sections commutes with restriction. -/
lemma directImageSectionsMap_map {V V' : Opens P} (j : V' ⟶ V)
    (r : X₂.presheaf.obj (op ((Opens.map i₂.base).obj V))) :
    directImageSectionsMap φ V' (X₂.presheaf.map ((Opens.map i₂.base).map j).op r) =
      X₁.presheaf.map ((Opens.map i₁.base).map j).op (directImageSectionsMap φ V r) :=
  congrArg (fun k ↦ k.hom r) (φ.val.naturality j.op)

/-- A morphism `u : X₁ ⟶ X₂` over `P` with `u^♯ = φ` on sections has `u^♯ = φ`. -/
lemma directImageUnitMap_eq_of_forall {u : X₁ ⟶ X₂} (eu : u ≫ i₂ = i₁)
    (H : ∀ (V : Opens P) (r : X₂.presheaf.obj (op ((Opens.map i₂.base).obj V))),
      directImageUnitMapRingHom u eu V r = directImageSectionsMap φ V r) :
    directImageUnitMap u eu = φ := by
  refine hom_ext (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  exact (directImageUnitMap_val_app_eq u eu V.unop s).trans (H V.unop s)

end Algebra

section Germs

variable {X Y₁ Y₂ : LocallyRingedSpace.{u}} {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X}

/-- The germ at `y` of the transported section `u^♯ s` is `u_y` of the germ of `s` at `u(y)`. -/
lemma germ_directImageUnitMapRingHom (u : Y₁ ⟶ Y₂) (e : u ≫ q₂ = q₁) (W : Opens X)
    (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))) (y : Y₁)
    (hy : y ∈ (Opens.map q₁.base).obj W) (hy' : u.base y ∈ (Opens.map q₂.base).obj W) :
    Y₁.presheaf.germ _ y hy (directImageUnitMapRingHom u e W s) =
      u.stalkMap y (Y₂.presheaf.germ _ _ hy' s) := by
  subst e
  rw [LocallyRingedSpace.stalkMap_germ_apply]
  have h : directImageUnitMapRingHom u rfl W s = u.c.app (op ((Opens.map q₂.base).obj W)) s := by
    change Y₁.presheaf.map (𝟙 _) _ = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [h]
  rfl

/-- Two morphisms `u₁, u₂ : Y₁ ⟶ Y₂` over `X` with the same direct image map have the same stalk
maps on germs of sections of `q₂_* 𝒪_{Y₂}`. -/
lemma stalkMap_germ_eq_of_directImageUnitMap_eq {u₁ u₂ : Y₁ ⟶ Y₂} (e₁ : u₁ ≫ q₂ = q₁)
    (e₂ : u₂ ≫ q₂ = q₁) (h : directImageUnitMap u₁ e₁ = directImageUnitMap u₂ e₂) (W : Opens X)
    (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))) (y : Y₁)
    (hy₁ : u₁.base y ∈ (Opens.map q₂.base).obj W) (hy₂ : u₂.base y ∈ (Opens.map q₂.base).obj W) :
    u₁.stalkMap y (Y₂.presheaf.germ _ _ hy₁ s) = u₂.stalkMap y (Y₂.presheaf.germ _ _ hy₂ s) := by
  have hy : y ∈ (Opens.map q₁.base).obj W := by
    subst e₁
    exact hy₁
  have hs : directImageUnitMapRingHom u₁ e₁ W s = directImageUnitMapRingHom u₂ e₂ W s := by
    rw [← directImageUnitMap_val_app_eq, ← directImageUnitMap_val_app_eq, h]
  rw [← germ_directImageUnitMapRingHom u₁ e₁ W s y hy hy₁,
    ← germ_directImageUnitMapRingHom u₂ e₂ W s y hy hy₂, hs]

end Germs

end AlgebraicGeometry.LocallyRingedSpace.Modules
