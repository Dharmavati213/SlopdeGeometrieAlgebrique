/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.CharP.Frobenius
import SGA.Foundations.GroupScheme.LieGood

/-!
# SGA 3, Exposé II, 4.3.3: the module with scalars acting through `r ↦ r ^ p`

In characteristic `p`, let `F` be the `O`-module with `F(T) = O(T)`, where `r` acts as multiplication
by `r ^ p`. SGA says that the map `d : F → Lie(F)` is the identity. But `d` sends `f` to `t • f`, and
`t • f = t ^ p f = 0`. So `d` is zero (`t_smul_frobeniusModule`).

The conclusion that SGA draws is still true: `F` is not a good module
(`not_isGoodModule_frobeniusModule`). But the reason in 4.3.3 is not: the map `d` always respects the
multiplication by functions (`smul_restrict_scale`, in `LieAlgebras`).
-/

universe w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) (p : ℕ) [Fact p.Prime]
  [∀ U, CharP (O.obj U) p]

/-- The module `O(U)`, where `r` acts as multiplication by `r ^ p`. -/
def frobeniusModuleObj (U : Cᵒᵖ) : ModuleCat.{w} (O.obj U) :=
  @ModuleCat.of (O.obj U) _ (O.obj U) _ (Module.compHom (O.obj U) (frobenius (O.obj U) p))

/-- II.4.3.3: the `O`-module `F` with `F(T) = O(T)`, where `r` acts as multiplication by `r ^ p`. -/
noncomputable def frobeniusModule : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat) where
  obj U := frobeniusModuleObj O p U
  map {U V} f :=
    ModuleCat.ofHom (X := frobeniusModuleObj O p U) (Y := (ModuleCat.restrictScalars
        ((O ⋙ forget₂ CommRingCat RingCat).map f).hom).obj (frobeniusModuleObj O p V))
      { toFun x := (O.map f).hom x
        map_add' := map_add (O.map f).hom
        map_smul' r x := by
          let y : O.obj U := x
          let s : O.obj U := r
          change (O.map f).hom (s ^ p * y) = ((O.map f).hom s) ^ p * (O.map f).hom y
          rw [map_mul, map_pow] }
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun x ↦ congr($(O.map_id U).hom x))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦ congr($(O.map_comp f g).hom x))

/-- The ring `O(T)`, as the set of sections of the module `F`. -/
def toFrobeniusModule {U : Cᵒᵖ} (x : O.obj U) : (frobeniusModule O p).obj U := x

lemma smul_frobeniusModule {U : Cᵒᵖ} (r x : O.obj U) :
    r • toFrobeniusModule O p x = toFrobeniusModule O p (r ^ p * x) := rfl

variable [SquareZero O]

/-- II.4.3.3: the map `d : F → Lie(F)`, `f ↦ t • f`, is zero. (In SGA it is said to be the identity.) -/
theorem t_smul_frobeniusModule {T : C} (z : (frobeniusModule O p).obj (op T)) :
    t O T • mres O (frobeniusModule O p) (ρ O T (O.obj (op T))) z = 0 := by
  have h : (t O T) ^ p = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
    rw [hn, pow_add, pow_two, t_mul_t, mul_zero]
  refine (smul_frobeniusModule O p (t O T) _).trans ?_
  rw [h]
  exact zero_mul (M₀ := O.obj (op (dual O T))) _

/-- II.4.3.3: the module `F` is not good, if some ring `O(T)` is not zero. -/
theorem not_isGoodModule_frobeniusModule {T : C} [Nontrivial (O.obj (op T))] :
    ¬ IsGoodModule O (frobeniusModule O p) := fun h ↦
  one_ne_zero (α := O.obj (op T))
    (h.isDualSplit.eq_zero (t_smul_frobeniusModule O p (toFrobeniusModule O p 1)))

end SGA.SGA3.ExposeII
