/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Data.ZMod.Basic
import SGA.SGA1.ExposeV.ExactFunctors

/-!
# SGA 1, V.6.12: an object that does not come from an exact functor

Let `H : C ⥤ C'` be an exact functor between Galois categories, such that the homomorphism
`u : π_{F'} → π_F` is injective. The first sentence of V.6.12 says that an object `X'` of `C'` need not be
isomorphic to some `H(X)`. The example here: the finite `ℤ/4`-sets, restricted to the subgroup with two
elements. The set with two elements that are exchanged is not a restriction.

The second sentence of V.6.12 is false (see `ExactFunctors`).
-/

noncomputable section

namespace SGA.SGA1.ExposeV

open CategoryTheory PreGaloisCategory

section Restriction

variable {G G' : Type} [Group G] [Group G'] [Finite G] [Finite G'] (f : G' →* G)

/-- The composite of the restriction of `G`-sets to `G'`-sets with the fibre functor. -/
instance fiberFunctor_res : FiberFunctor (Action.res FintypeCat.{0} f ⋙ Action.forget FintypeCat G') :=
  inferInstanceAs (FiberFunctor (Action.forget FintypeCat.{0} G))

/-- `G` as a finite set with the action of `G` by translations. -/
def translationSet (G : Type) [Group G] [Finite G] : Action FintypeCat.{0} G :=
  letI := Fintype.ofFinite G
  Action.FintypeCat.ofMulAction G (FintypeCat.of G)

/-- For an injective homomorphism `f : G' → G` of finite groups, the homomorphism `u` of the restriction of
`G`-sets to `G'`-sets is injective. -/
lemma injective_autWhiskerLeft_res (hf : Function.Injective f) :
    Function.Injective (autWhiskerLeft (Action.res FintypeCat.{0} f) (Action.forget FintypeCat G')) := by
  let := Fintype.ofFinite G
  let := Fintype.ofFinite G'
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  let j : translationSet G' ⟶ (Action.res FintypeCat.{0} f).obj (translationSet G) :=
    ⟨FintypeCat.homMk f, fun g ↦ by
      ext x
      exact map_mul f g x⟩
  have h1 : σ.hom.app ((Action.res FintypeCat.{0} f).obj (translationSet G)) = 𝟙 _ := by
    have h := autWhiskerLeft_hom_app (Action.res FintypeCat.{0} f) (Action.forget FintypeCat G') σ
      (translationSet G)
    rw [← h, MonoidHom.mem_ker.1 hσ]
    rfl
  have h2 : σ.hom.app (translationSet G') (1 : G') = (1 : G') := by
    apply hf
    have h := ConcreteCategory.congr_hom (σ.hom.naturality j) (1 : G')
    rw [h1] at h
    exact h.symm
  ext X x
  let φ : translationSet G' ⟶ X :=
    ⟨FintypeCat.homMk fun g : G' ↦ g • (show X.V from x), fun g ↦ by
      ext y
      exact mul_smul g (show G' from y) (show X.V from x)⟩
  have h3 : φ.hom (1 : G') = x := one_smul G' (show X.V from x)
  have h := ConcreteCategory.congr_hom (σ.hom.naturality φ) (1 : G')
  change σ.hom.app X (φ.hom (1 : G')) = φ.hom (σ.hom.app (translationSet G') (1 : G')) at h
  rw [h2, h3] at h
  exact h

end Restriction

/-- The inclusion of `ℤ/2` in `ℤ/4`, for groups written multiplicatively. -/
def twoToFour : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x ↦ if x = 0 then 0 else 2
      map_zero' := rfl
      map_add' := by decide }

lemma injective_twoToFour : Function.Injective twoToFour := by
  have h : ∀ x y : ZMod 2, (if x = 0 then (0 : ZMod 4) else 2) = (if y = 0 then 0 else 2) → x = y := by
    decide
  exact fun x y hxy ↦ h x y hxy

instance (n : ℕ) [NeZero n] : Finite (Multiplicative (ZMod n)) := inferInstanceAs (Finite (ZMod n))

/-- **V.6.12**, first sentence: there are an exact functor `H : C ⥤ C'` between Galois categories, such that
the homomorphism of fundamental groups is injective (the condition of V.6.8), and a connected object `X'` of
`C'` that is not isomorphic to any `H(X)`. Here `H` is the restriction of finite `ℤ/4`-sets to the subgroup
with two elements. -/
theorem exists_injective_autWhiskerLeft_and_isEmpty_iso :
    ∃ (C C' : Type 1) (_ : Category.{0} C) (_ : Category.{0} C') (_ : GaloisCategory C)
      (_ : GaloisCategory C') (H : C ⥤ C') (F' : C' ⥤ FintypeCat.{0}) (_ : FiberFunctor F')
      (_ : FiberFunctor (H ⋙ F')),
      Function.Injective (autWhiskerLeft H F') ∧
        ∃ X' : C', IsConnected X' ∧ ∀ X : C, IsEmpty (H.obj X ≅ X') := by
  let := Fintype.ofFinite (Multiplicative (ZMod 2))
  have hc : IsConnected (translationSet (Multiplicative (ZMod 2))) :=
    FintypeCat.Action.isConnected_of_transitive (Multiplicative (ZMod 2))
      (FintypeCat.of (Multiplicative (ZMod 2)))
  refine ⟨Action FintypeCat.{0} (Multiplicative (ZMod 4)), Action FintypeCat.{0} (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, inferInstance, inferInstance, Action.res FintypeCat.{0} twoToFour,
    Action.forget FintypeCat _, inferInstance, inferInstance,
    injective_autWhiskerLeft_res _ injective_twoToFour, translationSet (Multiplicative (ZMod 2)), hc,
    fun X ↦ ⟨fun e ↦ ?_⟩⟩
  let a : X.V ≃ Multiplicative (ZMod 2) :=
    FintypeCat.equivEquivIso.symm ((Action.forget FintypeCat _).mapIso e)
  let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let h : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : g * g = twoToFour h := by decide
  -- the generator of `ℤ/2` moves every point
  have ha (x : X.V) : a (g • g • x) = h * a x := by
    rw [smul_smul, hg]
    exact ConcreteCategory.congr_hom (e.hom.comm h) x
  let t (y : ZMod 2) : ZMod 2 := (a (g • a.symm (Multiplicative.ofAdd y))).toAdd
  have ht (y : ZMod 2) : t (t y) = 1 + y := by
    have h1 := ha (a.symm (Multiplicative.ofAdd y))
    rw [Equiv.apply_symm_apply] at h1
    change (a (g • a.symm (a (g • a.symm (Multiplicative.ofAdd y))))).toAdd = _
    rw [Equiv.symm_apply_apply, h1]
    rfl
  have key : ∀ t : ZMod 2 → ZMod 2, ¬ ∀ y, t (t y) = 1 + y := by decide
  exact key t ht

end SGA.SGA1.ExposeV
