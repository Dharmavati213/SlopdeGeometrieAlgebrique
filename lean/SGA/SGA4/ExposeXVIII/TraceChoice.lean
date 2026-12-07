/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.PoincareDualitySepClosed

/-!
# SGA 4, Exposé XVIII, 3.2.6: the choice of the trace

`PoincareDualitySepClosed` says that some linear form on `H^{2d}_c(W, ℤ/N)` gives a perfect pairing. Here `W` is
connected, and we show that every surjective linear form does (`existsUnique_ext_of_surjective`).

The proof: by duality, every linear form is a multiple of the given one. If it is surjective, the factor is a unit.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsSepClosed k]

/-- XVIII.3.2.6 and the trace. Let `k` be separably closed, `N` invertible in `k`, `W` smooth over `k` of dimension `d`,
noetherian and connected, and `j : W → X` a compactification. For every surjective linear form `τ` on
`H^{2d}_c(W, ℤ/N)`, the pairing `(x, y) ↦ τ(x ∘ j_! y)` is perfect: for `i + j = 2d` and every sheaf `F` of
`ℤ/N`-modules, each map of groups `H^i_c(W, F) → ℤ/N` is `x ↦ τ(x ∘ j_! y)` for exactly one `y` in `Ext^j(F, ℤ/N)`.

So the choice of the trace does not matter, up to a unit of `ℤ/N`. For curves, SGA's trace of XVIII.1.1.3 is an isomorphism,
so on paper it is one of these `τ`. In Lean `curveTrace` is about abelian sheaves and `μ_n`; its source is not identified
with the group used here. -/
theorem existsUnique_ext_of_surjective (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] [ConnectedSpace W] (jc : CompactificationOf (Over.mk f))
    (τ : Ext (unitSheaf (X := jc.space) N)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion).obj (unitSheaf (X := W) N))
        (2 * d) →+ ZMod N) (hτ : Function.Surjective τ)
    (F : EtaleModules.{u, 0} (ZMod N) W) (i j : ℕ) (h : i + j = 2 * d)
    (φ : Ext (unitSheaf (X := jc.space) N)
      ((etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion).obj F) i →+ ZMod N) :
    ∃! y : Ext F (unitSheaf (X := W) N) j, ∀ x,
      τ (x.comp (y.mapExactFunctor (etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion)) h) =
        φ x := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  obtain ⟨t, ht⟩ := exists_trace_forall_existsUnique_ext N hN d f jc
  -- `τ` is a multiple of `t`
  obtain ⟨y₀, hy₀, -⟩ := ht (unitSheaf (X := W) N) (2 * d) 0 (add_zero _) τ
  obtain ⟨w, rfl⟩ := Ext.addEquiv₀.symm.surjective y₀
  obtain ⟨c, rfl⟩ := exists_eq_nsmul_id w
  have hc : ∀ x, (c : ZMod N) * t x = τ x := by
    intro x
    rw [← hy₀ x]
    have h1 : (Ext.addEquiv₀.symm (c • 𝟙 (unitSheaf (X := W) N))).mapExactFunctor
        (etaleModuleExtensionByZero.{u, 0} (ZMod N) jc.immersion) = c • Ext.mk₀ (𝟙 _) := by
      refine (Ext.mapExactFunctor_mk₀ _ _).trans ?_
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      exact map_nsmul (Ext.addEquiv₀.symm) c (𝟙 _)
    have h2 : x.comp (c • Ext.mk₀ (𝟙 _)) (add_zero (2 * d)) = c • x := by
      refine (map_nsmul (Ext.bilinearComp _ _ _ _ _ _ (add_zero (2 * d)) x) c _).trans ?_
      exact congrArg (c • ·) (Ext.comp_mk₀_id x)
    rw [h1, h2, map_nsmul, nsmul_eq_mul]
  obtain ⟨x₁, hx₁⟩ := hτ 1
  let u : (ZMod N)ˣ := Units.mkOfMulEqOne (c : ZMod N) (t x₁) ((hc x₁).trans hx₁)
  have hu : ∀ a b : ZMod N, (c : ZMod N) * a = b ↔ a = (↑u⁻¹ : ZMod N) * b := by
    intro a b
    have : (c : ZMod N) = ↑u := rfl
    rw [this, Units.eq_inv_mul_iff_mul_eq]
  obtain ⟨y, hy, hy'⟩ := ht F i j h ((AddMonoidHom.mulLeft (↑u⁻¹ : ZMod N)).comp φ)
  refine ⟨y, fun x => ?_, fun y' h' => hy' y' fun x => ?_⟩
  · rw [← hc]
    exact (hu _ _).2 (hy x)
  · exact (hu _ _).1 ((hc _).trans (h' x))

end SGA.SGA4.ExposeXVIII
