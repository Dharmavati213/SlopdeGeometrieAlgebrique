/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Morphisms

/-!
# SGA 3, Exposé XXIII, 1.5: pinned root data

A *pinned root datum* is a root datum with a system of simple roots (here a `RootPairing.Base`), and
a *`p`-morphism of pinned root data* is a `p`-morphism of root data (XXI 6.8, `PMorphism`) taking
simple roots to simple roots (`PMorphism.IsPinned`). For XXIII 1.6 one needs that they form a
category: `p`-morphisms compose (`PMorphism.comp`, with `q(α)` multiplied), the identity is one
(`PMorphism.id`), and both respect the simple roots (`IsPinned.comp`, `isPinned_id`).

In `PMorphism P Q p` the bijection of roots goes from the roots of `Q` to those of `P`
(`indexEquiv : ι₂ ≃ ι`); SGA's `d : R → R'` is its inverse, and `d(Δ) = Δ'` reads
`indexEquiv '' Δ' = Δ`.
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M N ι₂ M₂ N₂ ι₃ M₃ N₃ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] [AddCommGroup M₃] [AddCommGroup N₃]
  {P : RootDatum ι M N} {Q : RootDatum ι₂ M₂ N₂} {R : RootDatum ι₃ M₃ N₃} {p : ℕ}

namespace PMorphism

variable (P p) in
/-- XXI 6.8: the identity is a `p`-morphism, with root exponents `1`. -/
def id : PMorphism P P p := powMul P p 0

/-- XXI 6.8: the composite of two `p`-morphisms is a `p`-morphism; the root exponents multiply. -/
def comp (g : PMorphism Q R p) (f : PMorphism P Q p) : PMorphism P R p where
  weightMap := g.weightMap ∘ₗ f.weightMap
  coweightMap := f.coweightMap ∘ₗ g.coweightMap
  indexEquiv := g.indexEquiv.trans f.indexEquiv
  exponent i := g.exponent i + f.exponent (g.indexEquiv i)
  transpose x n := by
    rw [LinearMap.comp_apply, g.transpose, f.transpose, LinearMap.comp_apply]
  weightMap_root i := by
    rw [LinearMap.comp_apply, Equiv.trans_apply, f.weightMap_root, map_nsmul, g.weightMap_root,
      smul_smul, pow_add, mul_comm]
  coweightMap_coroot i := by
    rw [LinearMap.comp_apply, g.coweightMap_coroot, map_nsmul, f.coweightMap_coroot, smul_smul,
      Equiv.trans_apply, pow_add]

lemma q_comp (g : PMorphism Q R p) (f : PMorphism P Q p) (i : ι₃) :
    (g.comp f).q i = g.q i * f.q (g.indexEquiv i) := pow_add _ _ _

/-- **XXIII 1.5**: a `p`-morphism of pinned root data `(P, Δ) → (Q, Δ')` takes the simple roots
to the simple roots: `d(Δ) = Δ'`, with `d` the inverse of `indexEquiv`. -/
def IsPinned (f : PMorphism P Q p) (b : P.Base) (b₂ : Q.Base) : Prop :=
  f.indexEquiv '' (b₂.support : Set ι₂) = b.support

lemma isPinned_id (b : P.Base) : (id P p).IsPinned b b := by
  simp [IsPinned, id, powMul]

lemma IsPinned.comp {g : PMorphism Q R p} {f : PMorphism P Q p} {b : P.Base} {b₂ : Q.Base}
    {b₃ : R.Base} (hg : g.IsPinned b₂ b₃) (hf : f.IsPinned b b₂) : (g.comp f).IsPinned b b₃ := by
  unfold IsPinned at hg hf ⊢
  change (g.indexEquiv.trans f.indexEquiv) '' _ = _
  rw [Equiv.coe_trans, Set.image_comp, hg, hf]

end PMorphism

end SGA.SGA3.ExposeXXI
