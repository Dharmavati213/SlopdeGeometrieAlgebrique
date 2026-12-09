/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieCotangent
import SGA.Foundations.GroupScheme.LieAffineScheme
import Mathlib.LinearAlgebra.Contraction


/-!
# SGA 3, Exposé II, 4.11.6 and 4.11.7 for affine groups: `𝓛ie = ω^∨`, and base change

Let `G = Spec A` be an affine group over `S = Spec R` with `ω_{G/S} = I / I²` finitely generated and
projective (SGA: locally free of finite type). `Lie(G/S)` with values in an `R`-algebra `B` is the
module of derivations at the unit `A → B` (`pointDerivations`, `LieAffineScheme.lieEquiv`).

* `lieBaseEquivDual`: **4.11.6**, `𝓛ie(G/S)(S) = ω^∨`.
* `tensorDualEquivHom`: `B ⊗_R L^∨ ≅ Hom_R(L, B)`, `B`-linearly, for `L` finite projective
  (mathlib's `dualTensorHomEquiv`, with the `B`-linearity).
* `pointDerivationsBaseChange`: **4.11.7**, `Lie(G/S)(B) ≅ B ⊗_R Lie(G/S)(R)`, so the `𝒪_S`-module
  `𝓛ie(G/S)` is `ω^∨` and commutes with base change. Without the hypothesis it does not (SGA's
  remark after 4.11.6).
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeII

section Free

variable {R : Type u} [CommRing R] (B : Type u) [CommRing B] [Algebra R B]

/-- `B ⊗_R L^∨ ≅ Hom_R(L, B)`, `B`-linearly, for `L` finitely generated and projective over `R`. -/
noncomputable def tensorDualEquivHom (L : Type u) [AddCommGroup L] [Module R L] [Module.Finite R L]
    [Module.Projective R L] : B ⊗[R] Module.Dual R L ≃ₗ[B] (L →ₗ[R] B) :=
  let e₀ : B ⊗[R] Module.Dual R L ≃ₗ[R] (L →ₗ[R] B) :=
    (TensorProduct.comm R B (Module.Dual R L)).trans (dualTensorHomEquiv R L B)
  have ht (b : B) (f : Module.Dual R L) (m : L) : e₀ (b ⊗ₜ f) m = f m • b := rfl
  have hs (c : B) (x : B ⊗[R] Module.Dual R L) : e₀ (c • x) = c • e₀ x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul b f =>
      ext m
      rw [TensorProduct.smul_tmul', ht, LinearMap.smul_apply, ht, smul_eq_mul, smul_eq_mul,
        mul_smul_comm]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  { e₀ with map_smul' := hs }

variable (R) (A : Type u) [CommRing A] [HopfAlgebra R A]
  [Module.Finite R (augmentationIdeal R A).Cotangent]
  [Module.Projective R (augmentationIdeal R A).Cotangent]

/-- **II 4.11.7** for affine `G = Spec A` over `S = Spec R` with `ω_{G/S}` locally free of finite
type (here: finitely generated and projective): the derivations at the unit with values in an
`R`-algebra `B` are `B ⊗_R Lie(G/S)(S)`, so `𝓛ie(G/S)` commutes with base change. -/
noncomputable def pointDerivationsBaseChange :
    pointDerivations R A B ≃ₗ[B] B ⊗[R] pointDerivations R A R :=
  (pointDerivationsEquivCotangent (R := R) (A := A) (B := B)).trans
    ((tensorDualEquivHom B (augmentationIdeal R A).Cotangent).symm.trans
      (LinearEquiv.baseChange R B _ _
        (pointDerivationsEquivCotangent (R := R) (A := A) (B := R)).symm))

end Free

section Base

open CategoryTheory Opposite AlgebraicGeometry LieAffineScheme

variable (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- **II 4.11.6** for an affine group `G = Spec A` over `S = Spec R`: the sections of `𝓛ie(G/S)`
over `S` are the dual `ω^∨ = Hom_R(I / I², R)` of `ω_{G/S}` (as groups; `Γ(S, 𝒪_S) = R` through
`baseRingEquiv`). -/
noncomputable def lieBaseEquivDual :
    Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) (base R)
      ((structureRing (Spec (.of R))).obj (op (base R))) ≃+
      Module.Dual R (augmentationIdeal R A).Cotangent :=
  (lieEquiv.toAddEquiv.trans (AffineLie.pointDerivationsBase _ (baseRingEquiv R))).trans
    (pointDerivationsEquivCotangent (R := R) (A := A) (B := R)).toAddEquiv

end Base

end SGA.SGA3.ExposeII
