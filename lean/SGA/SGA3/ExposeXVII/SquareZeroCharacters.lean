/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.GroupSheaves

/-!
# SGA 3, Exposé XVII, 2.6: homomorphisms `𝔾_a ⟶ 𝔾_m` over a base with nilpotents

Let `ε ∈ Γ(S, 𝒪_S)` with `ε² = 0`.

* `gaToGmOfSqZero`: **2.6**, `u ↦ 1 + ε u` is a homomorphism of presheaves of groups
  `𝔾_{a,S} ⟶ 𝔾_{m,S}` on `S`-schemes (`Ga`, `Gm` of SGA 1 XI 5.1).
* `gaToGmOfSqZero_ne_one`: if `ε ≠ 0` it is not trivial. So 2.4 (ii), `Hom(U, M) = e` over a
  field, does not extend to such bases.

The groups are the presheaves of points; SGA passes to the representing group schemes by Yoneda.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeXVII

variable {S : Scheme.{u}} (ε : Γ(S, ⊤)) (hε : ε * ε = 0)

include hε in
/-- The image `ε_T` of `ε` in `Γ(T, 𝒪_T)` has square zero. -/
lemma appTop_mul_self_eq_zero (T : Over S) : T.hom.appTop ε * T.hom.appTop ε = 0 := by
  rw [← map_mul, hε, map_zero]

/-- The unit `1 + ε u` of `Γ(T, 𝒪_T)`, for `ε² = 0`. -/
def onePlusEpsUnit (T : Over S) (u : Γ(T.left, ⊤)) : Γ(T.left, ⊤)ˣ where
  val := 1 + T.hom.appTop ε * u
  inv := 1 - T.hom.appTop ε * u
  val_inv := by
    have := appTop_mul_self_eq_zero ε hε T
    linear_combination (-(u * u)) * this
  inv_val := by
    have := appTop_mul_self_eq_zero ε hε T
    linear_combination (-(u * u)) * this

/-- XVII 2.6: for `ε` in `Γ(S, 𝒪_S)` with `ε² = 0`, `u ↦ 1 + ε u` is a homomorphism of presheaves
of groups `𝔾_{a,S} ⟶ 𝔾_{m,S}`. -/
def gaToGmOfSqZero : SGA1.ExposeXI.Ga S ⟶ SGA1.ExposeXI.Gm S where
  app T := GrpCat.ofHom
    { toFun := fun u ↦ onePlusEpsUnit ε hε T.unop (Multiplicative.toAdd u)
      map_one' := Units.ext (by simp [onePlusEpsUnit])
      map_mul' := fun u v ↦ Units.ext (by
        have := appTop_mul_self_eq_zero ε hε T.unop
        simp only [onePlusEpsUnit, toAdd_mul, Units.val_mul]
        linear_combination (-(Multiplicative.toAdd u * Multiplicative.toAdd v)) * this) }
  naturality T T' f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun u ↦ Units.ext ?_)
    have hw : f.unop.left.appTop (T.unop.hom.appTop ε) = T'.unop.hom.appTop ε := by
      rw [← Over.w f.unop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change 1 + T'.unop.hom.appTop ε *
        f.unop.left.appTop (Multiplicative.toAdd (α := Γ(T.unop.left, ⊤)) u) =
      f.unop.left.appTop (1 + T.unop.hom.appTop ε * Multiplicative.toAdd (α := Γ(T.unop.left, ⊤)) u)
    rw [map_add, map_mul, map_one, hw]

/-- The value of `gaToGmOfSqZero` at `u` is `1 + ε u`. -/
lemma gaToGmOfSqZero_app_apply (T : (Over S)ᵒᵖ) (u : Γ(T.unop.left, ⊤)) :
    Units.val (α := Γ(T.unop.left, ⊤)) ((gaToGmOfSqZero ε hε).app T (Multiplicative.ofAdd u)) =
      1 + T.unop.hom.appTop ε * u := rfl

/-- XVII 2.6: if `ε ≠ 0`, the homomorphism `u ↦ 1 + ε u` is not trivial: on `S` itself it sends
`1` to `1 + ε`. So `Hom_{S-gr}(𝔾_a, 𝔾_m)` is not trivial, unlike over a field (2.4). -/
theorem gaToGmOfSqZero_ne_one (hε0 : ε ≠ 0) :
    (gaToGmOfSqZero ε hε).app (op (Over.mk (𝟙 S))) (Multiplicative.ofAdd (1 : Γ(S, ⊤))) ≠ 1 := by
  intro h
  have h1 := congrArg (Units.val (α := Γ(S, ⊤))) h
  change (1 : Γ(S, ⊤)) + (𝟙 S : S ⟶ S).appTop ε * 1 = 1 at h1
  rw [Scheme.Hom.id_appTop, mul_one, add_eq_left] at h1
  exact hε0 h1

end SGA.SGA3.ExposeXVII
