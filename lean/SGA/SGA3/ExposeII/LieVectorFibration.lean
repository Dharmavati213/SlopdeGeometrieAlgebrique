/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeI.VectorGroups
import SGA.Foundations.GroupScheme.LieAffineScheme
import SGA.Foundations.GroupScheme.LieCotangent
import SGA.Foundations.GroupScheme.LieConstructions
import SGA.SGA3.ExposeXIX.RootSpaces


/-!
# SGA 3, Exposé II, 4.11.3 for affine groups: `Lie(G/S)` is the vector group `V(ω_{G/S})`

Let `G = Spec A` be an affine group over `S = Spec R`, and `ω_{G/S} = I / I²` with `I` the
augmentation ideal of `A`.

* `lieEquivVectorFibration`: **II 4.11.3**. For every scheme `T` over `S`, `Lie(G/S)(T)` is the
  set of `T`-points of `V(ω_{G/S}) = Spec Sym_R(I / I²)` (`ExposeI/VectorGroups`): an element `x`
  goes to the point with `[a] ↦ D_x(a)` (`lieEquivVectorFibration_apply`), and sums go to
  products in the group scheme `V(ω_{G/S})` (`lieEquivVectorFibration_add`).

* `lieEquivVectorFibration_naturality`: the bijection is natural in `T`.

* `vectorFibrationBracket`: the bracket on the `T`-points of `V(ω_{G/S})`, transported from
  `Lie(G/S)(T)` (`lieEquivVectorFibration_bracket`). It is natural in `T`
  (`vectorFibrationBracket_naturality`), additive for the group law
  (`vectorFibrationBracket_mul_left`) and alternating (`vectorFibrationBracket_self`): the structure
  of `S`-scheme in Lie rings.

* `vectorFibrationSMul`: `Γ(T, 𝒪_T)` acts on the `T`-points of `V(ω_{G/S})` (through
  `ExposeI.vectorFibrationPoints`); `lieEquivVectorFibration` is linear
  (`lieEquivVectorFibration_smul`) and the bracket is linear (`vectorFibrationBracket_smul_left`).

Base change of `𝕃ie` is in `LieVectorFibrationBaseChange`. Missing: finite products.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry LieAffineScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeII

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] (T : Over (Spec (.of R)))

/-- **II 4.11.3** for an affine group `G = Spec A` over `S = Spec R`: `Lie(G/S)` is represented by
the vector fibration `V(ω_{G/S})`, `ω_{G/S} = I / I²` (`I` the augmentation ideal of `A`):
`Lie(G/S)(T) ≅ V(ω_{G/S})(T)` for every scheme `T` over `S`. -/
noncomputable def lieEquivVectorFibration :
    Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
        ((structureRing (Spec (.of R))).obj (op T)) ≃
      (T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :=
  ((lieEquiv.trans pointDerivationsEquivCotangent).toEquiv.trans
    (ExposeI.semilinearEquivLinear T).symm).trans (ExposeI.vectorFibrationPoints T).symm

lemma lieEquivVectorFibration_apply
    (x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) (a : augmentationIdeal R A) :
    ExposeI.vectorFibrationPoints T (lieEquivVectorFibration T x)
      ((augmentationIdeal R A).toCotangent a) = (lieEquiv x).1 a := by
  simp [lieEquivVectorFibration]
  rfl

/-- The sum in `Lie(G/S)(T)` is the group law of the vector group `V(ω_{G/S})`. -/
lemma lieEquivVectorFibration_add
    (x y : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    lieEquivVectorFibration T (x + y) =
      lieEquivVectorFibration T x * lieEquivVectorFibration T y := by
  apply (ExposeI.vectorGroupPoints T).injective
  rw [map_mul]
  apply Multiplicative.toAdd.injective
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective w
  change ExposeI.vectorFibrationPoints T _ _ =
    ExposeI.vectorFibrationPoints T _ _ + ExposeI.vectorFibrationPoints T _ _
  rw [lieEquivVectorFibration_apply, lieEquivVectorFibration_apply, lieEquivVectorFibration_apply,
    map_add]
  rfl

section Naturality

/-- **II 4.11.3**, naturality: `lieEquivVectorFibration` is compatible with base change `T' ⟶ T`. -/
lemma lieEquivVectorFibration_naturality {T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    lieEquivVectorFibration T' (Lie.dualRestrict g x) = g ≫ lieEquivVectorFibration T x := by
  apply (ExposeI.vectorFibrationPoints T').injective
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective w
  rw [ExposeI.vectorFibrationPoints_comp, lieEquivVectorFibration_apply,
    lieEquivVectorFibration_apply, lieEquiv_apply, lieEquiv_apply, Lie.mapHom_dualRestrict]
  have h := ExposeXIX.pointDerivation_dualRestrict (O := structureRing (Spec (.of R))) g
    (Lie.mapHom (pointsIso (R := R) (A := A)).hom x)
  exact congr($h (a : A))

end Naturality

section Bracket

variable {T}

/-- The bracket of `𝕃ie(G/S) = V(ω_{G/S})` on `T`-points, transported from `Lie(G/S)(T)`. -/
noncomputable def vectorFibrationBracket
    (p q : T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :
    T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent :=
  lieEquivVectorFibration T ⁅(lieEquivVectorFibration T).symm p,
    (lieEquivVectorFibration T).symm q⁆

/-- **II 4.11.3**: `lieEquivVectorFibration` respects the brackets. -/
lemma lieEquivVectorFibration_bracket
    (x y : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    lieEquivVectorFibration T ⁅x, y⁆ =
      vectorFibrationBracket (lieEquivVectorFibration T x) (lieEquivVectorFibration T y) := by
  simp [vectorFibrationBracket]

/-- **II 4.11.3**: the bracket of `𝕃ie(G/S)` is natural in `T`, so `V(ω_{G/S})` is an `S`-scheme in
Lie rings. -/
lemma vectorFibrationBracket_naturality {T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (p q : T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :
    vectorFibrationBracket (g ≫ p) (g ≫ q) = g ≫ vectorFibrationBracket p q := by
  obtain ⟨x, rfl⟩ := (lieEquivVectorFibration T).surjective p
  obtain ⟨y, rfl⟩ := (lieEquivVectorFibration T).surjective q
  rw [← lieEquivVectorFibration_naturality, ← lieEquivVectorFibration_naturality,
    ← lieEquivVectorFibration_bracket, ← lieEquivVectorFibration_bracket,
    ← Lie.dualRestrict_bracket, lieEquivVectorFibration_naturality]

/-- The bracket of `𝕃ie(G/S)` is additive for the group law of `V(ω_{G/S})`. -/
lemma vectorFibrationBracket_mul_left
    (p p' q : T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :
    vectorFibrationBracket (p * p') q =
      vectorFibrationBracket p q * vectorFibrationBracket p' q := by
  obtain ⟨x, rfl⟩ := (lieEquivVectorFibration T).surjective p
  obtain ⟨x', rfl⟩ := (lieEquivVectorFibration T).surjective p'
  obtain ⟨y, rfl⟩ := (lieEquivVectorFibration T).surjective q
  rw [← lieEquivVectorFibration_add, ← lieEquivVectorFibration_bracket,
    ← lieEquivVectorFibration_bracket, ← lieEquivVectorFibration_bracket, add_lie,
    lieEquivVectorFibration_add]

variable (T) in
/-- The zero of `Lie(G/S)(T)` is the unit section of `V(ω_{G/S})`. -/
lemma lieEquivVectorFibration_zero : lieEquivVectorFibration (A := A) T 0 = 1 := by
  have h := lieEquivVectorFibration_add (A := A) T 0 0
  rw [add_zero] at h
  exact mul_eq_left.mp h.symm

/-- The bracket of `𝕃ie(G/S)` is alternating: `[p, p] = 1` (the unit section). -/
lemma vectorFibrationBracket_self
    (p : T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :
    vectorFibrationBracket p p = 1 := by
  obtain ⟨x, rfl⟩ := (lieEquivVectorFibration T).surjective p
  rw [← lieEquivVectorFibration_bracket, lie_self, lieEquivVectorFibration_zero]

/-- The action of `Γ(T, 𝒪_T)` on the `T`-points of `V(ω_{G/S})`, through
`ExposeI.vectorFibrationPoints`. -/
noncomputable def vectorFibrationSMul (a : Γ(T.left, ⊤))
    (p : T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :
    T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent :=
  (ExposeI.vectorFibrationPoints T).symm (a • ExposeI.vectorFibrationPoints T p)

/-- **II 4.11.3**: `lieEquivVectorFibration` is `Γ(T, 𝒪_T)`-linear. -/
lemma lieEquivVectorFibration_smul (a : (structureRing (Spec (.of R))).obj (op T))
    (x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    lieEquivVectorFibration T (a • x) =
      vectorFibrationSMul (show Γ(T.left, ⊤) from a) (lieEquivVectorFibration T x) := by
  apply (ExposeI.vectorFibrationPoints T).injective
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨b, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective w
  change _ = ExposeI.vectorFibrationPoints T ((ExposeI.vectorFibrationPoints T).symm
    ((show Γ(T.left, ⊤) from a) • ExposeI.vectorFibrationPoints T (lieEquivVectorFibration T x))) _
  rw [Equiv.apply_symm_apply, LinearMap.smul_apply, lieEquivVectorFibration_apply,
    lieEquivVectorFibration_apply, map_smul]
  rfl

/-- The bracket of `𝕃ie(G/S)` is `Γ(T, 𝒪_T)`-linear: `V(ω_{G/S})` is an `S`-scheme in
`𝒪_S`-Lie algebras. -/
lemma vectorFibrationBracket_smul_left (a : (structureRing (Spec (.of R))).obj (op T))
    (p q : T ⟶ ExposeI.vectorFibration R (augmentationIdeal R A).Cotangent) :
    vectorFibrationBracket (vectorFibrationSMul (show Γ(T.left, ⊤) from a) p) q =
      vectorFibrationSMul (show Γ(T.left, ⊤) from a) (vectorFibrationBracket p q) := by
  obtain ⟨x, rfl⟩ := (lieEquivVectorFibration T).surjective p
  obtain ⟨y, rfl⟩ := (lieEquivVectorFibration T).surjective q
  rw [← lieEquivVectorFibration_smul, ← lieEquivVectorFibration_bracket,
    ← lieEquivVectorFibration_bracket, smul_lie, lieEquivVectorFibration_smul]

end Bracket

end SGA.SGA3.ExposeII
