/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.EckmannHilton
import SGA.Foundations.GroupScheme.LieBaseChange
import SGA.Foundations.GroupScheme.LieGood
import SGA.Foundations.GroupScheme.LieInvariant

/-!
# SGA 3, Exposé II, §§2–3: dual numbers, tangent bundles, condition (E)

Functors on schemes over `S` are presheaves on `Over S`. The ring functor `O_S` is `structureRing
S`. The definitions make sense on any category with a ring functor and square-zero thickenings
(the class `SquareZero`); schemes over `S` are an example.

A free module of finite type over `O_T` is given by its sections `M`, a free module of finite type
over `Γ(T, 𝒪_T)`.

The description of `T_{X/S}` by differentials is done for affine `X` over an affine base: 2.2.2 in
`TangentBundleAffine`, 3.3 and 3.6.1 in `AffineTangentVectors`, 3.3.1 in `SectionTangentVectors`,
3.7.1 in `EtaleTangentVectors`. Missing: §1; these for `X` not affine; the tangent bundles of
functors of homomorphisms (3.11–3.14).
-/

universe u s w v

open CategoryTheory Opposite AlgebraicGeometry SquareZero

namespace SGA.SGA3.ExposeII

section Schemes

variable {S : Scheme.{u}}

/-- II.2.1: the scheme `I_T(M)` over `S`, for a scheme `T` over `S`. SGA has `T = S` and any
quasi-coherent module; here `M` is a module over `Γ(T, 𝒪_T)`, and the scheme is `T ×_{Spec Γ(T,
𝒪_T)} Spec(Γ(T, 𝒪_T) ⊕ M)`. This is SGA's scheme for the quasi-coherent module that `M` defines.
-/
noncomputable alias squareZeroScheme := AlgebraicGeometry.SquareZeroScheme.obj

/-- II.2.1: the points of `I_T(M)`. Schemes over `S` have square-zero thickenings: a map `T' ⟶
I_T(M)` is a map `f : T' ⟶ T` with an additive map `φ : M → Γ(T', 𝒪)` such that `φ(a m) = f^*(a)
φ(m)` and `φ(m) φ(n) = 0`. -/
@[instance_reducible]
noncomputable def squareZeroStructureRing (S : Scheme.{u}) : SquareZero (structureRing S) :=
  inferInstance

/-- II.2.1: the functions on `I_T(M)` are the sums `a + m`, for `M` free of finite type. -/
theorem isSplit_structureRing (S : Scheme.{u}) : IsSplit (structureRing S) := inferInstance

/-- II.2.1.2: the scheme of dual numbers commutes with base change, `I_{T'} = T' ×_T I_T`. -/
theorem isPullback_dual {T T' : Over S} (f : T' ⟶ T) :
    IsPullback (dualMap (structureRing S) f) (ρ (structureRing S) T' _) (ρ (structureRing S) T _)
      f :=
  isPullback_dualMap (structureRing S) f

/-- II.2.2: for a scheme `X` over `S`, a map `I_T(M × N) ⟶ X` is the same as a pair of maps
`I_T(M) ⟶ X` and `I_T(N) ⟶ X` that agree on `T`. Here `M` and `N` are free of finite type; SGA
allows any quasi-coherent modules. (Uniqueness.) -/
alias hom_ext_squareZero_prod := AlgebraicGeometry.SquareZeroPushout.over_hom_ext_prod

/-- II.2.2: the same, existence. -/
alias exists_desc_squareZero_prod := AlgebraicGeometry.SquareZeroPushout.over_exists_desc_prod

/-- II.3.5.1: every functor represented by a scheme satisfies (E). -/
alias conditionE_of_representableBy :=
  AlgebraicGeometry.SquareZeroPushout.conditionE_of_representableBy

end Schemes

section Functors

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O]

/-- II.2.1.1: the map `a^*` on the scheme of dual numbers, for a function `a` (SGA has any
endomorphism of `M`; see `SquareZero.mapLin`). -/
alias scale := CategoryTheory.SquareZero.scale

/-- II.2.1: `I_T(M)` is a contravariant functor of `M`. -/
alias mapLin := CategoryTheory.SquareZero.mapLin

/-- II.3.1, 3.4.2: the points of the tangent bundle `T_X(M)` over `x ∈ X(T)`. -/
alias TangentAt := CategoryTheory.TangentAt

/-- II.3.5: condition (E). -/
alias ConditionE := CategoryTheory.ConditionE

/-- II.3.5: condition (E) says that a square of sets is cartesian. -/
theorem conditionE_iff_isPullback (X : Cᵒᵖ ⥤ Type s) : CategoryTheory.ConditionE O X ↔
    ∀ (T : C) (M N : Type w) [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N]
      [Module (O.obj (op T)) N] [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
      [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N],
      IsPullback (X.map (SquareZero.mapLin O (LinearMap.fst (O.obj (op T)) M N)).op)
        (X.map (SquareZero.mapLin O (LinearMap.snd (O.obj (op T)) M N)).op)
        (X.map (zero O T M).op) (X.map (zero O T N).op) := by
  constructor
  · intro h T M N _ _ _ _ _ _ _ _
    rw [Limits.Types.isPullback_iff]
    refine ⟨?_, fun x y hxy ↦ h.ext hxy.1 hxy.2, fun a b hab ↦ ?_⟩
    · rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, zero_mapLin, zero_mapLin]
    · obtain ⟨x, hx₁, hx₂⟩ := h.exists_lift a b hab
      exact ⟨x, hx₁, hx₂⟩
  · intro h
    exact
      { ext := fun {T M N _ _ _ _ _ _ _ _ x y} h₁ h₂ ↦
          ((Limits.Types.isPullback_iff _ _ _ _).mp (h T M N)).2.1 x y ⟨h₁, h₂⟩
        exists_lift := fun {T M N _ _ _ _ _ _ _ _} a b hab ↦ by
          obtain ⟨x, hx₁, hx₂⟩ := ((Limits.Types.isPullback_iff _ _ _ _).mp (h T M N)).2.2 a b hab
          exact ⟨x, hx₁, hx₂⟩ }

variable {O} {X Y : Cᵒᵖ ⥤ Type s} [CategoryTheory.ConditionE O X] {T T' : C} {x : X.obj (op T)}
  {M N : Type w}
  [AddCommGroup M] [Module (O.obj (op T)) M] [AddCommGroup N] [Module (O.obj (op T)) N]
  [Module.Free (O.obj (op T)) M] [Module.Finite (O.obj (op T)) M]
  [Module.Free (O.obj (op T)) N] [Module.Finite (O.obj (op T)) N]

/-- II.3.5.1, 3.6: if `X` satisfies (E), the tangent vectors of `X` at `x ∈ X(T)` form an
`O(T)`-module. -/
@[instance_reducible]
noncomputable def moduleTangentAt : Module (O.obj (op T)) (CategoryTheory.TangentAt O X x M) :=
  inferInstance

/-- II.3.5.1: if `X` satisfies (E), a tangent vector with values in `M × N` is a pair of tangent
vectors; the identification is linear. -/
noncomputable alias tangentAtProdEquiv := CategoryTheory.TangentAt.prodEquiv

omit [CategoryTheory.ConditionE O X] [Module.Free (O.obj (op T)) M]
  [Module.Finite (O.obj (op T)) M] in
/-- II.3.7: tangent vectors are functorial in `X`, and an injective map `X ⟶ Y` is injective on
tangent vectors. -/
theorem push_injective (φ : X ⟶ Y) (h : ∀ U, Function.Injective (φ.app U)) :
    Function.Injective (CategoryTheory.TangentAt.push (O := O) (x := x) (M := M) φ) :=
  CategoryTheory.TangentAt.push_injective φ h

/-- II.3.7 bis: the map on tangent vectors defined by `X ⟶ Y` is linear. -/
noncomputable alias pushLinear := CategoryTheory.TangentAt.pushₗ

/-- II.3.4 bis: the restriction of tangent vectors along `T' ⟶ T` respects sums. -/
alias restrict_add := CategoryTheory.TangentAt.restrict_add

/-- II.3.4 bis: the restriction of tangent vectors along `T' ⟶ T` respects multiples. -/
alias restrict_smul := CategoryTheory.TangentAt.restrict_smul

end Functors

section Groups

/-- II.3.9.0: the group `Lie(G/S, M)(T)`, for a group functor `G`. -/
alias LieGroup := CategoryTheory.Lie

/-- II.3.9, 3.9.3: for a group functor `G` that satisfies (E), the group law of `Lie(G/S, M)` that
comes from `G` and the one that comes from (E) are equal. (SGA states 3.9 for functors in H-sets.)
-/
noncomputable alias lieEquivTangentAt := CategoryTheory.Lie.equivTangentAt

/-- II.3.9.2 (and 3.9.1): for a functor in monoids that satisfies (E), an element over `I(T, M)` is
invertible if and only if its restriction to `T` is. (SGA states 3.9.1 for functors in H-sets.) -/
alias isUnit_iff_isUnit_restrict := CategoryTheory.MonoidTangent.isUnit_iff

/-- II.3.9.4: the map of Lie groups defined by `g ↦ g^n` is multiplication by `n`. -/
alias val_zsmul := CategoryTheory.Lie.val_zsmul

/-- II.3.10 for sets: if two laws with units satisfy `(a · b) * (c · d) = (a * c) · (b * d)`, they
are equal. SGA states this for objects of any category. -/
alias eckmannHilton_mul := EckmannHilton.mul

/-- II.3.10 for sets: and they are commutative. -/
alias eckmannHilton_mul_comm := EckmannHilton.mul_comm

/-- II.3.8, 3.8 bis: the product of two group functors that satisfy (E) satisfies (E), and the Lie
module of the product is the product. (SGA has any functors, and the whole tangent bundle.) -/
noncomputable alias lieProdEquiv := CategoryTheory.LieProd.equiv

/-- II.3.4, 3.4 bis: the Lie algebra commutes with base change `S' ⟶ S`, as a group. Here for `M =
O`. -/
noncomputable alias lieBaseChangeEquiv := AlgebraicGeometry.LieBaseChange.lieEquiv

/-- II.3.4 bis: the identification of `lieBaseChangeEquiv` is linear. -/
alias lieBaseChangeEquiv_smul := AlgebraicGeometry.LieBaseChange.lieEquiv_smul

/-- II.3.4 bis, 4.7.2: the identification of `lieBaseChangeEquiv` respects the bracket. -/
alias lieBaseChangeEquiv_bracket := AlgebraicGeometry.LieBaseChange.lieEquiv_bracket

end Groups

end SGA.SGA3.ExposeII
