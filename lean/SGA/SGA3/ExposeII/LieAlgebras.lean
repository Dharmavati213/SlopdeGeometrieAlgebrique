/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieCotangent
import SGA.Foundations.GroupScheme.LieGood
import SGA.Foundations.GroupScheme.LieInvariant
import SGA.Foundations.GroupScheme.LieUnits

/-!
# SGA 3, Exposé II, §4: the Lie algebra of a group

Group functors are presheaves of groups, on any category with a ring functor and square-zero
thickenings; for group schemes over `S` the category is `Over S`.

A remark on 4.3.3. The editors' note 65 says that the map `z ↦ t z` of 4.3.2 (7) need not respect
the multiplication by functions, and 6.3 a) gives as example the `O_S`-module `F = O_S` in
characteristic `p`, on which `r` acts as multiplication by `r^p`. In that example `t` acts on
`F(I(T))` as `t^p = 0`, so the map `z ↦ t z` is zero. It is not the identity, as stated there. In
fact the map always respects the multiplication by functions (`smul_restrict_scale`), as the
original text said. The module `F` is still not good.

Missing: 4.1.3–4.1.4; 4.2; 4.3; 4.5 and 4.7–4.8 for `Aut(F)` (here: for the units of a good
algebra); 4.11 for group schemes that are not affine over an affine base; 4.11.4 b), c), 4.11.5;
4.11.3, 4.11.4 a), 4.11.6–4.11.8 beyond affine `G` over an affine base (`LieVectorFibration`,
`LieVectorFibrationBaseChange`, `HopfKaehler`, `LieFreeBaseChange`, `LieMonomorphisms`).
-/

universe u s t' w v

open CategoryTheory Opposite AlgebraicGeometry SquareZero

namespace SGA.SGA3.ExposeII

section Functors

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G H : Cᵒᵖ ⥤ GrpCat.{s}} {T : C}

/-- II.4.1: the tangent group `G(I(T, M))` is the semidirect product of `G(T)` by `Lie(G/S,
M)(T)`. -/
noncomputable alias tangentSemidirectEquiv := CategoryTheory.Lie.semidirectEquiv

/-- II.4.1.A and 4.1.1.1: the adjoint action of `G(T)` on `Lie(G/S, M)(T)`, by linear maps. -/
noncomputable alias adjoint := CategoryTheory.Lie.Ad

/-- II.4.1.1.1: the adjoint representation, as a linear representation of `G` on the `O`-module
`Lie(G/S)`. -/
noncomputable alias adjointRepresentation := CategoryTheory.adjointAction

/-- II.4.1.B: the derived morphism `Lie(G) → Lie(H)` of `G ⟶ H`. -/
alias derivedMorphism := CategoryTheory.Lie.mapHom

/-- II.4.1.C: the derived morphism is linear. -/
alias derivedMorphismLinear := CategoryTheory.Lie.mapHomₗ

/-- II.4.1.1: the inner automorphism of `G` defined by an element over a final object `S`. -/
def innerHom {S : C} (hS : Limits.IsTerminal S) (g : G.obj (op S)) : G ⟶ G where
  app U := GrpCat.ofHom (MulAut.conj ((G.map (hS.from U.unop).op).hom g)).toMonoidHom
  naturality {U V} f := GrpCat.hom_ext <| MonoidHom.ext fun x ↦ by
    have h : (G.map f).hom ((G.map (hS.from U.unop).op).hom g) =
        (G.map (hS.from V.unop).op).hom g := by
      rw [hS.hom_ext (hS.from V.unop) (f.unop ≫ hS.from U.unop), op_comp, G.map_comp]
      rfl
    change (G.map (hS.from V.unop).op).hom g * (G.map f).hom x *
      ((G.map (hS.from V.unop).op).hom g)⁻¹ = (G.map f).hom (_ * x * _⁻¹)
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, h]

/-- II.4.1.1: `Ad(g)` is the derived morphism of the inner automorphism defined by `g`. -/
theorem adjoint_eq_derived_innerHom [ConditionE O (G ⋙ forget GrpCat)] {S : C}
    (hS : Limits.IsTerminal S) (g : G.obj (op S)) (x : Lie O G T (O.obj (op T))) :
    Lie.Ad O G T _ (gres G (hS.from T) g) x = Lie.mapHom (innerHom hS g) x := by
  refine Lie.ext ?_
  have h : gres G (ρ O T (O.obj (op T))) (gres G (hS.from T) g) =
      gres G (hS.from (dual O T)) g := by
    rw [← gres_comp, hS.hom_ext (ρ O T (O.obj (op T)) ≫ hS.from T) (hS.from (dual O T))]
  rw [Lie.val_Ad, h]
  rfl

/-- II.4.1.2: the elements of `Lie(G/S)(S)` are the sections of the tangent bundle that are
invariant under right translations. Here `S` is a final object and `M = O`. -/
def lieEquivRightInvariantSection {S : C} (hS : Limits.IsTerminal S) :
    Lie O G S (O.obj (op S)) ≃ RightInvariantSection O G := RightInvariantSection.equiv hS

/-- II.4.3.2 (7), 4.3.3: the map `z ↦ t z` from an `O`-module `F` to the elements of `F(I(T))`
that vanish on `T` respects the multiplication by functions. The structure on the right comes from
the maps `t ↦ a t` of `I(T)`. The editors' note 65 says the opposite; see the remark at the top of
this file. -/
theorem smul_restrict_scale (F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat))
    (a : O.obj (op T)) (z : F.obj (op T)) :
    mres O F (SquareZero.scale O a) (t O T • mres O F (ρ O T (O.obj (op T))) z) =
      t O T • mres O F (ρ O T (O.obj (op T))) (a • z) :=
  IsDualSplit.mres_scale_smul O a z

/-- II.4.4: a good `O`-module, in the form 4.4.1 (ii): it satisfies (E) and `z ↦ t z` is
bijective. -/
alias IsGoodModule := CategoryTheory.IsGoodModule

/-- II.4.5.1: for a good `O`-module `F`, every element of `F(I(T))` is `a + t b` for unique `a`
and `b` in `F(T)`. -/
alias existsUnique_add_smul := CategoryTheory.IsDualSplit.existsUnique_add

/-- II.4.5, 4.7, 4.8: for a good algebra `𝒜` over `O`, the Lie algebra of the group functor `𝒜ˣ`
is `𝒜`. SGA has `Aut(F)` for a good `O`-module `F`, which is `𝒜ˣ` for `𝒜 = End(F)`; here `𝒜` is
any presheaf of algebras that is good as an `O`-module. -/
noncomputable alias lieUnitsEquiv := CategoryTheory.LieUnits.lieEquiv

/-- II.4.7, 4.10.1: the units of a good algebra form a very good group functor. -/
theorem veryGoodGroup_units (O : Cᵒᵖ ⥤ CommRingCat.{w}) [SquareZero O] (𝒜 : Cᵒᵖ ⥤ RingCat.{s})
    [OAlgebra O 𝒜] [OAlgebra.IsGood O 𝒜] : VeryGoodGroup O (unitsFunctor 𝒜) := inferInstance

/-- II.4.8: `Ad(g) Y = g Y g⁻¹` for the units of a good algebra. -/
alias lieUnits_adjoint := CategoryTheory.LieUnits.equiv_Ad

/-- II.4.8: `[X, Y] = XY - YX` for the units of a good algebra. -/
alias lieUnits_bracket := CategoryTheory.LieUnits.equiv_bracket

/-- II.4.6: a good group functor. -/
alias IsGoodGroup := CategoryTheory.IsGoodGroup

/-- II.4.6.2: if `G` satisfies (E), so does `Lie(G/S)`; so `G` is good if and only if `z ↦ t z` is
bijective for `Lie(G/S)`. -/
alias isGoodGroup_iff := CategoryTheory.isGoodGroup_iff

/-- II.4.7.1: the derivative of a linear representation of `G` on a good `O`-module `F`. SGA's
derivative has values in the endomorphisms of the `O`-module `F`; here it is given on sections
over every `T`, and `derivative_restrict` says that it is compatible with base change. -/
noncomputable alias derivative := CategoryTheory.LinearAction.derive

/-- II.4.7.1: the derivative is compatible with base change. -/
alias derivative_restrict := CategoryTheory.LinearAction.mres_derive

/-- II.4.7.1 (*): `ρ(X) f = f + t ρ'(X) f`. -/
alias act_eq_add_smul_derivative := CategoryTheory.LinearAction.act_val_eq

/-- II.4.7.2: the bracket on `Lie(G/S)(T)` is the derivative of the adjoint representation. -/
theorem bracket_eq_derivative [ConditionE O (G ⋙ forget GrpCat)] [IsDualSplit O (lieModule O G)]
    (x y : Lie O G T (O.obj (op T))) :
    toLieModule O G ⁅x, y⁆ = (adjointAction O G).derive x (toLieModule O G y) := rfl

/-- II.4.7.2: if `G` is commutative, the bracket is zero. -/
alias bracket_eq_zero_of_comm := CategoryTheory.Lie.bracket_eq_zero_of_comm

/-- II.4.7.3: in `G(I × I')`, the commutator of `x` (with coordinate `t`) and `y` (with coordinate
`t'`) is `[x, y]` (with coordinate `t t'`). -/
alias commutator_eq := CategoryTheory.Lie.commutator_eq

/-- II.4.7.3: this commutator does not depend on the lifts of `x` and `y`. -/
alias commutator_eq_of_lift := CategoryTheory.Lie.commutator_eq_of_lift

/-- II.4.7.3 (i): the bracket is functorial in `G`. -/
alias derivedMorphism_bracket := CategoryTheory.Lie.mapHom_bracket

/-- II.4.7.3 (ii), 4.9: `[x, y] + [y, x] = 0`. -/
alias bracket_add_bracket_swap := CategoryTheory.Lie.bracket_add_bracket_swap

/-- II.4.8.1: the Jacobi identity. -/
alias jacobi := CategoryTheory.Lie.jacobi

/-- II.4.8.2: the derivative of a linear representation is a representation of the Lie algebra. -/
alias derivative_bracket := CategoryTheory.LinearAction.derive_bracket

/-- II.4.10: a very good group functor. (Good, and `[x, x] = 0`.) -/
alias VeryGoodGroup := CategoryTheory.VeryGoodGroup

/-- II.4.9, 4.10: for a very good group functor `G`, `Lie(G/S)(T)` is a Lie algebra over `O(T)` in
mathlib's sense. -/
@[instance_reducible]
noncomputable def lieAlgebra [CategoryTheory.VeryGoodGroup O G] :
    LieAlgebra (O.obj (op T)) (Lie O G T (O.obj (op T))) := inferInstance

/-- II.4.9: the derivative of a linear representation of a very good group functor, as a
homomorphism of Lie algebras. -/
noncomputable alias derivativeLieHom := CategoryTheory.VeryGoodGroup.deriveLieHom

/-- II.4.10.1: a good group functor with an injective map to a very good one is very good. -/
alias veryGoodGroup_of_injective := CategoryTheory.VeryGoodGroup.of_injective

/-- II.5.2.1 (part): the Lie module of the kernel of `G ⟶ H` is the kernel of the derived
morphism. -/
noncomputable alias lieKerEquiv := CategoryTheory.LieKer.equiv

end Functors

section Schemes

variable {S : Scheme.{u}}

/-- II.4.6.1: every group functor represented by a scheme is good. -/
theorem isGoodGroup_of_representableBy {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}} {X : Over S}
    (e : (G ⋙ forget GrpCat).RepresentableBy X) : IsGoodGroup (structureRing S) G :=
  have := veryGoodGroup_of_representableBy e
  VeryGoodGroup.isGoodGroup _

/-- II.4.11.2: every group functor represented by a scheme is very good. -/
alias veryGoodGroup_of_representableBy := AlgebraicGeometry.veryGoodGroup_of_representableBy

/-- II.4.11.2: every group scheme is very good. -/
theorem veryGoodGroup_groupScheme (G : Over S) [GrpObj G] :
    CategoryTheory.VeryGoodGroup (structureRing S) (yonedaGrpObj G) := inferInstance

/-- II.4.9, 4.11.2: the Lie algebra of a group scheme `G` over `S`, at a scheme `T` over `S`. -/
@[instance_reducible]
noncomputable def lieAlgebraGroupScheme (G : Over S) [GrpObj G] (T : Over S) :
    LieAlgebra ((structureRing S).obj (op T))
      (Lie (structureRing S) (yonedaGrpObj G) T ((structureRing S).obj (op T))) := inferInstance

end Schemes

section Affine

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- II.4.11, 4.11.1, for the affine group scheme `G = Spec A` over `Spec R`, at `T = Spec R`: the
map `x ↦ -d_x` is a bijection from `Lie(G)` to the right invariant derivations of `A`. SGA has any
group scheme and any `S'`. -/
noncomputable alias lieEquivRightInvariantDerivations :=
  AlgebraicGeometry.LieAffineScheme.lieEquivInvariant

/-- II.4.11.1: `x ↦ -d_x` respects the bracket. -/
alias lieEquivRightInvariantDerivations_bracket :=
  AlgebraicGeometry.LieAffineScheme.lieEquivInvariant_bracket

/-- II.4.11.1: `x ↦ -d_x` is linear. -/
alias lieEquivRightInvariantDerivations_smul :=
  AlgebraicGeometry.LieAffineScheme.lieEquivInvariant_smul

/-- II.4.11, for the affine group scheme `G = Spec A` over `Spec R`: for any scheme `T` over `Spec
R`, `Lie(G)(T)` is the module of derivations at the unit with values in `Γ(T, 𝒪_T)`. -/
noncomputable alias lieEquivPointDerivations := AlgebraicGeometry.LieAffineScheme.lieEquiv

/-- II.4.11: the bracket in terms of derivations at the unit:
`D_{[x, y]} = D_x * D_y - D_y * D_x`, with convolution products. -/
alias lieEquivPointDerivations_bracket := AlgebraicGeometry.LieAffineScheme.lieEquiv_bracket

/-- II.3.3, 4.11.3, 4.11.4 c), for the affine group scheme `G = Spec A` over `Spec R`: `Lie(G)(T)`
is the module of linear maps `I/I² → Γ(T, 𝒪_T)`, where `I` is the augmentation ideal of `A`. SGA
says more: the functor `Lie(G)` is the vector bundle of `ω = I/I²`, for any group scheme. -/
noncomputable def lieEquivCotangent (T : Over (Spec (.of R))) :
    Lie (structureRing (Spec (.of R))) (yonedaGrpObj (LieAffineScheme.group R A)) T
      ((structureRing (Spec (.of R))).obj (op T)) ≃ₗ[(structureRing (Spec (.of R))).obj (op T)]
    ((augmentationIdeal R A).Cotangent →ₗ[R] (structureRing (Spec (.of R))).obj (op T)) :=
  LieAffineScheme.lieEquiv.trans pointDerivationsEquivCotangent

/-- II.3.3.1, for a group scheme over a field `k`: `Lie(G)(k)` is the group of tangent vectors at
the origin of `SGA.Foundations.GroupScheme.MulNCotangent`. -/
noncomputable alias lieMulEquivTangentAt := AlgebraicGeometry.LieField.lieMulEquiv

end Affine

end SGA.SGA3.ExposeII
