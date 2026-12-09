/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableHom
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant

/-!
# SGA 3, Exposé VIII, §1: biduality

The dual of a group functor is `dualGroup`, and reflexive group functors are `IsReflexive`
(`SGA.Foundations.GroupScheme.GroupFunctorDual`). Over a scheme `S`, the group `I` is the
multiplicative group, `unitsFunctor S`. The constant group `M_S` is `constantGroupFunctor S M`, and
`D_S(M)` is `characterFunctor S M`, or `diagonalizableGroup S M` as a group scheme.

1.0.1 on morphisms and 1.4 (second sentence) are in `BidualityMaps`. Missing: 1.0.1 as an
equivalence of categories (essential surjectivity); 1.5 (the functor of homomorphisms as a constant
scheme, and its representability for locally diagonalizable groups).
-/

universe w₁ w₂ v u

open CategoryTheory Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

/-- VIII.1.0: the dual `D(G) = Hom_gr(G, I)` of a group functor. -/
alias dual := CategoryTheory.dualGroup

/-- VIII.1.0: the canonical homomorphism from `G` to `D(D(G))`, on sections. -/
alias bidual := CategoryTheory.bidualHom

/-- VIII.1.0: reflexive group functors. -/
alias IsReflexive := CategoryTheory.IsReflexive

/-- VIII.1.0: a reflexive group functor is commutative. -/
alias isReflexive_mul_comm := CategoryTheory.IsReflexive.mul_comm

/-- VIII.1.0, formula (xx): a homomorphism `G ⟶ D(G')` is the same thing as a pairing of `G` and
`G'`. Formula (xxx) follows, by exchanging the two factors of the pairing. -/
alias pairingEquiv := CategoryTheory.GroupPairing.equiv

/-- VIII.1.0.3: the formation of `D(G)` commutes with extension of the base. -/
alias dualOverEquiv := CategoryTheory.dualSubgroupOverEquiv

section

variable (S : Scheme.{u}) (M N : Type u) [CommGroup M] [CommGroup N]

/-- VIII.1.0: the constant group functor `M_S` is the functor of points of the constant group
scheme of the Stacks Project. -/
noncomputable def constantGroupPointsIso :
    yonedaGrp.obj (constantGroupScheme M S) ⋙ GrpCat.uliftFunctor.{u} ≅
      locallyConstantMapsOver M S :=
  constantGroupSchemePointsIsoLocallyConstantMaps M S

/-- VIII.1.0.4: a homomorphism `M_T ⟶ 𝔾_{m,T}` is the same thing as a homomorphism
`M → Γ(T, 𝒪_T)ˣ`. -/
theorem bijective_character_dual (T : (Over S)ᵒᵖ) :
    Function.Bijective ((constantPairing S M).symm.left T) :=
  constantPairing_symm_left_bijective S M T

/-- VIII.1.2: the constant group `M_S` is reflexive. -/
theorem isReflexive_constant :
    CategoryTheory.IsReflexive (constantGroupFunctor S M) (unitsFunctor S) :=
  isReflexive_constantGroupFunctor S M

/-- VIII.1.2 and VIII.1.4: the diagonalizable group `D_S(M)` is reflexive. (For locally
diagonalizable groups: `isReflexive_of_isLocallyDiagonalizable`.) -/
theorem isReflexive_diagonalizable :
    CategoryTheory.IsReflexive (characterFunctor S M) (unitsFunctor S) :=
  isReflexive_characterFunctor S M

/-- VIII.1.3: every homomorphism `D_T(M) ⟶ 𝔾_{m,T}` is defined by a unique locally constant map from
`T` to `M`. -/
theorem bijective_locallyConstant_dual (T : (Over S)ᵒᵖ) :
    Function.Bijective ((constantPairing S M).left T) :=
  constantPairing_left_bijective S M T

/-- VIII.1.3 for the base `S` itself, as an isomorphism of groups. -/
noncomputable def locallyConstantEquivCharacters : LocallyConstant S M ≃*
    dualSubgroup (characterFunctor S M) (unitsFunctor S) (op (overSelf S)) :=
  locallyConstantEquivDual S M

variable {S M N}

/-- VIII.1.4: the homomorphisms `D_S(N) ⟶ D_S(M)` are the homomorphisms from `M` to the group of
locally constant maps `S → N`. (These are the homomorphisms `M_S ⟶ N_S`, since a homomorphism from a
constant group is defined by the images of the elements of `M`.) -/
noncomputable def diagonalizableHomEquiv :
    (Grp.mk (diagonalizableGroup S N) ⟶ Grp.mk (diagonalizableGroup S M)) ≃
      (M →* LocallyConstant S N) :=
  diagonalizableGroupHomEquiv

/-- VIII.1.6: if `S` is connected, the homomorphisms `D_S(N) ⟶ D_S(M)` are the homomorphisms
`M → N`. SGA supposes `M` of finite type; this is not needed. -/
theorem bijective_hom [ConnectedSpace S] : Function.Bijective fun f : M →* N ↦
    (diagonalizableGroupFunctor S).map (CommGrpCat.ofHom f).op :=
  bijective_diagonalizableGroupFunctor_map

end

end SGA.SGA3.ExposeVIII
