/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableHom
import SGA.Foundations.GroupScheme.GroupFunctorHom
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant

/-!
# The scheme of homomorphisms between two diagonalizable groups

Let `M` and `N` be commutative groups, and `S` a scheme.

* `LocallyConstant.homEquivOfFG`: if `M` is finitely generated, a homomorphism from `M` to the group
  of locally constant maps `X → N` is a locally constant map from `X` to `M →* N`.
* `characterFunctorHomSectionsEquiv`: the homomorphisms `D_T(N) ⟶ D_T(M)` over an `S`-scheme `T` are
  the homomorphisms from `M` to the group of locally constant maps `T → N`.
* `representableByHomCharacterFunctor`: if `M` is finitely generated, the functor of homomorphisms
  from `D_S(N)` to `D_S(M)` is represented by the constant scheme defined by `M →* N`.

## References

* SGA 3, Exposé VIII, 1.4 and 1.5 a).
-/

universe u

open CategoryTheory Opposite

namespace LocallyConstant

variable (X : Type*) [TopologicalSpace X] (M N : Type*) [CommGroup M] [CommGroup N]

/-- If `M` is finitely generated, a homomorphism from `M` to the group of locally constant maps
`X → N` is a locally constant map from `X` to `M →* N`. -/
def homEquivOfFG [hM : Group.FG M] : LocallyConstant X (M →* N) ≃ (M →* LocallyConstant X N) where
  toFun f :=
    { toFun m := f.map (MonoidHom.eval m)
      map_one' := LocallyConstant.ext fun x ↦ map_one (f x)
      map_mul' m m' := LocallyConstant.ext fun x ↦ map_mul (f x) m m' }
  invFun φ :=
    { toFun x :=
        { toFun m := φ m x
          map_one' := by rw [map_one]; rfl
          map_mul' m m' := by rw [map_mul]; rfl }
      isLocallyConstant := by
        rw [IsLocallyConstant.iff_exists_open]
        intro x
        obtain ⟨s, hs⟩ := Group.fg_def.mp hM
        refine ⟨⋂ m ∈ s, {y | φ m y = φ m x}, isOpen_biInter_finset fun m _ ↦
          (φ m).isLocallyConstant.isOpen_fiber _, Set.mem_iInter₂.mpr fun _ _ ↦ rfl, ?_⟩
        intro y hy
        refine MonoidHom.eq_of_eqOn_dense hs fun m hm ↦ ?_
        exact Set.mem_iInter₂.mp hy m hm }
  left_inv _ := rfl
  right_inv _ := rfl

end LocallyConstant

namespace AlgebraicGeometry

variable (S : Scheme.{u}) (M N : Type u) [CommGroup M] [CommGroup N]

/-- A homomorphism `D_T(N) ⟶ D_T(M)` over `T` defines, for every `m ∈ M`, a character of `D_T(N)`,
and conversely. -/
noncomputable def characterFunctorHomSectionsEquivDual (T : (Over S)ᵒᵖ) :
    GroupHomSections (characterFunctor S N) (characterFunctor S M) T ≃
      (M →* dualSubgroup (characterFunctor S N) (unitsFunctor S) T) where
  toFun φ :=
    { toFun m := ⟨fun T' f ↦ (MonoidHom.eval m).comp (φ.1 T' f), fun T' T'' f h χ ↦
        DFunLike.congr_fun (F := M →* Γ(T''.unop.left, ⊤)ˣ) (φ.2 f h χ) m⟩
      map_one' := dualSubgroup.ext fun T' f χ ↦
        map_one (show M →* Γ(T'.unop.left, ⊤)ˣ from φ.1 T' f χ)
      map_mul' m m' := dualSubgroup.ext fun T' f χ ↦
        map_mul (show M →* Γ(T'.unop.left, ⊤)ˣ from φ.1 T' f χ) m m' }
  invFun ψ :=
    ⟨fun T' f ↦
      { toFun χ :=
          { toFun m := (ψ m).1 T' f χ
            map_one' := by rw [map_one]; rfl
            map_mul' m m' := by rw [map_mul]; rfl }
        map_one' := MonoidHom.ext fun m ↦ map_one ((ψ m).1 T' f)
        map_mul' χ χ' := MonoidHom.ext fun m ↦ map_mul ((ψ m).1 T' f) χ χ' },
      fun T' T'' f h χ ↦ MonoidHom.ext fun m ↦ dualSubgroup.map_apply (ψ m) f h χ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homomorphisms `D_T(N) ⟶ D_T(M)` over an `S`-scheme `T` are the homomorphisms from `M` to the
group of locally constant maps `T → N` (SGA 3 VIII 1.4). -/
noncomputable def characterFunctorHomSectionsEquiv (T : (Over S)ᵒᵖ) :
    (M →* LocallyConstant T.unop.left N) ≃
      GroupHomSections (characterFunctor S N) (characterFunctor S M) T :=
  (MulEquiv.ofBijective ((constantPairing S N).left T)
    (constantPairing_left_bijective S N T)).monoidHomCongrRight.toEquiv.trans
    (characterFunctorHomSectionsEquivDual S M N T).symm

lemma characterFunctorHomSectionsEquiv_apply {T T' : (Over S)ᵒᵖ}
    (ψ : M →* LocallyConstant T.unop.left N) (f : T ⟶ T') (χ : N →* Γ(T'.unop.left, ⊤)ˣ) (m : M) :
    (show M →* Γ(T'.unop.left, ⊤)ˣ from
      (characterFunctorHomSectionsEquiv S M N T ψ).1 T' f χ) m =
        Scheme.evalUnit (Scheme.pullbackLocallyConstant f.unop.left (ψ m)) χ := rfl

/-- If `M` is finitely generated, the functor of homomorphisms from `D_S(N)` to `D_S(M)` is
represented by the constant scheme defined by `M →* N` (SGA 3 VIII 1.5 a)). -/
noncomputable def representableByHomCharacterFunctor [Group.FG M] :
    (groupHomFunctor (characterFunctor S N) (characterFunctor S M)).RepresentableBy
      (constantGroupScheme (M →* N) S).X where
  homEquiv {T} :=
    (Equiv.ulift.symm.trans (((constantGroupSchemePointsIsoLocallyConstantMaps (M →* N) S).app
      (op T)).groupIsoToMulEquiv.toEquiv)).trans
      ((LocallyConstant.homEquivOfFG T.left M N).trans
        (characterFunctorHomSectionsEquiv S M N (op T)))
  homEquiv_comp {T T'} f g := by
    have e := congr(($((constantGroupSchemePointsIsoLocallyConstantMaps (M →* N) S).hom.naturality
      f.op)).hom ⟨g⟩)
    refine (congrArg (fun a ↦ characterFunctorHomSectionsEquiv S M N (op T)
      (LocallyConstant.homEquivOfFG T.left M N a)) e).trans ?_
    rfl

end AlgebraicGeometry
