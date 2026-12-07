/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Connected.Basic
import SGA.Foundations.GroupScheme.DiagonalizableCharacters

/-!
# Homomorphisms of diagonalizable groups

Let `S` be a scheme, and `M` and `N` commutative groups.

* `characterFunctorHomEquiv`: the homomorphisms `D_S(N) ⟶ D_S(M)` are the homomorphisms from `M` to
  the group of locally constant maps `S → N`.
* `diagonalizableGroupHomEquiv`: the same for homomorphisms of group schemes.
* `bijective_diagonalizableGroupFunctor_map`: if `S` is connected, they are the homomorphisms
  `M → N`.

## References

* SGA 3, Exposé VIII, 1.4–1.6.
-/

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable (S : Scheme.{u}) (M N : Type u) [CommGroup M] [CommGroup N]

/-- The scheme `S` over itself. -/
abbrev overSelf : Over S := Over.mk (𝟙 S)

variable {S M N}

/-- The structure morphism, as a map in the category of schemes over `S`. -/
abbrev toOverSelf (T : Over S) : T ⟶ overSelf S := Over.homMk T.hom (Category.comp_id _)

lemma toOverSelf_unique {T : Over S} (f : T ⟶ overSelf S) : f = toOverSelf T := by
  ext1
  exact (Category.comp_id f.left).symm.trans (Over.w f)

/-- A homomorphism from `D_S(N)` to `D_S(M)` defines, for every `m ∈ M`, a character of `D_S(N)`. -/
noncomputable def characterOfHom (φ : characterFunctor S N ⟶ characterFunctor S M) :
    M →* dualSubgroup (characterFunctor S N) (unitsFunctor S) (op (overSelf S)) where
  toFun m := ⟨fun T _ ↦ (MonoidHom.eval m).comp (φ.app T).hom, fun T T' f h χ ↦ by
    have e := congr(($(φ.naturality h)).hom χ)
    exact (DFunLike.congr_fun (F := M →* Γ(T'.unop.left, ⊤)ˣ) e m).symm⟩
  map_one' := dualSubgroup.ext fun T f χ ↦
    map_one (show M →* Γ(T.unop.left, ⊤)ˣ from (φ.app T).hom χ)
  map_mul' m m' := dualSubgroup.ext fun T f χ ↦
    map_mul (show M →* Γ(T.unop.left, ⊤)ˣ from (φ.app T).hom χ) m m'

/-- The homomorphisms from `D_S(N)` to `D_S(M)` are the homomorphisms from `M` to the group of
characters of `D_S(N)`. -/
noncomputable def characterFunctorHomEquivDual :
    (characterFunctor S N ⟶ characterFunctor S M) ≃
      (M →* dualSubgroup (characterFunctor S N) (unitsFunctor S) (op (overSelf S))) where
  toFun := characterOfHom
  invFun ψ :=
    { app T := GrpCat.ofHom
        { toFun χ :=
            { toFun m := (ψ m).1 T (toOverSelf T.unop).op χ
              map_one' := by rw [map_one]; rfl
              map_mul' m m' := by rw [map_mul]; rfl }
          map_one' := MonoidHom.ext fun m ↦ map_one ((ψ m).1 T (toOverSelf T.unop).op)
          map_mul' χ χ' := MonoidHom.ext fun m ↦
            map_mul ((ψ m).1 T (toOverSelf T.unop).op) χ χ' }
      naturality T T' g := by
        ext χ
        refine MonoidHom.ext fun m ↦ ?_
        have e := dualSubgroup.map_apply (ψ m) (toOverSelf T.unop).op g χ
        have h : (toOverSelf T.unop).op ≫ g = (toOverSelf T'.unop).op :=
          Quiver.Hom.unop_inj (toOverSelf_unique _)
        rw [h] at e
        exact e.symm }
  left_inv _ := rfl
  right_inv ψ := MonoidHom.ext fun m ↦ dualSubgroup.ext fun T f χ ↦ by
    have h : f = (toOverSelf T.unop).op := Quiver.Hom.unop_inj (toOverSelf_unique f.unop)
    rw [h]
    rfl

/-- The characters of `D_S(N)` are the locally constant maps from `S` to `N`
(SGA 3 VIII 1.3). -/
noncomputable def locallyConstantEquivDual (S : Scheme.{u}) (N : Type u) [CommGroup N] :
    LocallyConstant S N ≃*
      dualSubgroup (characterFunctor S N) (unitsFunctor S) (op (overSelf S)) :=
  MulEquiv.ofBijective ((constantPairing S N).left (op (overSelf S)))
    (constantPairing_left_bijective S N (op (overSelf S)))

/-- The homomorphisms of group functors from `D_S(N)` to `D_S(M)` are the homomorphisms from `M` to
the group of locally constant maps from `S` to `N` (SGA 3 VIII 1.4). -/
noncomputable def characterFunctorHomEquiv :
    (characterFunctor S N ⟶ characterFunctor S M) ≃ (M →* LocallyConstant S N) :=
  characterFunctorHomEquivDual.trans (locallyConstantEquivDual S N).symm.monoidHomCongrRight.toEquiv

/-- The homomorphisms of group schemes from `D_S(N)` to `D_S(M)` are the homomorphisms from `M` to
the group of locally constant maps from `S` to `N` (SGA 3 VIII 1.4). -/
noncomputable def diagonalizableGroupHomEquiv :
    (Grp.mk (diagonalizableGroup S N) ⟶ Grp.mk (diagonalizableGroup S M)) ≃
      (M →* LocallyConstant S N) :=
  (yonedaGrpFullyFaithful.homEquiv.trans ((yonedaGrpDiagonalizableGroupIso S N).homCongr
    (yonedaGrpDiagonalizableGroupIso S M))).trans characterFunctorHomEquiv

/-- The homomorphism `D_S(f)` corresponds to the constant maps `f(m)`. -/
lemma characterFunctorHomEquiv_map (f : M →* N) (m : M) :
    characterFunctorHomEquiv (S := S) (characterFunctorMap f) m =
      LocallyConstant.const S (f m) := by
  refine (locallyConstantEquivDual S N).injective ?_
  refine ((locallyConstantEquivDual S N).apply_symm_apply _).trans ?_
  refine dualSubgroup.ext fun T i χ ↦ ?_
  exact (Scheme.evalUnit_const (T := T.unop.left) (f m) χ).symm

lemma diagonalizableGroupHomEquiv_map (f : M →* N) (m : M) :
    diagonalizableGroupHomEquiv (S := S)
      ((diagonalizableGroupFunctor S).map (CommGrpCat.ofHom f).op) m =
        LocallyConstant.const S (f m) := by
  rw [← characterFunctorHomEquiv_map]
  refine congrArg (fun φ ↦ characterFunctorHomEquiv (S := S) φ m) ?_
  change (yonedaGrpDiagonalizableGroupIso S N).inv ≫
    yonedaGrp.map (yonedaGrpFullyFaithful.preimage _) ≫
      (yonedaGrpDiagonalizableGroupIso S M).hom = _
  rw [yonedaGrpFullyFaithful.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Iso.inv_hom_id_assoc _ _

/-- If `S` is connected, the homomorphisms of group schemes from `D_S(N)` to `D_S(M)` are the
homomorphisms from `M` to `N` (SGA 3 VIII 1.6). -/
theorem bijective_diagonalizableGroupFunctor_map [ConnectedSpace S] :
    Function.Bijective fun f : M →* N ↦
      (diagonalizableGroupFunctor S).map (CommGrpCat.ofHom f).op := by
  let x₀ : S := (inferInstance : Nonempty S).some
  constructor
  · intro f f' h
    refine MonoidHom.ext fun m ↦ ?_
    have e := congrArg (fun φ ↦ diagonalizableGroupHomEquiv (S := S) φ m x₀) h
    dsimp only at e
    rw [diagonalizableGroupHomEquiv_map, diagonalizableGroupHomEquiv_map] at e
    exact e
  · intro φ
    let ev : LocallyConstant S N →* N :=
      { toFun g := g x₀
        map_one' := rfl
        map_mul' _ _ := rfl }
    refine ⟨ev.comp (diagonalizableGroupHomEquiv φ), diagonalizableGroupHomEquiv.injective ?_⟩
    refine MonoidHom.ext fun m ↦ LocallyConstant.ext fun x ↦ ?_
    rw [diagonalizableGroupHomEquiv_map]
    exact (diagonalizableGroupHomEquiv φ m).apply_eq_of_preconnectedSpace x₀ x

end AlgebraicGeometry
