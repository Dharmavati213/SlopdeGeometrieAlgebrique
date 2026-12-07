/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieAdjointComodule
import SGA.Foundations.GroupScheme.LieCentralizer

/-!
# SGA 3, Exposé XIX, 1.10.1 and 1.10.2: roots and root spaces

Let `G = Spec A` be an affine group over a ring `R` (`A` a commutative Hopf algebra of finite type), `Γ` a commutative group, and
`φ : A → R[Γ]` a map of bialgebras: a homomorphism from the diagonalizable group `T = D(Γ)` to `G`. The Lie algebra `𝔤` of `G` is the
module of derivations at the unit `A → R` (`LieAffineScheme.lieEquiv`). An element `α ∈ Γ` is a character of `T`.

* `roots φ`: the roots of `G` with respect to `T`, the nontrivial characters `α` with `𝔤^α ≠ 0`.
* `isInternal_weightSpace_and_finite_roots`: XIX 1.10.1. `𝔤` is the direct sum of the `𝔤^α`, and there are finitely many roots.
* `torusImage φ`: the image of `T` in `G`, as a subgroup functor of the points of `G`.
* `mem_lie_centralizer_iff`: XIX 1.10.2 through II 5.2.3 (ii). An element `X ∈ Lie(G)(S)` is in the Lie algebra of the centralizer of `T` iff
  `Ad(t) X = X` for every point `t` of `T`, after every base change.
* `mem_lie_centralizer_iff_mem_weightSpace_one`: XIX 1.10.2. For `X ∈ Lie(G)(Spec R)`: `X ∈ Lie(Centr_G(T))` iff `X ∈ 𝔤^0`.

## Comparison with SGA

SGA 1.10 works over an algebraically closed field `k`, with `G` smooth and connected (not necessarily affine) and `T` a torus. Here:
* `G` must be affine of finite type, but the base is any ring `R` (noetherian for the finiteness of the roots), `G` need not be smooth
  or connected, and `T = D(Γ)` is any diagonalizable group. A torus over an algebraically closed field is `D(ℤ ^ r)`.
* SGA's `𝔤^α` is `{X | Ad(t) X = α(t) X}`. Here `weightSpace φ α` is defined with the universal point of `T`;
  `HopfAdjoint.mem_weightSpace_iff` shows that it is SGA's condition for the points of `T` with values in every `R`-algebra.
* The adjoint action is the one of II 4.1 (`Lie.Ad`): `LieAffineScheme.lieEquiv_Ad`.
* In 1.10.2, the centralizer is the subgroup functor `Centr_G(T)` of I 2.3.3 (`SubgroupFunctor.centralizer`), and its Lie algebra is
  the set of `X` whose point `X ∈ G(I(S))` lies in it (II 3.9.0). SGA uses that the centralizer is a smooth closed subgroup (XI 5.3);
  this is not needed for the equality of Lie algebras.
* SGA cites II 5.2.3 (i) for 1.10.2. The statement used is II 5.2.3 (ii), on centralizers; (i) is about normalizers.
-/

universe w v u

open CategoryTheory Opposite SquareZero AlgebraicGeometry WithConv HopfAdjoint

namespace SGA.SGA3.ExposeXIX

section Roots

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]
  (φ : A →ₐc[R] MonoidAlgebra R Γ)

/-- XIX 1.10: the roots of `G` with respect to `T = D(Γ)`: the nontrivial characters `α ∈ Γ` with `𝔤^α ≠ 0`. -/
def roots : Set Γ := {α | α ≠ 1 ∧ weightSpace φ α ≠ ⊥}

/-- XIX 1.10.1: the Lie algebra `𝔤` of `G = Spec A` is the direct sum of the spaces `𝔤^α` (`𝔤 = 𝔤^0 ⊕ ⨁_{α ∈ R} 𝔤^α`, since
`𝔤^α = 0` for the other `α`), and there are finitely many roots. Here `A` is of finite type over a noetherian ring `R`; SGA takes an
algebraically closed field and a smooth connected group, not necessarily affine. -/
theorem isInternal_weightSpace_and_finite_roots [IsNoetherianRing R] [Algebra.FiniteType R A] [DecidableEq Γ] :
    DirectSum.IsInternal (weightSpace φ) ∧ (roots φ).Finite :=
  ⟨isInternal_weightSpace φ, (finite_weights_weightSpace φ).subset fun _ h ↦ h.2⟩

end Roots

section Centralizer

attribute [local instance] AffOver.pointsGroup

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]
  (φ : A →ₐc[R] MonoidAlgebra R Γ)

/-- The map `T(B) → G(B)`, `t ↦ t ∘ φ`, on the points with values in a commutative algebra `B`. -/
noncomputable def torusPoints (B : Type u) [CommRing B] [Algebra R B] :
    WithConv (MonoidAlgebra R Γ →ₐ[R] B) →* WithConv (A →ₐ[R] B) where
  toFun t := toConv (t.ofConv.comp (φ : A →ₐ[R] MonoidAlgebra R Γ))
  map_one' := by
    have hc : (Bialgebra.counitAlgHom R (MonoidAlgebra R Γ)).comp (φ : A →ₐ[R] MonoidAlgebra R Γ) =
        Bialgebra.counitAlgHom R A :=
      AlgHom.toLinearMap_injective (CoalgHomClass.counit_comp φ)
    change toConv (((Algebra.ofId R B).comp (Bialgebra.counitAlgHom R (MonoidAlgebra R Γ))).comp
      (φ : A →ₐ[R] MonoidAlgebra R Γ)) = toConv ((Algebra.ofId R B).comp (Bialgebra.counitAlgHom R A))
    rw [AlgHom.comp_assoc, hc]
  map_mul' t s := congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib t s φ)

variable {C : Type w} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{u}} [OverRing R O] [SquareZero O] [IsSplit O]

variable (O) in
/-- The image of `T = D(Γ)` in `G = Spec A`: the subgroup functor of the points `t ∘ φ` of `G`, for the points `t` of `T`. -/
noncomputable def torusImage : SubgroupFunctor (affinePoints R A O) where
  obj U := (torusPoints φ (O.obj U)).range
  map_mem {U V} f x hx := by
    obtain ⟨t, rfl⟩ := hx
    exact ⟨toConv ((OverRing.map R O f).comp t.ofConv), rfl⟩

/-- The derivation of the restriction of `x ∈ Lie(G)(S)` along `f : S' ⟶ S` is the restriction of the derivation of `x`. -/
lemma pointDerivation_dualRestrict {S S' : C} (f : S' ⟶ S) (x : Lie O (affinePoints R A O) S (O.obj (op S))) :
    (AffineLie.pointDerivation (Lie.dualRestrict f x)).1 =
      (AffineLie.resAlgHom f).toLinearMap ∘ₗ (AffineLie.pointDerivation x).1 := by
  refine LinearMap.ext fun a ↦ AffineLie.pointDerivationFun_eq ?_
  rw [Lie.val_dualRestrict, AffineLie.ringMap_gres, AffineLie.ringMap_val_eq, map_add, map_mul,
    AffineLie.res_algebraMap, ← res_comp, dualMap_ρ, res_comp, res_dualMap_t, coord_eq]
  rfl

/-- XIX 1.10.2, the first step, through II 5.2.3 (ii): an element `X ∈ Lie(G)(S)` with derivation `D` is in the Lie algebra of the centralizer
of `T` iff `Ad(t) D = D` for every point `t` of `T` with values in every `S' ⟶ S` (here `Ad(t) D = (t ∘ φ) * D * (t ∘ φ)⁻¹`, see
`LieAffineScheme.lieEquiv_Ad`). -/
theorem mem_lie_centralizer_iff {S : C} (x : Lie O (affinePoints R A O) S (O.obj (op S))) :
    x.val ∈ (torusImage φ O).centralizer.obj (op (dual O S)) ↔
      ∀ (S' : C) (f : S' ⟶ S) (t : MonoidAlgebra R Γ →ₐ[R] O.obj (op S')),
        conj (t.comp (φ : A →ₐ[R] MonoidAlgebra R Γ))
            ((AffineLie.resAlgHom f).toLinearMap ∘ₗ (AffineLie.pointDerivation x).1) =
          (AffineLie.resAlgHom f).toLinearMap ∘ₗ (AffineLie.pointDerivation x).1 := by
  rw [LieCentralizer.mem_centralizer_iff]
  refine forall_congr' fun S' ↦ forall_congr' fun f ↦ ⟨fun h t ↦ ?_, fun h k hk ↦ ?_⟩
  · let k : (affinePoints R A O).obj (op S') := torusPoints φ _ (toConv t)
    have hk := h k ⟨toConv t, rfl⟩
    have e : (AffineLie.pointDerivation (Lie.conj k (Lie.dualRestrict f x))).1 =
        (AffineLie.pointDerivation (Lie.dualRestrict f x)).1 := by rw [hk]
    rwa [AffineLie.pointDerivation_conj, pointDerivation_dualRestrict] at e
  · obtain ⟨t, ht⟩ := hk
    have hk' : AffineLie.ringMap k = t.ofConv.comp (φ : A →ₐ[R] MonoidAlgebra R Γ) := by
      rw [← ht]
      rfl
    refine AffineLie.pointDerivation_injective (Subtype.ext ?_)
    rw [AffineLie.pointDerivation_conj, pointDerivation_dualRestrict, hk']
    exact h t.ofConv

end Centralizer

section Base

attribute [local instance] AffOver.pointsGroup

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]
  (φ : A →ₐc[R] MonoidAlgebra R Γ)

open LieAffineScheme in
/-- The functions on `T = Spec R[Γ]`: the map `R[Γ] → Γ(T, 𝒪_T)` is injective. -/
lemma toAlgHom_id_injective :
    Function.Injective (toAlgHom (𝟙 (group R (MonoidAlgebra R Γ)))) := by
  intro a b h
  have e (c : MonoidAlgebra R Γ) : toAlgHom (𝟙 (group R (MonoidAlgebra R Γ))) c =
      (Scheme.ΓSpecIso (.of (MonoidAlgebra R Γ))).inv c := by
    rw [toAlgHom_apply]
    change ((Scheme.ΓSpecIso (.of (MonoidAlgebra R Γ))).inv ≫ Scheme.Hom.appTop (𝟙 _)).hom c = _
    rw [Scheme.Hom.id_appTop, Category.comp_id]
  rw [e, e] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (MonoidAlgebra R Γ))).inv).1 h

open LieAffineScheme in
/-- For `X ∈ Lie(G)(Spec R)`, the restriction of its derivation to any `S'` is the derivation with values in `R`, seen in `Γ(S', 𝒪)`. -/
lemma resAlgHom_comp_pointDerivation {S' : Over (Spec (.of R))} (f : S' ⟶ base R)
    (D : pointDerivations R A ((structureRing (Spec (.of R))).obj (op (base R)))) :
    (AffineLie.resAlgHom f).toLinearMap ∘ₗ D.1 =
      Algebra.linearMap R _ ∘ₗ (AffineLie.pointDerivationsBase _ (baseRingEquiv R) D).1 := by
  refine LinearMap.ext fun a ↦ ?_
  change AffineLie.resAlgHom f (D.1 a) = algebraMap R _ ((baseRingEquiv R).symm (D.1 a))
  conv_lhs => rw [← (baseRingEquiv R).apply_symm_apply (D.1 a)]
  have h := (baseRingEquiv R).commutes ((baseRingEquiv R).symm (D.1 a))
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, AlgHom.commutes]

open LieAffineScheme in
/-- XIX 1.10.2: `𝔤^0 = Lie(Centr_G(T))`. An element `X ∈ Lie(G)(Spec R)` is in the Lie algebra of the centralizer of `T` iff its
derivation at the unit, with values in `R`, has weight `0` (the trivial character `1`). Here `G` is `Spec A` over `Spec R`, given by its
points `affinePoints` (isomorphic to the points of the scheme `Spec A`, `LieAffineScheme.pointsIso`). -/
theorem mem_lie_centralizer_iff_mem_weightSpace_one
    (x : Lie (structureRing (Spec (.of R))) (affinePoints R A (structureRing (Spec (.of R)))) (base R)
      ((structureRing (Spec (.of R))).obj (op (base R)))) :
    x.val ∈ (torusImage φ (structureRing (Spec (.of R)))).centralizer.obj
        (op (dual (structureRing (Spec (.of R))) (base R))) ↔
      AffineLie.pointDerivationsBase _ (baseRingEquiv R) (AffineLie.pointDerivation x) ∈ weightSpace φ 1 := by
  rw [mem_lie_centralizer_iff]
  simp only [resAlgHom_comp_pointDerivation]
  set D₀ := AffineLie.pointDerivationsBase _ (baseRingEquiv R) (AffineLie.pointDerivation x)
  refine ⟨fun h ↦ ?_, fun h S' f t ↦ ?_⟩
  · -- test on the universal point of `T`, with values in `Γ(Spec R[Γ])`
    have e := h (group R (MonoidAlgebra R Γ)) (Over.homMk (group R (MonoidAlgebra R Γ)).hom (Category.comp_id _))
      (toAlgHom (𝟙 _))
    rw [← comp_linearMap_comp (toAlgHom (𝟙 (group R (MonoidAlgebra R Γ)))) D₀.1, ← comp_conj] at e
    have e' : adjoint φ D₀.1 = Algebra.linearMap R (MonoidAlgebra R Γ) ∘ₗ D₀.1 :=
      LinearMap.ext fun a ↦ toAlgHom_id_injective congr($e a)
    rw [mem_weightSpace, e', ← MonoidAlgebra.one_def, one_smul]
  · have e := (mem_weightSpace_iff φ 1 D₀).1 h _ t
    rwa [← MonoidAlgebra.one_def, map_one, one_smul] at e

end Base

end SGA.SGA3.ExposeXIX
