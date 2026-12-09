/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.AffineTangentVectors
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic


/-!
# SGA 3, Exposé II, 3.3 for affine schemes: the tangent bundle is `V(Ω)`

In the setting of `AffineTangentVectors` (a category with split square-zero thickenings, for
example schemes over `Spec R`), `X = Spec A` is the functor `T ↦ Hom_R(A, O(T))`.

* `symAlgHomEquiv`: an `R`-algebra map `Sym_A(N) → Γ` is an `R`-algebra map `x : A → Γ` with an
  `x`-semilinear map `N → Γ` (EGA II 1.7.4, for algebras).
* `tangentBundleEquiv`: **II 3.3**. `T_{X/S}(T) = X(I(T, O(T)))` is
  `Hom_R(Sym_A(Ω_{A/R}), O(T))`, the points of `V(Ω_{X/S}) = Spec Sym_A(Ω_{A/R})`. A point `y` goes
  to the algebra map with `a ↦ x(a)` (`x` the restriction of `y` to `T`) and `da ↦ D(a)` (`y` is
  `x + D t`), `tangentBundleEquiv_algebraMap`, `tangentBundleEquiv_ι_D`.

* `tangentBundleEquiv_comp_algebraMap`: **II 2.2.2**, the bijection is compatible with the
  projections to `X`.
* `tangentBundleEquiv_naturality`: the bijection is natural in `T`, for the maps
  `I(T', O(T')) ⟶ I(T, O(T))` over `T' ⟶ T` (`SquareZero.dualMap`).

Missing: a base that is not affine, and `X` not affine.
-/

universe w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

section Sym

variable {R A : Type w} [CommRing R] [CommRing A] [Algebra R A] {N : Type w} [AddCommGroup N]
  [Module A N] [Module R N] [IsScalarTower R A N] {Γ : Type w} [CommRing Γ] [Algebra R Γ]

/-- An `x`-semilinear additive map `N → Γ`, for `x : A → Γ`. -/
abbrev SemilinearOver (x : A →ₐ[R] Γ) (N : Type w) [AddCommGroup N] [Module A N] : Type w :=
  {l : N →+ Γ // ∀ (a : A) (w : N), l (a • w) = x a * l w}

/-- The algebra map `Sym_A(N) → Γ` of a pair `(x, l)`. -/
noncomputable def symLift (x : A →ₐ[R] Γ) (l : SemilinearOver x N) :
    SymmetricAlgebra A N →ₐ[R] Γ :=
  letI : Algebra A Γ := x.toRingHom.toAlgebra
  haveI : IsScalarTower R A Γ := IsScalarTower.of_algebraMap_eq fun r ↦ (x.commutes r).symm
  (SymmetricAlgebra.lift
    { toFun := l.1, map_add' := l.1.map_add, map_smul' := fun a w ↦ l.2 a w }).restrictScalars R

lemma symLift_ι (x : A →ₐ[R] Γ) (l : SemilinearOver x N) (w : N) :
    symLift x l (SymmetricAlgebra.ι A N w) = l.1 w := by
  let _ : Algebra A Γ := x.toRingHom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply _ w

lemma symLift_algebraMap (x : A →ₐ[R] Γ) (l : SemilinearOver x N) (a : A) :
    symLift x l (algebraMap A (SymmetricAlgebra A N) a) = x a := by
  let _ : Algebra A Γ := x.toRingHom.toAlgebra
  exact AlgHom.commutes _ a

/-- **EGA II 1.7.4**, for algebras: an `R`-algebra map `Sym_A(N) → Γ` is a pair of an `R`-algebra
map `x : A → Γ` and an `x`-semilinear map `N → Γ`. -/
noncomputable def symAlgHomEquiv :
    (SymmetricAlgebra A N →ₐ[R] Γ) ≃ Σ x : A →ₐ[R] Γ, SemilinearOver x N where
  toFun φ := ⟨φ.comp (IsScalarTower.toAlgHom R A (SymmetricAlgebra A N)),
    ⟨{ toFun := fun w ↦ φ (SymmetricAlgebra.ι A N w)
       map_zero' := by rw [map_zero, map_zero]
       map_add' := fun v w ↦ by rw [map_add, map_add] }, fun a w ↦ by
      change φ (SymmetricAlgebra.ι A N (a • w)) =
        φ (algebraMap A _ a) * φ (SymmetricAlgebra.ι A N w)
      rw [map_smul, Algebra.smul_def, map_mul]⟩⟩
  invFun p := symLift p.1 p.2
  left_inv φ := by
    refine AlgHom.ext fun s ↦ ?_
    induction s using SymmetricAlgebra.induction with
    | algebraMap a => exact symLift_algebraMap _ _ a
    | ι w => exact symLift_ι _ _ w
    | mul s t hs ht => rw [map_mul, map_mul, hs, ht]
    | add s t hs ht => rw [map_add, map_add, hs, ht]
  right_inv p := by
    obtain ⟨x, l⟩ := p
    have hx : (symLift x l).comp (IsScalarTower.toAlgHom R A (SymmetricAlgebra A N)) = x :=
      AlgHom.ext fun a ↦ symLift_algebraMap x l a
    refine Sigma.ext hx ((Subtype.heq_iff_coe_eq fun l' ↦ by dsimp only; rw [hx]).2 ?_)
    ext w
    exact symLift_ι x l w


end Sym

variable {C : Type u} [Category.{v} C] {R A : Type w} [CommRing R] [CommRing A] [Algebra R A]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} [OverRing R O] [SquareZero O] [IsSplit O] (T : C)

/-- A point of `X` on `I(T, O(T))` is a point `x` of `X` on `T` with a tangent vector at `x`. -/
def tangentSigmaEquiv :
    (algHomFunctor R A O).obj (op (I O T (O.obj (op T)))) ≃
      Σ x : A →ₐ[R] O.obj (op T), TangentAt O (algHomFunctor R A O) x (O.obj (op T)) where
  toFun y := ⟨asAlgHom ((algHomFunctor R A O).map (zero O T _).op y), ⟨y, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨x, y, hy⟩ := p
    subst hy
    rfl

/-- The tangent vectors at `x` with values in `O(T)` are the `x`-semilinear maps
`Ω_{A/R} → O(T)`. -/
noncomputable def tangentEquivSemilinear (x : A →ₐ[R] O.obj (op T)) :
    TangentAt O (algHomFunctor R A O) x (O.obj (op T)) ≃ SemilinearOver x Ω[A⁄R] :=
  letI : Algebra A (O.obj (op T)) := x.toRingHom.toAlgebra
  haveI : IsScalarTower R A (O.obj (op T)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (x.commutes r).symm
  (tangentEquivKaehler (x := x) (M := O.obj (op T)) (fun _ _ ↦ rfl)).trans
    { toFun l := ⟨l.toAddMonoidHom, fun a w ↦ l.map_smul a w⟩
      invFun l := { toFun := l.1, map_add' := l.1.map_add, map_smul' := l.2 }
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **II 3.3** for `X = Spec A` over `R`: the tangent bundle `T_{X/S}`, `T ↦ X(I(T, O(T)))`, is the
vector fibration `V(Ω_{X/S}) = Spec Sym_A(Ω_{A/R})`, `T ↦ Hom_R(Sym_A(Ω_{A/R}), O(T))`. -/
noncomputable def tangentBundleEquiv :
    (algHomFunctor R A O).obj (op (I O T (O.obj (op T)))) ≃
      (SymmetricAlgebra A Ω[A⁄R] →ₐ[R] O.obj (op T)) :=
  (tangentSigmaEquiv T).trans
    ((Equiv.sigmaCongrRight fun x ↦ tangentEquivSemilinear T x).trans symAlgHomEquiv.symm)

lemma tangentBundleEquiv_algebraMap (y : (algHomFunctor R A O).obj (op (I O T (O.obj (op T)))))
    (a : A) : tangentBundleEquiv T y (algebraMap A (SymmetricAlgebra A Ω[A⁄R]) a) =
      res O (zero O T (O.obj (op T))) (asAlgHom y a) :=
  symLift_algebraMap _ _ a

lemma tangentBundleEquiv_ι_D (y : (algHomFunctor R A O).obj (op (I O T (O.obj (op T)))))
    (a : A) : tangentBundleEquiv T y
      (SymmetricAlgebra.ι A Ω[A⁄R] (KaehlerDifferential.D R A a)) =
      tangentDerivFun (x := asAlgHom ((algHomFunctor R A O).map (zero O T _).op y))
        (⟨y, rfl⟩ : TangentAt O (algHomFunctor R A O) _ (O.obj (op T))) a := by
  rw [tangentBundleEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
  refine (symLift_ι _ _ _).trans ?_
  let _ : Algebra A (O.obj (op T)) :=
    (asAlgHom ((algHomFunctor R A O).map (zero O T _).op y)).toRingHom.toAlgebra
  exact Derivation.liftKaehlerDifferential_comp_D _ a

/-- **II 2.2.2** for `X = Spec A`: `tangentBundleEquiv` is an isomorphism over `X`. The
projection `T_{X/S} → X` (restriction to `T`) corresponds to `V(Ω_{X/S}) → X`, given by
`A → Sym_A(Ω_{A/R})`. -/
lemma tangentBundleEquiv_comp_algebraMap
    (y : (algHomFunctor R A O).obj (op (I O T (O.obj (op T))))) :
    (tangentBundleEquiv T y).comp (IsScalarTower.toAlgHom R A (SymmetricAlgebra A Ω[A⁄R])) =
      asAlgHom ((algHomFunctor R A O).map (zero O T (O.obj (op T))).op y) :=
  AlgHom.ext fun a ↦ tangentBundleEquiv_algebraMap T y a

section Naturality

omit [IsSplit O] in
/-- Two `R`-algebra maps out of `Sym_A(Ω_{A/R})` are equal if they agree on `A` and on the
differentials `da`. -/
lemma symAlgHom_ext {Γ : Type w} [CommRing Γ] [Algebra R Γ]
    {φ ψ : SymmetricAlgebra A Ω[A⁄R] →ₐ[R] Γ}
    (h₁ : ∀ a, φ (algebraMap A _ a) = ψ (algebraMap A _ a))
    (h₂ : ∀ a, φ (SymmetricAlgebra.ι A _ (KaehlerDifferential.D R A a)) =
      ψ (SymmetricAlgebra.ι A _ (KaehlerDifferential.D R A a))) : φ = ψ := by
  refine AlgHom.ext fun s ↦ ?_
  induction s using SymmetricAlgebra.induction with
  | algebraMap a => exact h₁ a
  | ι w =>
    have hw : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      exact h₂ a
    | zero => rw [map_zero, map_zero, map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw]
    | smul c w _ hw => rw [map_smul, Algebra.smul_def, map_mul, map_mul, h₁, hw]
  | mul s t hs ht => rw [map_mul, map_mul, hs, ht]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

variable {T} {T' : C} (f : T' ⟶ T)

/-- **II 3.3** for `X = Spec A`, naturality: `tangentBundleEquiv` is an isomorphism between the
functors `T ↦ X(I(T, O(T)))` and `T ↦ Hom_R(Sym_A(Ω_{A/R}), O(T))`. -/
theorem tangentBundleEquiv_naturality
    (y : (algHomFunctor R A O).obj (op (I O T (O.obj (op T))))) :
    tangentBundleEquiv T' ((algHomFunctor R A O).map (SquareZero.dualMap O f).op y) =
      (OverRing.map R O f.op).comp (tangentBundleEquiv T y) := by
  have hx (a : A) :
      res O (zero O T' (O.obj (op T'))) (res O (SquareZero.dualMap O f) (asAlgHom y a)) =
      res O f (res O (zero O T (O.obj (op T))) (asAlgHom y a)) := by
    rw [← res_comp, ← res_comp, SquareZero.dualMap, SquareZero.zero_map]
  refine symAlgHom_ext (fun a ↦ ?_) (fun a ↦ ?_)
  · rw [tangentBundleEquiv_algebraMap, AlgHom.comp_apply, tangentBundleEquiv_algebraMap]
    exact hx a
  · rw [tangentBundleEquiv_ι_D, AlgHom.comp_apply, tangentBundleEquiv_ι_D]
    apply tangentDerivFun_eq
    change res O (SquareZero.dualMap O f) (asAlgHom y a) = _
    rw [tangent_apply (⟨y, rfl⟩ : TangentAt O (algHomFunctor R A O) _ (O.obj (op T))) a,
      map_add, SquareZero.dualMap, SquareZero.res_map_coord, ← res_comp, SquareZero.map_ρ,
      res_comp]
    congr 2
    exact (hx a).symm

end Naturality

end SGA.SGA3.ExposeII
