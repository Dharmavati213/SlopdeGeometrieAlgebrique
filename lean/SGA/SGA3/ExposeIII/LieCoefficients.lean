/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieModuleAdditive
import SGA.SGA3.ExposeIII.HomomorphismLifting

/-!
# SGA 3, Exposé III, 2.8 and 2.9: coefficients in the Lie algebra

The base is `S = Spec R`, and `J` is a nilpotent ideal. If the modules `Jⁿ⁺¹ / Jⁿ⁺²` are finitely generated and projective over `R / J`, the
conditions of 2.6 follow from the same conditions for `Lie(X₀)` (2.8). With `Y = X` this gives 2.9.

The functor `Lie(X₀)` is `D ↦ Lie(X)(D, D ⊗ R / J)` on algebras `D` over `R / J`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits GroupScheme GroupPoints Opposite TensorProduct AffOver
open SGA.SGA3.ExposeIX
open scoped MonObj

namespace SGA.SGA3.ExposeIII

variable {R : Type u} [CommRing R] {J : Ideal R}

/-- The modules `Jⁿ⁺¹ / Jⁿ⁺²` are finitely generated and projective over `R / J`, i.e. direct factors of `(R / J) ^ m`. -/
def GradedProjective (J : Ideal R) : Prop :=
  ∀ n, ∃ (m : ℕ) (i : gradedPiece J n →ₗ[R] (Fin m → R ⧸ J)) (p : (Fin m → R ⧸ J) →ₗ[R] gradedPiece J n), p ∘ₗ i = LinearMap.id

section

variable {A : Type u} [CommRing A] [HopfAlgebra R A] [Module.Flat R A] {G : Grp (Over (Spec (.of R)))} [Smooth G.X.hom]

/-- III.2.8 (i), for finitely generated projective modules `Jⁿ⁺¹ / Jⁿ⁺²` (SGA: locally free, perhaps of infinite rank): let `Y = Spec A` be a flat
affine group and `X` a smooth group scheme over `S = Spec R`. If `H²(Y₀, Lie(X₀)) = 0`, every homomorphism `u₀ : Y₀ ⟶ X₀` lifts to a
homomorphism `Y ⟶ X`. -/
theorem exists_hom_lift_of_lie (hJ : IsNilpotent J) (hgr : GradedProjective J)
    (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G)
    (h : IsZero ((GModule.cohomology _ _ 2).obj
      (lieModule (isGluing_algPoints G.X) (isHomPoint_pointsMap J u₀) (R ⧸ J)))) :
    ∃ u : specGrp R A ⟶ G, (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = u₀ :=
  exists_hom_lift hJ u₀ fun n ↦ by
    obtain ⟨m, i, p, hip⟩ := hgr n
    exact isZero_cohomology_lieModule_of_retract _ _ h i p hip

/-- III.2.8 (ii), for finitely generated projective modules `Jⁿ⁺¹ / Jⁿ⁺²`: if `H¹(Y₀, Lie(X₀)) = 0`, two homomorphisms `Y ⟶ X` which are equal over
`S₀` are conjugate by a point of `X(S)` which is trivial over `S₀`. -/
theorem exists_conj_lift_of_lie (hJ : IsNilpotent J) (hgr : GradedProjective J) (u v : specGrp R A ⟶ G)
    (huv : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = (GroupScheme.baseChange (specBase R (R ⧸ J))).map v)
    (h : IsZero ((GModule.cohomology _ _ 1).obj
      (lieModule (isGluing_algPoints G.X) (isHomPoint_homPt u J) (R ⧸ J)))) :
    ∃ g : MonoidalCategoryStruct.tensorUnit (Over (Spec (.of R))) ⟶ G.X, restrictPt J g = 1 ∧ v.hom.hom = conjHom g u :=
  exists_conj_lift hJ u v huv fun n ↦ by
    obtain ⟨m, i, p, hip⟩ := hgr n
    exact isZero_cohomology_lieModule_of_retract _ _ h i p hip

end

section Endomorphisms

lemma isIso_of_isIso_comp {C : Type*} [Category C] {X Y : C} (u : X ⟶ Y) (v : Y ⟶ X) [IsIso (u ≫ v)] [IsIso (v ≫ u)] :
    IsIso u := by
  have hm : IsSplitMono u := ⟨⟨v ≫ inv (u ≫ v), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  have he : IsSplitEpi u := ⟨⟨inv (v ≫ u) ≫ v, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  exact isIso_of_epi_of_isSplitMono u

lemma map_comp_eq_id {C D : Type*} [Category C] [Category D] (K : C ⥤ D) {X Y : C} (u : X ⟶ Y) (v : Y ⟶ X)
    {u₀ : K.obj X ⟶ K.obj Y} {v₀ : K.obj Y ⟶ K.obj X} (hu : K.map u = u₀) (hv : K.map v = v₀) (h : u₀ ≫ v₀ = 𝟙 _) :
    K.map (u ≫ v) = 𝟙 _ := by
  rw [Functor.map_comp, hu, hv, h]

variable {A : Type u} [CommRing A]

/-- An endomorphism of an `R`-algebra which is the identity modulo a nilpotent ideal of `R` is bijective (part of III.0.7 a)). -/
lemma bijective_of_red_comp_eq [Algebra R A] (hJ : IsNilpotent J) (φ : A →ₐ[R] A) (h : (red J A).comp φ = red J A) :
    Function.Bijective φ := by
  obtain ⟨n, hn⟩ := hJ
  let N : A →ₗ[R] A := φ.toLinearMap - LinearMap.id
  have hN (a : A) : N a ∈ extIdeal J A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change red J A (φ a - a) = 0
    rw [map_sub, show red J A (φ a) = red J A a from congr($h a), sub_self]
  have hN' (k : ℕ) : ∀ a ∈ extIdeal (J ^ k) A, N a ∈ extIdeal (J ^ (k + 1)) A := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      have e : N (algebraMap R A r) = r • N 1 := by rw [← map_smul, Algebra.algebraMap_eq_smul_one]
      rw [e, Algebra.smul_def, extIdeal, pow_succ, Ideal.map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hr) (hN 1)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x hx hNx =>
      have e : N (b • x) = φ b * N x + N b * x := by
        change φ (b * x) - b * x = φ b * (φ x - x) + (φ b - b) * x
        rw [map_mul]
        ring
      rw [e]
      refine add_mem (Ideal.mul_mem_left _ _ hNx) ?_
      rw [extIdeal, pow_succ', Ideal.map_mul]
      exact Ideal.mul_mem_mul (hN b) hx
  have hpow (k : ℕ) (a : A) : (N ^ k) a ∈ extIdeal (J ^ k) A := by
    induction k with
    | zero => rw [pow_zero, extIdeal, Ideal.one_eq_top, Ideal.map_top]; exact Submodule.mem_top
    | succ k ih =>
      have e : (N ^ (k + 1)) a = N ((N ^ k) a) := congr($(pow_succ' (M := Module.End R A) N k) a)
      rw [e]
      exact hN' k _ ih
  have hnil : IsNilpotent N := ⟨n, LinearMap.ext fun a ↦ by
    have := hpow n a
    rw [hn, Ideal.zero_eq_bot, extIdeal, Ideal.map_bot, Ideal.mem_bot] at this
    exact this⟩
  have hu : IsUnit (1 + N) := hnil.isUnit_one_add
  have e : (1 + N : Module.End R A) = φ.toLinearMap := add_sub_cancel _ _
  rw [e] at hu
  exact (Module.End.isUnit_iff _).mp hu

variable [HopfAlgebra R A]

/-- Part of III.0.7 a): an endomorphism of an affine group over `S = Spec R` which induces the identity over `S₀ = Spec (R / J)`, where `J` is
nilpotent, is an automorphism. -/
theorem isIso_of_baseChange_eq_id (hJ : IsNilpotent J) (u : specGrp R A ⟶ specGrp R A)
    (hu : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = 𝟙 _) : IsIso u := by
  obtain ⟨φ, hφ⟩ := exists_specPt_eq (homPt u)
  have h := pt_red_eq_of_baseChange_eq J (u := u) (v := 𝟙 _) (by rw [hu, CategoryTheory.Functor.map_id])
  have h₁ : homPt (𝟙 (specGrp R A)) = specPt (AlgHom.id R A) := by
    refine ptHom_ext ?_
    rw [ptLeft_specPt]
    exact (Spec.map_id _).symm
  rw [← hφ, h₁, pt_specPt, pt_specPt] at h
  have h₂ : (red J A).comp φ = (red J A).comp (AlgHom.id R A) := by
    have := (Spec.mapMulEquiv (R := R) (S := A) (T := A ⧸ extIdeal J A)).injective h
    exact congrArg WithConv.ofConv this
  have hb := bijective_of_red_comp_eq hJ φ (h₂.trans (AlgHom.comp_id _))
  have hleft : u.hom.hom.left = Spec.map (CommRingCat.ofHom φ.toRingHom) := (congrArg ptLeft hφ).symm
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have : IsIso ((Over.forget _).map u.hom.hom) := by
    change IsIso u.hom.hom.left
    rw [hleft]
    exact inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom φ.toRingHom).op))
  have : IsIso u.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((Mon.forget _).map u.hom) := this
  have : IsIso ((Grp.forget₂Mon _).map u) := isIso_of_reflects_iso u.hom (Mon.forget _)
  exact isIso_of_reflects_iso u (Grp.forget₂Mon _)

variable [Module.Flat R A] [Smooth (specGrp R A).X.hom]

omit [Module.Flat R A] in
/-- III.2.9 (i), for finitely generated projective modules `Jⁿ⁺¹ / Jⁿ⁺²`: let `X = Spec A` be a smooth affine group over `S`. If `H¹(X₀, Lie(X₀)) = 0`,
every endomorphism of `X` which induces the identity on `X₀` is the inner automorphism of a point of `X(S)` which is trivial over `S₀`. -/
theorem exists_eq_conj [Module.Flat R A] (hJ : IsNilpotent J) (hgr : GradedProjective J) (u : specGrp R A ⟶ specGrp R A)
    (hu : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = 𝟙 _)
    (h : IsZero ((GModule.cohomology _ _ 1).obj
      (lieModule (isGluing_algPoints (specGrp R A).X) (isHomPoint_homPt (𝟙 (specGrp R A)) J) (R ⧸ J)))) :
    ∃ g : MonoidalCategoryStruct.tensorUnit (Over (Spec (.of R))) ⟶ (specGrp R A).X, restrictPt J g = 1 ∧
      u.hom.hom = conjHom g (𝟙 _) :=
  exists_conj_lift_of_lie hJ hgr (𝟙 _) u (by rw [hu, CategoryTheory.Functor.map_id]) h

/-- III.2.8 (i) for `Y = X`. -/
lemma exists_endo_lift (hJ : IsNilpotent J) (hgr : GradedProjective J)
    (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A))
    (h : IsZero ((GModule.cohomology _ _ 2).obj
      (lieModule (isGluing_algPoints (specGrp R A).X) (isHomPoint_pointsMap J u₀) (R ⧸ J)))) :
    ∃ u : specGrp R A ⟶ specGrp R A, (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = u₀ :=
  exists_hom_lift_of_lie (A := A) (G := specGrp R A) hJ hgr u₀ h

/-- III.2.9 (ii), for finitely generated projective modules `Jⁿ⁺¹ / Jⁿ⁺²`: let `X = Spec A` be a smooth affine group over `S`. If
`H²(X₀, Lie(X₀)) = 0`, every automorphism of `X₀` extends to an automorphism of `X`. The action of `X₀` on `Lie(X₀)` in the hypothesis is the one
defined by the automorphism (respectively its inverse) and the adjoint action; SGA has only the adjoint action, and the two cohomologies are
isomorphic. -/
theorem exists_iso_lift (hJ : IsNilpotent J) (hgr : GradedProjective J)
    (u₀ v₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A)) (huv : u₀ ≫ v₀ = 𝟙 _) (hvu : v₀ ≫ u₀ = 𝟙 _)
    (h : IsZero ((GModule.cohomology _ _ 2).obj
      (lieModule (isGluing_algPoints (specGrp R A).X) (isHomPoint_pointsMap J u₀) (R ⧸ J))))
    (h' : IsZero ((GModule.cohomology _ _ 2).obj
      (lieModule (isGluing_algPoints (specGrp R A).X) (isHomPoint_pointsMap J v₀) (R ⧸ J)))) :
    ∃ u : specGrp R A ≅ specGrp R A, (GroupScheme.baseChange (specBase R (R ⧸ J))).map u.hom = u₀ := by
  have hu' := exists_endo_lift hJ hgr u₀ h
  have hv' := exists_endo_lift hJ hgr v₀ h'
  clear h h'
  obtain ⟨u, hu⟩ := hu'
  obtain ⟨v, hv⟩ := hv'
  have h₁ : IsIso (u ≫ v) := isIso_of_baseChange_eq_id hJ _ (map_comp_eq_id _ u v hu hv huv)
  have h₂ : IsIso (v ≫ u) := isIso_of_baseChange_eq_id hJ _ (map_comp_eq_id _ v u hv hu hvu)
  have hi : IsIso u := isIso_of_isIso_comp u v
  exact ⟨asIso u, hu⟩

end Endomorphisms

end SGA.SGA3.ExposeIII
