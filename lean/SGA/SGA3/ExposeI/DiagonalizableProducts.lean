/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableKernel

/-!
# SGA 3, Exposé I, 4.4.4: `D_S(M × N) = D_S(M) × D_S(N)`

* `isIso_lift_diagonalizableMap_inl_inr`: the map `D_S(M × N) → D_S(M) × D_S(N)` dual to the
  inclusions of `M` and `N` is an isomorphism. With `D_S(ℤ) = 𝔾_{m,S}`
  (`diagonalizableGroupIntIso`) this gives `D(ℤ^r) = 𝔾_m^r`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace SGA.SGA3.ExposeI

variable {S : Scheme.{u}} {M N : Type u} [CommGroup M] [CommGroup N]

/-- **I 4.4.4**: `D_S(M × N) = D_S(M) × D_S(N)`, by the two maps dual to the inclusions of `M` and
`N`.
On points: a homomorphism `M × N → Γ(T)ˣ` is a pair of homomorphisms. The map is a homomorphism
of group schemes (`lift` of two homomorphisms), so this is an isomorphism of group schemes. -/
theorem isIso_lift_diagonalizableMap_inl_inr :
    IsIso (lift (diagonalizableMap S (MonoidHom.inl M N))
      (diagonalizableMap S (MonoidHom.inr M N))) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have h1 := congrArg (· ≫ fst _ _) hxy
    have h2 := congrArg (· ≫ snd _ _) hxy
    simp only [Category.assoc, lift_fst, lift_snd] at h1 h2
    apply (diagonalizableGroupPoints T).injective
    have e1 := congrArg (diagonalizableGroupPoints T) h1
    have e2 := congrArg (diagonalizableGroupPoints T) h2
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap]
      at e1 e2
    exact MonoidHom.ext fun mn ↦ by
      have : mn = (mn.1, 1) * (1, mn.2) := by simp
      rw [this, map_mul, map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun e1 mn.1) (DFunLike.congr_fun e2 mn.2)
  · let α := diagonalizableGroupPoints T (z ≫ fst _ _)
    let β := diagonalizableGroupPoints T (z ≫ snd _ _)
    refine ⟨(diagonalizableGroupPoints T).symm (α.coprod β), ?_⟩
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      apply (diagonalizableGroupPoints T).injective
      rw [diagonalizableGroupPoints_diagonalizableMap, MulEquiv.apply_symm_apply,
        MonoidHom.coprod_comp_inl]
    · simp only [Category.assoc, lift_snd]
      apply (diagonalizableGroupPoints T).injective
      rw [diagonalizableGroupPoints_diagonalizableMap, MulEquiv.apply_symm_apply,
        MonoidHom.coprod_comp_inr]

end SGA.SGA3.ExposeI
