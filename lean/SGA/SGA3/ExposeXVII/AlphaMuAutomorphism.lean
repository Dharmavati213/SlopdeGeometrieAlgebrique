/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.AlphaMuHom


/-!
# SGA 3, Exposé XVII, 7.2.2 ii): the unipotent part of `U × M` is not characteristic

Let `U` be a group with functions `A` and `M = D(N)` a diagonalizable group, with functions the
group algebra `R[N]`. A homomorphism `h : U → M`, that is a bialgebra map `χ : R[N] → A`, gives
the automorphism `(u, m) ↦ (u, h(u) m)` of `U × M`; on functions it is the twist
`a ⊗ [n] ↦ a χ[n] ⊗ [n]` of `A ⊗ R[N]` (`twistAlgHom`, `twistBialgHom`), with inverse the twist by
`n ↦ χ[-n]` (`twistBialgEquiv`). The composite `U → U × M → U × M → M` is `h`
(`restrictLeft_twist_includeRight`), while without the twist it is trivial
(`restrictLeft_comp_includeRight`).

With the nontrivial `h : α_p → μ_p` over `R` with `ε ≠ 0`, `ε² = 0` (`exists_bialgHom_alphaP_ne`):
the automorphism moves `U = α_p` inside `α_p × μ_p` (`exists_bialgEquiv_not_preserving_alphaP`).
-/

open Coalgebra TensorProduct Bialgebra

namespace SGA.SGA3.ExposeXVII

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Bialgebra R A]
  {M : Type*} [AddCommGroup M]

/-- The algebra map `R[M] → A ⊗ R[M]`, `b ↦ Σ χ(b₁) ⊗ b₂`. -/
noncomputable def twistRight (χ : AddMonoidAlgebra R M →ₐ[R] A) :
    AddMonoidAlgebra R M →ₐ[R] A ⊗[R] AddMonoidAlgebra R M :=
  (Algebra.TensorProduct.map χ (AlgHom.id R _)).comp (comulAlgHom R (AddMonoidAlgebra R M))

/-- The twist `a ⊗ b ↦ a Σ χ(b₁) ⊗ b₂` of `A ⊗ R[M]` by `χ`: on points, `(u, m) ↦ (u, h(u) m)`. -/
noncomputable def twistAlgHom (χ : AddMonoidAlgebra R M →ₐ[R] A) :
    A ⊗[R] AddMonoidAlgebra R M →ₐ[R] A ⊗[R] AddMonoidAlgebra R M :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (twistRight χ)
    fun _ _ ↦ Commute.all _ _

lemma twistAlgHom_tmul_single (χ : AddMonoidAlgebra R M →ₐ[R] A) (a : A) (n : M) :
    twistAlgHom χ (a ⊗ₜ AddMonoidAlgebra.single n 1) =
      (a * χ (AddMonoidAlgebra.single n 1)) ⊗ₜ AddMonoidAlgebra.single n 1 := by
  simp [twistAlgHom, twistRight]

lemma twistAlgHom_tmul_one (χ : AddMonoidAlgebra R M →ₐ[R] A) (a : A) :
    twistAlgHom χ (a ⊗ₜ 1) = a ⊗ₜ 1 := by
  simp [twistAlgHom]

lemma twistAlgHom_comp_includeLeft (χ : AddMonoidAlgebra R M →ₐ[R] A) :
    (twistAlgHom χ).comp Algebra.TensorProduct.includeLeft =
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] AddMonoidAlgebra R M) := by
  ext a
  simp [twistAlgHom_tmul_one]

variable (R) in
lemma comul_tmul_one {B : Type*} [CommRing B] [Bialgebra R B] (a : A) :
    comul (R := R) (a ⊗ₜ[R] (1 : B)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) (comul (R := R) a) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one]
  induction comul (R := R) a with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rfl
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

omit [AddCommGroup M] in
lemma comul_single_one [AddMonoid M] (n : M) :
    comul (R := R) (AddMonoidAlgebra.single n (1 : R)) =
      AddMonoidAlgebra.single n 1 ⊗ₜ[R] AddMonoidAlgebra.single n 1 := by
  rw [AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul]
  rfl

/-- The twist is a homomorphism of bialgebras if `χ` is. -/
noncomputable def twistBialgHom (χ : AddMonoidAlgebra R M →ₐc[R] A) :
    A ⊗[R] AddMonoidAlgebra R M →ₐc[R] A ⊗[R] AddMonoidAlgebra R M := by
  refine BialgHom.ofAlgHom (twistAlgHom (χ : AddMonoidAlgebra R M →ₐ[R] A)) ?_ ?_
  · refine Algebra.TensorProduct.ext ?_ ?_
    · ext a
      simp [twistAlgHom_tmul_one]
    · refine AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
      simp [twistAlgHom_tmul_single]
  · refine Algebra.TensorProduct.ext ?_ ?_
    · ext a
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Bialgebra.comulAlgHom_apply, twistAlgHom_tmul_one, comul_tmul_one]
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, twistAlgHom_comp_includeLeft]
    · refine AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
      simp only [AlgHom.coe_restrictScalars', AlgHom.comp_apply,
        Algebra.TensorProduct.includeRight_apply, Bialgebra.comulAlgHom_apply,
        twistAlgHom_tmul_single, one_mul, TensorProduct.comul_tmul, Bialgebra.comul_one,
        comul_single_one, Algebra.TensorProduct.one_def,
        AlgebraTensorModule.tensorTensorTensorComm_tmul, Algebra.TensorProduct.map_tmul]
      have hg : comul (R := R) (χ (AddMonoidAlgebra.single n 1)) =
          χ (AddMonoidAlgebra.single n 1) ⊗ₜ[R] χ (AddMonoidAlgebra.single n 1) := by
        rw [← CoalgHomClass.map_comp_comul_apply χ, comul_single_one, TensorProduct.map_tmul]
        rfl
      simp only [BialgHom.coe_toAlgHom]
      rw [hg, AlgebraTensorModule.tensorTensorTensorComm_tmul]

lemma twistAlgHom_comp_twistAlgHom (χ ψ : AddMonoidAlgebra R M →ₐ[R] A)
    (h : ∀ n : M, ψ (AddMonoidAlgebra.single n 1) * χ (AddMonoidAlgebra.single n 1) = 1) :
    (twistAlgHom χ).comp (twistAlgHom ψ) = AlgHom.id R _ := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · ext a
    simp [twistAlgHom_tmul_one]
  · refine AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
    simp [twistAlgHom_tmul_single, h n]

lemma mul_neg_single (χ : AddMonoidAlgebra R M →ₐ[R] A) (n : M) :
    χ (AddMonoidAlgebra.single (-n) 1) * χ (AddMonoidAlgebra.single n 1) = 1 := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, neg_add_cancel,
    ← AddMonoidAlgebra.one_def, map_one]

/-- The inverse twist, by `n ↦ χ(-n)`. -/
noncomputable def twistInv (χ : AddMonoidAlgebra R M →ₐc[R] A) : AddMonoidAlgebra R M →ₐc[R] A :=
  χ.comp (AddMonoidAlgebra.mapDomainBialgHom R (negAddMonoidHom : M →+ M))

lemma twistInv_single (χ : AddMonoidAlgebra R M →ₐc[R] A) (n : M) :
    twistInv χ (AddMonoidAlgebra.single n 1) = χ (AddMonoidAlgebra.single (-n) 1) := by
  simp [twistInv]

/-- The twist by a homomorphism of bialgebras `χ : R[M] → A` is an automorphism of the bialgebra
`A ⊗ R[M]`: on points, `(u, m) ↦ (u, h(u) m)`. -/
noncomputable def twistBialgEquiv (χ : AddMonoidAlgebra R M →ₐc[R] A) :
    A ⊗[R] AddMonoidAlgebra R M ≃ₐc[R] A ⊗[R] AddMonoidAlgebra R M :=
  BialgEquiv.ofBialgHom (twistBialgHom χ) (twistBialgHom (twistInv χ))
    (BialgHom.coe_toAlgHom_injective (twistAlgHom_comp_twistAlgHom _ _ fun n ↦ by
      change twistInv χ _ * χ _ = 1
      rw [twistInv_single]
      exact mul_neg_single (χ : AddMonoidAlgebra R M →ₐ[R] A) n))
    (BialgHom.coe_toAlgHom_injective (twistAlgHom_comp_twistAlgHom _ _ fun n ↦ by
      change χ _ * twistInv χ _ = 1
      rw [twistInv_single]
      simpa using mul_neg_single (χ : AddMonoidAlgebra R M →ₐ[R] A) (-n)))

attribute [local instance] gaBialgebra isCoideal_span_X_pow

variable (R A M) in
/-- The algebra map `A ⊗ R[M] → A`, `a ⊗ b ↦ ε(b) a`: on schemes, the inclusion `U → U × M`. -/
noncomputable def restrictLeft : A ⊗[R] AddMonoidAlgebra R M →ₐ[R] A :=
  (Algebra.TensorProduct.rid R R A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R A) (counitAlgHom R (AddMonoidAlgebra R M)))

/-- Without the twist, `U → U × M → M` is trivial: `U` is the kernel of the projection to `M`. -/
lemma restrictLeft_comp_includeRight :
    (restrictLeft R A M).comp Algebra.TensorProduct.includeRight =
      (Algebra.ofId R A).comp (counitAlgHom R (AddMonoidAlgebra R M)) := by
  refine AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  simp [restrictLeft]

/-- After the twist by `χ`, the composite `U → U × M → U × M → M` is `χ`. -/
lemma restrictLeft_twist_includeRight (χ : AddMonoidAlgebra R M →ₐc[R] A) :
    (restrictLeft R A M).comp (((twistBialgEquiv χ).toBialgHom :
      A ⊗[R] AddMonoidAlgebra R M →ₐ[R] A ⊗[R] AddMonoidAlgebra R M).comp
        Algebra.TensorProduct.includeRight) = χ := by
  refine AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  change restrictLeft R A M (twistAlgHom (χ : AddMonoidAlgebra R M →ₐ[R] A)
    (1 ⊗ₜ AddMonoidAlgebra.single n 1)) = χ (AddMonoidAlgebra.single n 1)
  simp [restrictLeft, twistAlgHom_tmul_single]

/-- **XVII 7.2.2 ii)**: the unipotent part `U` of `G = U × M` need not be a characteristic
subgroup. Over a ring `R` of characteristic `p` with `ε ≠ 0`, `ε² = 0`, take `U = α_p` and
`M = μ_p = D(ℤ/p)`, with functions `R[X]/(X^p) ⊗ R[ℤ/p]`. There is an automorphism `φ` of `G`
(the twist `(u, m) ↦ (u, h(u) m)` by the nontrivial `h : α_p → μ_p` of
`exists_bialgHom_alphaP_ne`) such that `U → G → G → M` is not trivial, so `φ(U) ⊄ U`; without `φ`
the composite is trivial (`restrictLeft_comp_includeRight`). -/
theorem exists_bialgEquiv_not_preserving_alphaP (p : ℕ) [Fact p.Prime] [CharP R p] {ε : R}
    (hε : ε * ε = 0) (hε0 : ε ≠ 0) :
    ∃ φ : AlphaP R p ⊗[R] AddMonoidAlgebra R (ZMod p) ≃ₐc[R]
        AlphaP R p ⊗[R] AddMonoidAlgebra R (ZMod p),
      (restrictLeft R (AlphaP R p) (ZMod p)).comp ((φ.toBialgHom :
        AlphaP R p ⊗[R] AddMonoidAlgebra R (ZMod p) →ₐ[R]
          AlphaP R p ⊗[R] AddMonoidAlgebra R (ZMod p)).comp Algebra.TensorProduct.includeRight) ≠
        (Algebra.ofId R (AlphaP R p)).comp (counitAlgHom R (AddMonoidAlgebra R (ZMod p))) := by
  obtain ⟨χ, hχ⟩ := exists_bialgHom_alphaP_ne p hε hε0
  exact ⟨twistBialgEquiv χ, by rw [restrictLeft_twist_includeRight]; exact hχ⟩

end SGA.SGA3.ExposeXVII
