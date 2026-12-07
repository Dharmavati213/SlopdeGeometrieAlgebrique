/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.HomDetection
import StacksFrontier.LinearAlgebra.Matrix.DeterminantalRank.ExteriorRank
import StacksFrontier.AlgebraicGeometry.Modules.FinitePresentationPullbackScheme
import StacksFrontier.AlgebraicGeometry.Modules.TildeFiniteness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleTypesUnderEquivalence

/-!
# SGA 2, VII.1.3 on an arbitrary scheme

If `P` is of finite presentation, `H` quasi-coherent, `ℋom(P, H) = 0` and `Supp H ⊆ Supp P`, then
`H = 0` (`isZero_of_isZero_internalHom`).

SGA's proof uses that a nonzero module has an associated prime, which needs a noetherian ring. Over
any ring one argues as follows (`subsingleton_of_subsingleton_linearMap`). Let `P` be the cokernel
of a matrix with `n` rows. Its minors of size `n` kill `P`, so a power of each kills a given
`x ≠ 0` of `H`, and some multiple `y ≠ 0` of `x` is killed by all of them. By McCoy's theorem over
`R / Ann y` there is a nonzero linear map `P → Ry`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

section Module

variable {R : Type u} [CommRing R]

/-- If the rows of a matrix `A` lie in a submodule `K` of `Rⁿ`, every minor of size `n` of `A`
multiplies `Rⁿ` into `K`. -/
theorem minor_smul_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (K : Submodule R (Fin n → R))
    (hA : ∀ i, A i ∈ K) (row : Fin n → Fin m) (col : Fin n → Fin n) (x : Fin n → R) :
    (A.submatrix row col).det • x ∈ K := by
  classical
  by_cases hcol : Function.Injective col
  · have hbij : Function.Bijective col := Finite.injective_iff_bijective.mp hcol
    let C := A.submatrix row col
    have hbasis : ∀ j, C.det • (Pi.single j (1 : R) : Fin n → R) ∈ K := by
      intro j
      obtain ⟨i, rfl⟩ := hbij.surjective j
      have hv : ∑ k, C.adjugate i k • A (row k) ∈ K :=
        Submodule.sum_mem _ fun k _ => K.smul_mem _ (hA _)
      have heq : ∑ k, C.adjugate i k • A (row k) = C.det • Pi.single (col i) (1 : R) := by
        ext l
        obtain ⟨j, rfl⟩ := hbij.surjective l
        have h := congrFun (congrFun C.adjugate_mul i) j
        rw [Matrix.mul_apply] at h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine h.trans ?_
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply,
          hcol.eq_iff]
        simp only [eq_comm]
      rwa [heq] at hv
    have hx : x = ∑ j, x j • (Pi.single j (1 : R) : Fin n → R) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact K.smul_mem _ (hbasis j)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hcol
    rw [Matrix.det_zero_of_column_eq hne fun k => by simp [Matrix.submatrix_apply, hij], zero_smul]
    exact K.zero_mem

variable (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
  (H : Type w) [AddCommGroup H] [Module R H]

/-- **VII.1.3, modules over any commutative ring**: a module `P` of finite presentation detects the
modules `H` with `Supp H ⊆ Supp P`: if `Hom(P, H) = 0` then `H = 0`. -/
theorem subsingleton_of_subsingleton_linearMap (hsupp : Module.support R H ⊆ Module.support R P)
    (hHom : Subsingleton (P →ₗ[R] H)) : Subsingleton H := by
  classical
  by_contra hH
  rw [not_subsingleton_iff_nontrivial] at hH
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  -- a presentation with at least as many relations as generators
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R P
  obtain ⟨m₀, s₀, hs₀⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  let m := m₀ + n
  let s : Fin m → Fin n → R := Fin.append s₀ fun _ => 0
  have hs : Submodule.span R (Set.range s) = K := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs₀ ▸ Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [s, Fin.append_left]
        exact hs₀ ▸ Submodule.subset_span ⟨i, rfl⟩
      | right i =>
        simp only [s, Fin.append_right]
        exact K.zero_mem
    · rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨Fin.castAdd n i, ?_⟩
      simp [s, Fin.append_left]
  let A : Matrix (Fin m) (Fin n) R := s
  have hAK : ∀ i, A i ∈ K := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  -- the minors of size `n` kill `P`
  let F : Ideal R := Ideal.span (Stacks.DeterminantalRank.minorSet A n)
  have hFP : F ≤ Module.annihilator R P := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨row, col, rfl⟩
    rw [SetLike.mem_coe, Module.mem_annihilator]
    intro p
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective K (e p)
    apply e.injective
    rw [map_smul, map_zero, ← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact minor_smul_mem A K hAK row col y
  have hfin : (Stacks.DeterminantalRank.minorSet A n).Finite := by
    refine (Set.finite_range fun q : (Fin n → Fin m) × (Fin n → Fin n) =>
      (A.submatrix q.1 q.2).det).subset ?_
    rintro _ ⟨row, col, rfl⟩
    exact ⟨(row, col), rfl⟩
  have hFfg : F.FG := ⟨hfin.toFinset, by simp [F]⟩
  have hrad : F ≤ (Submodule.span R {x}).annihilator.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨hp, hpprime⟩
    have hpH : (⟨p, hpprime⟩ : PrimeSpectrum R) ∈ Module.support R H :=
      Module.mem_support_iff_exists_annihilator.mpr ⟨x, hp⟩
    exact hFP.trans (Module.annihilator_le_of_mem_support (hsupp hpH))
  obtain ⟨N₀, hN₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hFfg
  -- an element `y ≠ 0` killed by all the minors
  have hex : ∃ N, ∀ a ∈ F ^ N, a • x = 0 :=
    ⟨N₀, fun a ha => (Submodule.mem_annihilator_span_singleton x a).mp (hN₀ ha)⟩
  have hN := Nat.find_spec hex
  have hNpos : Nat.find hex ≠ 0 := fun h0 => by
    rw [h0] at hN
    exact hx (by simpa using hN 1 (by simp))
  obtain ⟨N, hNe⟩ := Nat.exists_eq_succ_of_ne_zero hNpos
  have hmin := Nat.find_min hex (m := N) (by omega)
  push Not at hmin
  obtain ⟨a, ha, hax⟩ := hmin
  let y := a • x
  have hFy : ∀ d ∈ F, d • y = 0 := fun d hd => by
    rw [smul_smul]
    refine hN _ ?_
    rw [hNe, pow_succ']
    exact Ideal.mul_mem_mul hd ha
  let J : Ideal R := Ideal.torsionOf R H y
  have hJ : ∀ r, r ∈ J ↔ r • y = 0 := fun r => Ideal.mem_torsionOf_iff y r
  have hJne : J ≠ ⊤ := fun h => hax (by
    have : (1 : R) ∈ J := h ▸ Submodule.mem_top
    simpa using (hJ 1).mp this)
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJne
  let A' : Matrix (Fin m) (Fin n) (R ⧸ J) := A.map (Ideal.Quotient.mk J)
  have hni : ¬ Function.Injective (Matrix.mulVecLin A') := by
    refine Stacks.DeterminantalRank.mccoy_core A' (Nat.le_add_left n m₀) 1 one_ne_zero ?_
    rintro _ ⟨row, col, rfl⟩
    have : A'.submatrix row col = (A.submatrix row col).map (Ideal.Quotient.mk J) := rfl
    rw [this, one_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Ideal.Quotient.eq_zero_iff_mem, hJ]
    exact hFy _ (Ideal.subset_span ⟨row, col, rfl⟩)
  obtain ⟨v, hv, hv0⟩ : ∃ v : Fin n → R ⧸ J, A'.mulVec v = 0 ∧ v ≠ 0 := by
    by_contra! hall
    refine hni ((injective_iff_map_eq_zero _).mpr fun v hv => ?_)
    exact hall v hv
  choose r hr using fun j => Ideal.Quotient.mk_surjective (v j)
  -- the map `P → H`
  let φ : (Fin n → R) →ₗ[R] H := Fintype.linearCombination R fun j => r j • y
  have hφ : K ≤ LinearMap.ker φ := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [smul_smul]
    rw [← Finset.sum_smul, ← hJ, ← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    refine Eq.trans ?_ (congrFun hv i)
    simp only [map_mul, hr]
    rfl
  have h0 : (K.liftQ φ hφ).comp e.toLinearMap = 0 := Subsingleton.elim _ _
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  apply hj
  have h1 := LinearMap.congr_fun h0 (e.symm (Submodule.Quotient.mk (Pi.single j 1)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Submodule.liftQ_apply, LinearMap.zero_apply, φ, Fintype.linearCombination_apply_single,
    one_smul] at h1
  rw [← hr j, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, hJ]
  exact h1

end Module

set_option backward.isDefEq.respectTransparency false

/-- The module of a module of finite presentation on an affine open of a scheme is of finite
presentation. -/
theorem finitePresentation_affineModuleCoefficients {X : Scheme.{u}} (P : X.Modules)
    [P.IsFinitePresentation] (U : X.Opens) (hU : IsAffineOpen U) :
    Module.FinitePresentation Γ(X, U)
      (ExposeIII.affineModuleCoefficients (P.restrict hU.fromSpec)) := by
  have h1 : ((Scheme.Modules.pullback hU.fromSpec).obj P).IsFinitePresentation :=
    Stacks.Modules.isFinitePresentation_pullback hU.fromSpec P inferInstance
  have h2 : SheafOfModules.IsFinitePresentation (P.restrict hU.fromSpec) :=
    Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app P).symm h1
  have h3 : SheafOfModules.IsFinitePresentation
      (tilde (ExposeIII.affineModuleCoefficients (P.restrict hU.fromSpec))) :=
    Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
      (ExposeIII.affineQuasicoherentPresentationIso (P.restrict hU.fromSpec)).symm h2
  exact (AlgebraicGeometry.tilde_isFinitePresentation_iff _).mp h3

/-- **SGA 2 VII.1.3**: let `X` be any scheme, `P` a module of finite presentation and `H` a
quasi-coherent module such that `ℋom(P, H) = 0` and `Supp H ⊆ Supp P` (supports by stalks). Then
`H = 0`. SGA's `P` is coherent, which implies finite presentation. -/
theorem isZero_of_isZero_internalHom {X : Scheme.{u}} (P H : X.Modules)
    [P.IsFinitePresentation] [H.IsQuasicoherent]
    (hHom : IsZero (moduleSheafHomAb (Opens.grothendieckTopology X) P H))
    (hSupp : schemeModuleSupport H ⊆ schemeModuleSupport P) : IsZero H := by
  apply schemeModule_isZero_of_stalk_subsingleton
  intro x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have hfp := finitePresentation_affineModuleCoefficients P U hU
  have hlocal : schemeModuleSupport (H.restrict hU.fromSpec) ⊆
      schemeModuleSupport (P.restrict hU.fromSpec) := by
    rw [schemeModuleSupport_restrict, schemeModuleSupport_restrict]
    exact Set.preimage_mono hSupp
  have hHom' : Subsingleton
      (ExposeIII.affineModuleCoefficients (P.restrict hU.fromSpec) ⟶
        ExposeIII.affineModuleCoefficients (H.restrict hU.fromSpec)) :=
    (affineCoefficientsHomEquiv _ _).subsingleton_congr.mpr
      (subsingleton_affineChartHom_of_isZero_internalHom P H hHom U hU)
  have hcoeff : Subsingleton (ExposeIII.affineModuleCoefficients (H.restrict hU.fromSpec)) := by
    refine subsingleton_of_subsingleton_linearMap
      (ExposeIII.affineModuleCoefficients (P.restrict hU.fromSpec))
      (ExposeIII.affineModuleCoefficients (H.restrict hU.fromSpec)) ?_
      (ModuleCat.homEquiv.subsingleton_congr.mp hHom')
    rwa [affineModuleCoefficients_support, affineModuleCoefficients_support]
  have hxrange : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hxU
  obtain ⟨p, rfl⟩ := hxrange
  apply (ExposeIII.schemeModuleRestrictStalkAddEquiv hU.fromSpec H p).toEquiv.subsingleton_congr.mp
  exact (affineCoefficientsStalkAddEquiv (H.restrict hU.fromSpec) p).toEquiv.subsingleton_congr.mp
    inferInstance

end SGA.SGA2.ExposeVII
