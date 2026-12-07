/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.NormalFlatnessDepth
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.FinitenessDepthCriterionDualizing
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.ComplementTildeStalk
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.FiniteLocallyFreeAdicFreeStalks
import StacksFrontier.RingTheory.Dualizing.LocalCohomologyNoetherian.Depth
import StacksFrontier.RingTheory.LocalCohomology.EssentiallyConstantConsequences
import StacksFrontier.RingTheory.LocalCohomology.FinitenessAnnihilatorCriterion

/-!
# SGA 2, Exposé XII, 4.5: finiteness of the cohomology of a vector bundle on `U₀`

Let `A` be a noetherian local ring and `J` a proper ideal with `depth A/J ≥ 3`. If a finite
`A`-module `N` is, at every prime other than the maximal ideal, locally a direct sum of copies of
`A/J`, then `Hⁱ_𝔪(N)` is finite for `i ≤ 2` (`finite_localCohomology_of_locally_free`).

Locally on `Spec A ∖ {𝔪}`, some multiple `s · id_N` factors through a direct sum of copies of `A/J`,
whose `Hⁱ_𝔪` vanish for `i ≤ 2`; so `s` kills `Hⁱ_𝔪(N)`. Local cohomology killed by a power of `𝔪`
in degrees `≤ 2` is finite in degrees `≤ 2` ([Stacks, Tag 0AW8]).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization Stacks.LocalCohomology

attribute [local instance] HasDerivedCategory.standard

section Algebra

/-- If two finite modules over a noetherian ring become isomorphic after localization at `S`, a
multiple `s · id` of the identity of the first factors through the second, for some `s ∈ S`. -/
theorem exists_comp_eq_smul {A : Type*} [CommRing A] [IsNoetherianRing A] (S : Submonoid A)
    {N N' M M' : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N] [AddCommGroup N']
    [Module A N'] [Module.Finite A N'] [AddCommGroup M] [Module A M] [AddCommGroup M']
    [Module A M'] (f : N →ₗ[A] M) [IsLocalizedModule S f] (f' : N' →ₗ[A] M')
    [IsLocalizedModule S f'] (e : M ≃ₗ[A] M') :
    ∃ s ∈ S, ∃ (u : N →ₗ[A] N') (v : N' →ₗ[A] N), v ∘ₗ u = s • LinearMap.id := by
  have : Module.FinitePresentation A N := Module.finitePresentation_of_finite A N
  have : Module.FinitePresentation A N' := Module.finitePresentation_of_finite A N'
  obtain ⟨u, s₁, hu⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S f'
    (e.toLinearMap ∘ₗ f)
  obtain ⟨v, s₂, hv⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S f
    (e.symm.toLinearMap ∘ₗ f')
  have h : f ∘ₗ (v ∘ₗ u) = f ∘ₗ (((s₂ : A) * s₁) • LinearMap.id) := by
    ext x
    have h1 := LinearMap.congr_fun hv (u x)
    have h2 := LinearMap.congr_fun hu x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
    rw [h1, h2, Submonoid.smul_def, Submonoid.smul_def, map_smul, e.symm_apply_apply,
      LinearMap.id_apply, map_smul, mul_smul]
  obtain ⟨s₃, hs₃⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S f _ _ h
  refine ⟨s₃ * (s₂ * s₁), mul_mem s₃.2 (mul_mem s₂.2 s₁.2), u, (s₃ : A) • v, ?_⟩
  ext x
  have h1 := LinearMap.congr_fun hs₃ x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submonoid.smul_def, LinearMap.id_apply]
    at h1 ⊢
  rw [h1, smul_smul]

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (J : Ideal A)

/-- The local cohomology of `(A/J)^r` in degrees `< depth A/J` vanishes. -/
theorem isZero_localCohomology_pi (d r : ℕ) (hJ : J ≠ ⊤)
    (hdepth : (d : ℕ∞) ≤ Module.depth A (maximalIdeal A) (A ⧸ J)) (i : ℤ) (hi : i < d) :
    IsZero (localCohomologyWithSupportIn.{u, u} A
      (PrimeSpectrum.zeroLocus (maximalIdeal A : Set A))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (Fin r → A ⧸ J))) i) := by
  rcases lt_or_ge i 0 with hneg | hnonneg
  · exact isZero_localCohomologyWithSupportIn_single_of_neg.{u, u} A _ _ i hneg
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hnonneg).symm⟩
  have hnt : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  cases r with
  | zero =>
    have hz : IsZero (ModuleCat.of A (Fin 0 → A ⧸ J)) :=
      ModuleCat.isZero_iff_subsingleton.2 (inferInstanceAs (Subsingleton (Fin 0 → A ⧸ J)))
    exact Functor.map_isZero _ (Functor.map_isZero _ (Functor.map_isZero _ hz))
  | succ r =>
    have hN : Nontrivial (Fin (r + 1) → A ⧸ J) := inferInstance
    have hm : maximalIdeal A • (⊤ : Submodule A (ModuleCat.of A (Fin (r + 1) → A ⧸ J))) ≠ ⊤ := by
      intro h
      have hbot : (⊤ : Submodule A (Fin (r + 1) → A ⧸ J)) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) ⊤ Module.Finite.fg_top
          h.ge (by rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top])
      exact (not_subsingleton (Fin (r + 1) → A ⧸ J))
        ((Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top hbot.symm))
    have hd : (n : ℕ∞) < Module.depth A (maximalIdeal A) (Fin (r + 1) → A ⧸ J) := by
      have hloc : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
      have hs : Function.Surjective (algebraMap A (A ⧸ J)) := Ideal.Quotient.mk_surjective
      have h1 : Module.depth A (maximalIdeal A) (A ⧸ J) ≤
          Module.depth A (maximalIdeal A) (Fin (r + 1) → A ⧸ J) := by
        rw [Module.depth_eq_depth_map_algebraMap hs (maximalIdeal A) (A ⧸ J),
          Module.depth_eq_depth_map_algebraMap hs (maximalIdeal A) (Fin (r + 1) → A ⧸ J)]
        exact AlgebraicGeometry.depth_le_depth_of_free _ _
      refine lt_of_lt_of_le ?_ (hdepth.trans h1)
      exact_mod_cast hi
    exact ModuleCat.isZero_iff_subsingleton.2
      (subsingleton_localCohomologyWithSupportIn_of_lt_depth.{u, u} A (maximalIdeal A)
        (ModuleCat.of A (Fin (r + 1) → A ⧸ J)) hm n hd)

/-- If `s · id_N` factors through `(A/J)^r` and `depth A/J ≥ d`, then `s` kills `Hⁱ_𝔪(N)` for
`i < d`. -/
theorem mem_annihilator_localCohomology (d : ℕ) (hJ : J ≠ ⊤)
    (hdepth : (d : ℕ∞) ≤ Module.depth A (maximalIdeal A) (A ⧸ J)) {N : Type u} [AddCommGroup N]
    [Module A N] {r : ℕ} (u : N →ₗ[A] (Fin r → A ⧸ J)) (v : (Fin r → A ⧸ J) →ₗ[A] N) (s : A)
    (huv : v ∘ₗ u = s • LinearMap.id) (i : ℤ) (hi : i < d) :
    s ∈ Module.annihilator A (localCohomologyWithSupportIn.{u, u} A
      (PrimeSpectrum.zeroLocus (maximalIdeal A : Set A))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A N)) i) := by
  let H := localCohomologyWithSupportInModuleFunctor.{u, u} A
    (PrimeSpectrum.zeroLocus (maximalIdeal A : Set A)) i
  have hz : IsZero (H.obj (ModuleCat.of A (Fin r → A ⧸ J))) :=
    isZero_localCohomology_pi A J d r hJ hdepth i hi
  have hs : s • 𝟙 (ModuleCat.of A N) = ModuleCat.ofHom u ≫ ModuleCat.ofHom v := by
    refine ModuleCat.hom_ext ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, huv]
    rfl
  have h0 : s • 𝟙 (H.obj (ModuleCat.of A N)) = 0 := by
    rw [← H.map_id, ← H.map_smul, hs, H.map_comp, hz.eq_of_tgt (H.map (ModuleCat.ofHom u)) 0,
      zero_comp]
  refine Module.mem_annihilator.2 fun x ↦ ?_
  exact congrArg (fun φ : H.obj (ModuleCat.of A N) ⟶ _ ↦ φ.hom x) h0

/-- **Finiteness of local cohomology**: let `A` be a noetherian local ring, `J` a proper ideal with
`depth A/J ≥ d + 1`, and `N` a finite `A`-module which is, at each prime other than the maximal
ideal, locally a direct sum of copies of `A/J`. Then `Hⁱ_𝔪(N)` is finite for `i ≤ d`. -/
theorem finite_localCohomology_of_locally_free (d : ℕ) (hJ : J ≠ ⊤)
    (hdepth : ((d + 1 : ℕ) : ℕ∞) ≤ Module.depth A (maximalIdeal A) (A ⧸ J)) (N : Type u)
    [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : ∀ p : PrimeSpectrum A, p ≠ closedPoint A → ∃ s ∉ p.asIdeal, ∃ (r : ℕ)
      (u : N →ₗ[A] (Fin r → A ⧸ J)) (v : (Fin r → A ⧸ J) →ₗ[A] N), v ∘ₗ u = s • LinearMap.id)
    (i : ℤ) (hi : i ≤ d) :
    Module.Finite A (localCohomologyWithSupportIn.{u, u} A
      (PrimeSpectrum.zeroLocus (maximalIdeal A : Set A))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A N)) i) := by
  have : Module.Finite A (ModuleCat.of A N : Type u) := ‹Module.Finite A N›
  refine (finite_localCohomologyWithSupportIn_iff_exists_annihilator.{u, u} A
    (PrimeSpectrum.zeroLocus (maximalIdeal A : Set A))
    (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization (ModuleCat.of A N) d).2 ?_ i hi
  refine ⟨Ideal.span {s | ∃ (r : ℕ) (u : N →ₗ[A] (Fin r → A ⧸ J)) (v : (Fin r → A ⧸ J) →ₗ[A] N),
    v ∘ₗ u = s • LinearMap.id}, fun p hp ↦ ?_, fun i hi ↦ Ideal.span_le.2 ?_⟩
  · by_contra hpm
    have hne : p ≠ closedPoint A := by
      rintro rfl
      exact hpm (by rw [PrimeSpectrum.mem_zeroLocus]; exact le_rfl)
    obtain ⟨s, hs, r, u, v, huv⟩ := hN p hne
    exact hs ((PrimeSpectrum.mem_zeroLocus _ _).1 hp (Ideal.subset_span ⟨r, u, v, huv⟩))
  · rintro s ⟨r, u, v, huv⟩
    exact mem_annihilator_localCohomology A J (d + 1) hJ hdepth u v s huv i (by push_cast; omega)

end Algebra

section Sheaf

variable (S : AlgebraizationSituation.{u}) [IsLocalRing S.A]
  (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))

omit [IsLocalRing S.A] in
/-- The local ring of `U` at `y` is the localization of `A` at the prime of `y`. -/
theorem isLocalization_baseToPointStalk (y : S.U.toScheme) :
    letI := (baseToPointStalk S y).toAlgebra
    IsLocalization (underlyingPrime S y).asIdeal.primeCompl (S.U.toScheme.presheaf.stalk y) := by
  let := (baseToPointStalk S y).toAlgebra
  let e : Localization.AtPrime (underlyingPrime S y).asIdeal ≃ₐ[S.A]
      S.U.toScheme.presheaf.stalk y :=
    { (pointStalkRingEquiv S y).symm with
      commutes' := fun a ↦ by
        refine (pointStalkRingEquiv S y).injective ?_
        exact ((pointStalkRingEquiv S y).apply_symm_apply _).trans
          (pointStalkRingEquiv_baseToPointStalk_apply S y a).symm }
  exact IsLocalization.isLocalization_of_algEquiv (underlyingPrime S y).asIdeal.primeCompl e

omit [IsLocalRing S.A] in
/-- Let `N` be a finite `A`-module whose sheaf on `U` is the first term `F_0` of a locally free
coherent module on the formal completion of `U` along `V(J)`, `J = S.I`. Near each point of `U`,
`N` is a direct sum of copies of `A/J`. -/
theorem exists_factorization_of_iso (hF : IsFiniteLocallyFreeAdic _ F) (N : ModuleCat.{u} S.A)
    [Module.Finite S.A N]
    (e : F.obj.obj (op 0) ≅ (complementTilde S.A S.a N : S.U.toScheme.Modules))
    (y : S.U.toScheme) :
    ∃ s ∉ (underlyingPrime S y).asIdeal, ∃ (r : ℕ) (u : N →ₗ[S.A] (Fin r → S.A ⧸ S.I))
      (v : (Fin r → S.A ⧸ S.I) →ₗ[S.A] N), v ∘ₗ u = s • LinearMap.id := by
  let P := (underlyingPrime S y).asIdeal
  let O := S.U.toScheme.presheaf.stalk y
  let : Algebra S.A O := (baseToPointStalk S y).toAlgebra
  have hloc : IsLocalization P.primeCompl O := isLocalization_baseToPointStalk S y
  obtain ⟨r, ⟨ψ⟩⟩ := hasFiniteFreeStalks_of_isFiniteLocallyFreeAdic S F hF 0 y
  obtain ⟨σ, hσ⟩ := exists_addEquiv_modulesStalk_complementTilde S N y
  let μ := ((Stacks.ModuleSkyscraper.modulesStalkFunctor S.U.toScheme y).mapIso e).toLinearEquiv
  -- the localization `A/J → 𝒪_y/J𝒪_y`
  let K : Ideal O := Submodule.localized' O P.primeCompl (Algebra.linearMap S.A O) S.I
  let g : (S.A ⧸ S.I) →ₗ[S.A] O ⧸ K :=
    Submodule.toLocalizedQuotient' O P.primeCompl (Algebra.linearMap S.A O) S.I
  have hg : IsLocalizedModule P.primeCompl g := inferInstance
  let f' : (Fin r → S.A ⧸ S.I) →ₗ[S.A] (Fin r → O ⧸ K) :=
    LinearMap.pi fun i ↦ g ∘ₗ LinearMap.proj i
  have hf' : IsLocalizedModule P.primeCompl f' := inferInstance
  have hK : IdealSheafData.stalk (idealOnOpen S) y ^ (0 + 1) = K := by
    rw [zero_add, pow_one, stalk_idealOnOpen_eq_map]
    exact (Ideal.localized'_eq_map O P.primeCompl S.I).symm
  let q : (Fin r → O ⧸ IdealSheafData.stalk (idealOnOpen S) y ^ (0 + 1)) ≃ₗ[O] (Fin r → O ⧸ K) :=
    LinearEquiv.piCongrRight fun _ ↦ Submodule.quotEquivOfEq _ _ hK
  let ε := (μ.symm.trans (ψ.trans q))
  have hε : ∀ (a : S.A) (x), ε (algebraMap S.A O a • x) = algebraMap S.A O a • ε x :=
    fun a x ↦ map_smul ε _ _
  let E : LocalizedModule P.primeCompl (N : Type u) ≃ₗ[S.A] (Fin r → O ⧸ K) :=
    { σ.symm.trans ε.toAddEquiv with
      map_smul' := fun a x ↦ by
        have h1 : σ.symm (a • x) = algebraMap S.A O a • σ.symm x := by
          refine σ.injective ?_
          rw [σ.apply_symm_apply, hσ, σ.apply_symm_apply]
          refine (algebraMap_smul (Localization.AtPrime P) a x).symm.trans ?_
          exact congrArg (· • x) (pointStalkRingEquiv_baseToPointStalk_apply S y a).symm
        change ε (σ.symm (a • x)) = a • ε (σ.symm x)
        rw [h1, hε, algebraMap_smul] }
  obtain ⟨s, hs, u, v, huv⟩ := exists_comp_eq_smul P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl (N : Type u)) f' E
  exact ⟨s, hs, r, u, v, huv⟩

end Sheaf

end SGA.SGA2.ExposeXII
