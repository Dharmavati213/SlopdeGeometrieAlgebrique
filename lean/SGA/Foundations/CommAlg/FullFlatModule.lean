/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Support

/-!
# Finite modules with full support which are flat over a smaller ring

Let `B` be an `A`-algebra. `Module.FullFlat A B M` says that `M` is a finite `B`-module, flat over
`A`, whose support is all of `Spec B`. If `Spec B → Spec A` is surjective, such a module can often
replace the hypothesis that `B` is faithfully flat over `A`:

* `Module.FullFlat.baseChange`: the condition is stable under base change `A → A'`;
* `Module.FullFlat.exists_le_comap_eq`: going down holds for `A → B`;
* `Module.FullFlat.faithfullyFlat`: `M` is faithfully flat over `A`;
* `Module.FullFlat.finite_of_tensorProduct`, `Module.FullFlat.finitePresentation_of_tensorProduct`,
  `Module.FullFlat.finiteType_of_tensorProduct`: an `A`-module `N` is finite (of finite
  presentation) if `B ⊗ N` is, an `A`-algebra `C` is of finite type if `B ⊗ C` is.

## References

* EGA IV₂ 2.3–2.5 (remarks); SGA 1, VIII.4.10.
-/

open TensorProduct

namespace Module

/-- `M` is a finite `B`-module with support `Spec B`, and it is flat over `A`. -/
structure FullFlat (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] : Prop where
  finite : Module.Finite B M
  flat : Module.Flat A M
  support : Module.support B M = Set.univ

namespace FullFlat

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]
  [Module B M] [IsScalarTower A B M]

omit [IsScalarTower A B M] in
lemma nontrivial_residueField (h : FullFlat A B M) (q : PrimeSpectrum B) :
    Nontrivial (q.asIdeal.ResidueField ⊗[B] M) := by
  have := h.finite
  rw [← mem_support_iff_nontrivial_residueField_tensorProduct, h.support]
  trivial

omit [IsScalarTower A B M] in
/-- An element that kills `M` is in every prime ideal of `B`. -/
lemma mem_of_smul_eq_zero (h : FullFlat A B M) {s : B} (hs : ∀ m : M, s • m = 0)
    (q : PrimeSpectrum B) : s ∈ q.asIdeal := by
  have := h.support.ge (Set.mem_univ q)
  rw [mem_support_iff'] at this
  obtain ⟨m, hm⟩ := this
  by_contra hq
  exact hm s hq (hs m)

/-- An algebra `B` which is flat over `A` has such a module, namely `B`. -/
lemma of_flat [Module.Flat A B] : FullFlat A B B :=
  ⟨inferInstance, inferInstance, by
    rw [support_eq_zeroLocus, annihilator_eq_bot.2 inferInstance]
    exact PrimeSpectrum.zeroLocus_bot⟩

section BaseChange

variable (A' : Type*) [CommRing A'] [Algebra A A'] (B' : Type*) [CommRing B'] [Algebra A' B']
  [Algebra B B'] [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [Algebra.IsPushout A A' B B']

omit [IsScalarTower A B M] [Algebra A B'] [IsScalarTower A B B'] in
lemma support_baseChange (h : FullFlat A B M) : Module.support B' (B' ⊗[B] M) = Set.univ := by
  have := h.finite
  rw [Set.eq_univ_iff_forall]
  intro q'
  rw [mem_support_iff_nontrivial_residueField_tensorProduct]
  let q : PrimeSpectrum B := PrimeSpectrum.comap (algebraMap B B') q'
  have hq := h.nontrivial_residueField q
  let K := q.asIdeal.ResidueField
  let K' := q'.asIdeal.ResidueField
  let _ : Algebra K K' := (Ideal.ResidueField.map q.asIdeal q'.asIdeal (algebraMap B B')
    rfl).toAlgebra
  have : IsScalarTower B K K' := .of_algebraMap_eq fun b ↦ by
    rw [RingHom.algebraMap_toAlgebra]
    exact (Ideal.ResidueField.map_algebraMap _ _ _ _ b).symm
  let e : K' ⊗[B'] (B' ⊗[B] M) ≃ₗ[K'] K' ⊗[K] (K ⊗[B] M) :=
    AlgebraTensorModule.cancelBaseChange B B' K' K' M ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange B K K' K' M).symm
  have : Nontrivial (K' ⊗[K] (K ⊗[B] M)) := inferInstance
  exact e.toEquiv.nontrivial

/-- The condition is stable under base change. -/
theorem baseChange (h : FullFlat A B M) : FullFlat A' B' (B' ⊗[B] M) where
  finite := have := h.finite; inferInstance
  flat := by
    have := h.flat
    exact Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange A A' B B' M)
  support := h.support_baseChange B'

end BaseChange

section Pi

variable {ι : Type*} [Finite ι] {B : ι → Type*} {M : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)] [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [∀ i, Module (B i) (M i)]

/-- The condition is stable under finite products. -/
theorem pi (h : ∀ i, FullFlat A (B i) (M i)) : FullFlat A (∀ i, B i) (∀ i, M i) where
  finite := by
    let _ (i : ι) : Module (∀ i, B i) (M i) := Module.compHom _ (Pi.evalRingHom B i)
    have (i : ι) : Module.Finite (∀ i, B i) (M i) := by
      have := (h i).finite
      let φ : (∀ i, B i) →+* B i := Pi.evalRingHom B i
      obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := B i) (M := M i)
      refine ⟨⟨(Set.finite_range s).toFinset, ?_⟩⟩
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span (B i) (Set.range s) := hs ▸ Submodule.mem_top
      classical
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (by simpa using hx)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
      | smul b x _ hx =>
        have e : b • x = (Pi.single i b : ∀ i, B i) • x := by
          change b • x = (Pi.single i b : ∀ i, B i) i • x
          rw [Pi.single_eq_same]
        rw [e]
        exact Submodule.smul_mem _ _ (hx trivial)
    exact Module.Finite.pi
  flat := by
    have (i : ι) : Module.Flat A (M i) := (h i).flat
    classical
    have := Fintype.ofFinite ι
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι M).symm
  support := by
    rw [Set.eq_univ_iff_forall]
    intro q
    obtain ⟨⟨i, p⟩, rfl⟩ := (PrimeSpectrum.sigmaToPi_bijective B).2 q
    have hp := (h i).support.ge (Set.mem_univ p)
    rw [mem_support_iff'] at hp ⊢
    obtain ⟨m, hm⟩ := hp
    classical
    refine ⟨Pi.single i m, fun r hr hrm ↦ hm (r i) hr ?_⟩
    have := congrFun hrm i
    rwa [Pi.smul_apply', Pi.single_eq_same] at this

end Pi

section Descent

/-- Going down, over a domain: every prime of `B` contains a prime over `0`. -/
lemma exists_le_comap_eq_bot [IsDomain A] (h : FullFlat A B M) (q : PrimeSpectrum B) :
    ∃ q₁ ≤ q, q₁.asIdeal.comap (algebraMap A B) = ⊥ := by
  have := h.flat
  have hle : Module.annihilator B M ≤ q.asIdeal := fun s hs ↦
    h.mem_of_smul_eq_zero (fun m ↦ mem_annihilator.mp hs m) q
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨⟨p, hp.1.1⟩, hpq, ?_⟩
  rw [eq_bot_iff]
  intro a ha
  by_contra ha0
  rw [Ideal.mem_bot] at ha0
  refine IsSMulRegular.notMem_of_mem_minimalPrimes (x := algebraMap A B a) (M := M) ?_ hp ha
  have hreg : IsSMulRegular M a := by
    have h₁ : Function.Injective (LinearMap.lsmul A A a) :=
      (injective_iff_map_eq_zero _).2 fun x hx ↦ (mul_eq_zero.1 hx).resolve_left ha0
    have h₂ := Module.Flat.lTensor_preserves_injective_linearMap (M := M) _ h₁
    have e : (fun m : M ↦ a • m) =
        TensorProduct.rid A M ∘ LinearMap.lTensor M (LinearMap.lsmul A A a) ∘
          (TensorProduct.rid A M).symm := by
      funext m
      simp
    change Function.Injective fun m : M ↦ a • m
    rw [e]
    exact (TensorProduct.rid A M).injective.comp (h₂.comp (TensorProduct.rid A M).symm.injective)
  exact fun x y hxy ↦ hreg (by simpa only [algebraMap_smul] using hxy)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Going down. -/
theorem exists_le_comap_eq (h : FullFlat A B M) (q : PrimeSpectrum B) (p : PrimeSpectrum A)
    (hp : p ≤ PrimeSpectrum.comap (algebraMap A B) q) :
    ∃ q₁ ≤ q, PrimeSpectrum.comap (algebraMap A B) q₁ = p := by
  let A' := A ⧸ p.asIdeal
  let B' := A' ⊗[A] B
  let α : A' →ₐ[A] B ⧸ q.asIdeal := Ideal.Quotient.liftₐ p.asIdeal (Algebra.ofId A _) fun a ha ↦ by
    change algebraMap A (B ⧸ q.asIdeal) a = 0
    rw [IsScalarTower.algebraMap_apply A B (B ⧸ q.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hp ha)
  let π : B' →ₐ[A] B ⧸ q.asIdeal :=
    Algebra.TensorProduct.lift α (Ideal.Quotient.mkₐ A q.asIdeal) fun _ _ ↦ Commute.all _ _
  let q' : PrimeSpectrum B' := ⟨RingHom.ker π, RingHom.ker_isPrime _⟩
  have hq' : PrimeSpectrum.comap (algebraMap B B') q' = q := by
    ext b
    change π (1 ⊗ₜ b) = 0 ↔ _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨q₁, hq₁, h₁⟩ := (h.baseChange A' B').exists_le_comap_eq_bot q'
  refine ⟨PrimeSpectrum.comap (algebraMap B B') q₁, ?_, ?_⟩
  · rw [← hq']
    exact Ideal.comap_mono hq₁
  · refine PrimeSpectrum.ext ?_
    have e : (q₁.asIdeal.comap (algebraMap B B')).comap (algebraMap A B) =
        (q₁.asIdeal.comap (algebraMap A' B')).comap (algebraMap A A') := by
      rw [Ideal.comap_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
        ← IsScalarTower.algebraMap_eq]
    refine e.trans ?_
    rw [h₁]
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem

/-- If `Spec B → Spec A` is surjective, `M` is faithfully flat over `A`. -/
theorem faithfullyFlat (h : FullFlat A B M)
    (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap A B))) :
    Module.FaithfullyFlat A M := by
  have := h.flat
  have := h.finite
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI htop ↦ ?_⟩
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨q, hq⟩ := hs ⟨m, hm.isPrime⟩
  have hle : I.map (algebraMap A B) ≤ q.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    exact hIm.trans (congrArg PrimeSpectrum.asIdeal hq).ge
  have h' : (⊤ : Submodule B M) ≤ q.asIdeal • (⊤ : Submodule B M) := by
    intro x _
    have hx : x ∈ I • (⊤ : Submodule A M) := by
      rw [htop]
      exact Submodule.mem_top
    refine Submodule.smul_induction_on hx (fun a ha n _ ↦ ?_) fun x y hx hy ↦ add_mem hx hy
    rw [← algebraMap_smul B a n]
    exact Submodule.smul_mem_smul (hle (Ideal.mem_map_of_mem _ ha)) Submodule.mem_top
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    q.asIdeal (⊤ : Submodule B M) Module.Finite.fg_top h'
  have hrq := h.mem_of_smul_eq_zero (fun x ↦ hr0 x Submodule.mem_top) q
  refine q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := q.asIdeal.sub_mem hrq hr
  rwa [sub_sub_cancel] at this

variable (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)))
  {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']

include hs

/-- A linear map which becomes surjective over `B` is surjective. -/
theorem surjective_of_lTensor (h : FullFlat A B M) {f : N →ₗ[A] N'}
    (hf : Function.Surjective (AlgebraTensorModule.lTensor B B f)) : Function.Surjective f := by
  have := h.faithfullyFlat hs
  rw [← Module.FaithfullyFlat.lTensor_surjective_iff_surjective A M]
  have h₁ : Function.Surjective (LinearMap.lTensor M (AlgebraTensorModule.lTensor B B f)) :=
    LinearMap.lTensor_surjective M hf
  have e : (LinearMap.lTensor M f : M ⊗[A] N → M ⊗[A] N') ∘
      AlgebraTensorModule.cancelBaseChange A B B M N =
      AlgebraTensorModule.cancelBaseChange A B B M N' ∘
        LinearMap.lTensor M (AlgebraTensorModule.lTensor B B f) := by
    funext x
    change (AlgebraTensorModule.lTensor B M f ∘ₗ
        (AlgebraTensorModule.cancelBaseChange A B B M N).toLinearMap) x =
      ((AlgebraTensorModule.cancelBaseChange A B B M N').toLinearMap ∘ₗ
        LinearMap.lTensor M (AlgebraTensorModule.lTensor B B f)) x
    congr 1
    ext m n
    simp
  have h₂ : Function.Surjective ((LinearMap.lTensor M f : M ⊗[A] N → M ⊗[A] N') ∘
      AlgebraTensorModule.cancelBaseChange A B B M N) := by
    rw [e]
    exact (AlgebraTensorModule.cancelBaseChange A B B M N').surjective.comp h₁
  exact h₂.of_comp

/-- A linear map which becomes bijective over `B` is bijective. -/
theorem bijective_of_lTensor (h : FullFlat A B M) {f : N →ₗ[A] N'}
    (hf : Function.Bijective (AlgebraTensorModule.lTensor B B f)) : Function.Bijective f := by
  have := h.faithfullyFlat hs
  refine ⟨?_, h.surjective_of_lTensor hs hf.2⟩
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective A M]
  let E := LinearEquiv.ofBijective _ hf
  let e : M ⊗[A] N ≃ₗ[B] M ⊗[A] N' :=
    (AlgebraTensorModule.cancelBaseChange A B B M N).symm ≪≫ₗ LinearEquiv.lTensor M E ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange A B B M N'
  have he : e.toLinearMap = AlgebraTensorModule.lTensor B M f := by
    ext m n
    simp [e, E]
  have : (LinearMap.lTensor M f : M ⊗[A] N → M ⊗[A] N') = e := by
    funext x
    exact congr($he.symm x)
  rw [this]
  exact e.injective

/-- If `B ⊗ N` is a finite `B`-module, `N` is a finite `A`-module. -/
theorem finite_of_tensorProduct (h : FullFlat A B M) [Module.Finite B (B ⊗[A] N)] :
    Module.Finite A N := by
  obtain ⟨n, s, hs'⟩ := Module.Finite.exists_fin (R := B) (M := B ⊗[A] N)
  choose k t m hm using fun i : Fin n ↦ TensorProduct.exists_sum_tmul_eq (s i)
  let f₀ : ((Σ i, Fin (k i)) → A) →ₗ[A] N := (Pi.basisFun A _).constr A fun ⟨i, j⟩ ↦ m i j
  refine Module.Finite.of_surjective f₀ (h.surjective_of_lTensor hs ?_)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hs', Submodule.span_le, Set.range_subset_iff]
  intro i
  use ∑ (j : Fin (k i)), t i j ⊗ₜ Pi.basisFun A _ ⟨i, j⟩
  simp [f₀, -Pi.basisFun_equivFun, -Pi.basisFun_apply, hm i]

/-- If `B ⊗ N` is a `B`-module of finite presentation, `N` is an `A`-module of finite
presentation. -/
theorem finitePresentation_of_tensorProduct (h : FullFlat A B M)
    [Module.FinitePresentation B (B ⊗[A] N)] : Module.FinitePresentation A N := by
  have : Module.Finite A N := h.finite_of_tensorProduct hs
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A N
  let K := LinearMap.ker π
  let πB := AlgebraTensorModule.lTensor B B π
  have hπB : Function.Surjective πB := LinearMap.lTensor_surjective B hπ
  obtain ⟨S, hS⟩ := Module.FinitePresentation.fg_ker πB hπB
  have hex : Function.Exact (LinearMap.lTensor B K.subtype) (LinearMap.lTensor B π) :=
    lTensor_exact B (LinearMap.exact_subtype_ker_map π) hπ
  -- the finitely many elements of `K` that occur in generators of the kernel over `B`
  have hS' (x : S) : ∃ y : B ⊗[A] K, LinearMap.lTensor B K.subtype y = x.1 :=
    (hex x.1).1 (by
      have : x.1 ∈ LinearMap.ker πB := hS ▸ Submodule.subset_span x.2
      exact this)
  choose y hy using hS'
  choose k t m hm using fun x : S ↦ TensorProduct.exists_sum_tmul_eq (y x)
  let g : (Σ x, Fin (k x)) → (Fin n → A) := fun i ↦ (m i.1 i.2 : Fin n → A)
  let K₀ : Submodule A (Fin n → A) := Submodule.span A (Set.range g)
  have hK₀ : K₀ ≤ K := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (m i.1 i.2).2)
  let ρ : ((Fin n → A) ⧸ K₀) →ₗ[A] N := K₀.liftQ π hK₀
  have hρ : Function.Bijective ρ := by
    refine h.bijective_of_lTensor hs ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective B K₀.mkQ_surjective z
      have hw : w ∈ LinearMap.ker πB := by
        change LinearMap.lTensor B ρ (LinearMap.lTensor B K₀.mkQ w) = 0 at hz
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp] at hz
        exact hz
      rw [← hS] at hw
      change AlgebraTensorModule.lTensor B B K₀.mkQ w = 0
      have hle : Submodule.span B (S : Set (B ⊗[A] (Fin n → A))) ≤
          LinearMap.ker (AlgebraTensorModule.lTensor B B K₀.mkQ) := by
        rw [Submodule.span_le]
        intro x hx
        change LinearMap.lTensor B K₀.mkQ ((⟨x, hx⟩ : S) : B ⊗[A] (Fin n → A)) = 0
        rw [← hy ⟨x, hx⟩, hm ⟨x, hx⟩, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [LinearMap.lTensor_tmul]
        have : (K₀.mkQ ∘ₗ K.subtype) (m ⟨x, hx⟩ j) = 0 := by
          change K₀.mkQ (g ⟨⟨x, hx⟩, j⟩) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span ⟨_, rfl⟩
        rw [this, tmul_zero]
      exact hle hw
    · refine LinearMap.lTensor_surjective B fun x ↦ ?_
      obtain ⟨v, rfl⟩ := hπ x
      exact ⟨K₀.mkQ v, rfl⟩
  have : Module.FinitePresentation A ((Fin n → A) ⧸ K₀) :=
    Module.finitePresentation_of_surjective K₀.mkQ K₀.mkQ_surjective (by
      rw [Submodule.ker_mkQ]
      exact Submodule.fg_span (Set.finite_range g))
  exact Module.FinitePresentation.of_equiv (LinearEquiv.ofBijective ρ hρ)

omit N N' in
/-- If `B ⊗ C` is a `B`-algebra of finite type, `C` is an `A`-algebra of finite type. -/
theorem finiteType_of_tensorProduct (h : FullFlat A B M) {C : Type*} [CommRing C] [Algebra A C]
    [Algebra.FiniteType B (B ⊗[A] C)] : Algebra.FiniteType A C := by
  obtain ⟨s, hs'⟩ := Algebra.FiniteType.out (R := B) (A := B ⊗[A] C)
  choose k t m hm using fun x : s ↦ TensorProduct.exists_sum_tmul_eq x.1
  let f : MvPolynomial (Σ x : s, Fin (k x)) A →ₐ[A] C := MvPolynomial.aeval (fun ⟨x, i⟩ ↦ m x i)
  apply Algebra.FiniteType.of_surjective f
  have hf : Function.Surjective (Algebra.TensorProduct.map (.id B B) f) := by
    rw [← AlgHom.range_eq_top, _root_.eq_top_iff, ← hs', Algebra.adjoin_le_iff]
    intro x hx
    let i : s := ⟨x, hx⟩
    use ∑ (j : Fin (k i)), t i j ⊗ₜ MvPolynomial.X ⟨i, j⟩
    simp [f, ← hm, i]
  exact h.surjective_of_lTensor hs (f := f.toLinearMap) hf

end Descent

end FullFlat

end Module
