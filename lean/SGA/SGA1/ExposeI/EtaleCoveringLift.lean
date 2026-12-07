/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import SGA.SGA1.ExposeI.Infinitesimal

/-!
# SGA 1, Exposé I, 8.2: étale coverings lift near a point

Let `Y₀` be a subscheme of `Y`, `X₀` an étale covering of `Y₀`, and `y` a point of `Y₀` whose
residue field is infinite. Then there are an open neighbourhood `U` of `y` in `Y` and an étale
covering `X` of `U` such that `X` and `X₀` agree over `U ∩ Y₀`.

The proof: near `y`, the covering `X₀` is given by a monic separable polynomial `F₀`
(`exists_notMem_forall_exists_algEquiv_adjoinRoot`). Lift `F₀` to a monic polynomial `F` over
`Y`. The points of `Y` over which `F` is not separable form a closed set, because the scheme of
zeros of `F` and `F'` is finite over `Y`. This closed set does not meet `Y₀`
(`exists_algebraMap_eq_one_and_separable_map`). Remove it.
-/

universe u

namespace SGA.SGA1.ExposeI

open AlgebraicGeometry CategoryTheory Algebra Polynomial TensorProduct IsLocalRing

section PowerBasis

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- A finite étale algebra over a local ring with infinite residue field has a basis of the form
`1, b, …, bⁿ⁻¹`. -/
theorem exists_powerBasis_of_etale_of_infinite [IsLocalRing A] [Infinite (ResidueField A)]
    [Module.Finite A B] [Algebra.Etale A B] : Nonempty (PowerBasis A B) := by
  obtain ⟨F, hFm, -, -, ⟨e⟩⟩ := exists_algEquiv_adjoinRoot_of_etale_of_infinite (A := A) (B := B)
  exact ⟨(AdjoinRoot.powerBasis' hFm).map e⟩

set_option backward.isDefEq.respectTransparency false in
/-- The neighbourhood form of `exists_algEquiv_adjoinRoot_of_etale_of_infinite` (I.7.5): let `B`
be a finite étale `A`-algebra and `p` a prime of `A` with infinite residue field. After inverting
one element `r ∉ p`, the algebra `B` has the form `A[t]/(F)` with `F` monic. -/
theorem exists_notMem_forall_exists_algEquiv_adjoinRoot [Module.Finite A B] [Algebra.Etale A B]
    (p : Ideal A) [p.IsPrime] [Infinite p.ResidueField] :
    ∃ r ∉ p, ∀ (A₁ B₁ : Type u) [CommRing A₁] [CommRing B₁] [Algebra A A₁] [Algebra B B₁]
      [Algebra A₁ B₁] [Algebra A B₁] [IsScalarTower A A₁ B₁] [IsScalarTower A B B₁]
      [IsLocalization.Away r A₁] [IsLocalization.Away (algebraMap A B r) B₁],
      ∃ F : A₁[X], F.Monic ∧ Nonempty (AdjoinRoot F ≃ₐ[A₁] B₁) := by
  let R := Localization.AtPrime p
  have : Infinite (ResidueField R) := ‹Infinite p.ResidueField›
  have : Module.FinitePresentation A B := 
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  obtain ⟨pb⟩ := exists_powerBasis_of_etale_of_infinite (A := R) (B := R ⊗[A] B)
  -- `s • ξ` comes from `b ∈ B`
  let g : B →ₗ[A] R ⊗[A] B := TensorProduct.mk A R B 1
  have : IsLocalizedModule p.primeCompl g :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl R _).mpr (TensorProduct.isBaseChange A B R)
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj p.primeCompl g pb.gen
  have hsu : IsUnit (algebraMap A R s) := IsLocalization.map_units R s
  have hgb (i : ℕ) : g (b ^ i) = (1 ⊗ₜ b) ^ i := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    rfl
  let bas : Module.Basis (Fin pb.dim) R (R ⊗[A] B) :=
    pb.basis.isUnitSMul (w := fun i ↦ algebraMap A R s ^ (i : ℕ)) fun i ↦ hsu.pow _
  have hbas (i : Fin pb.dim) : bas i = g (b ^ (i : ℕ)) := by
    rw [Module.Basis.isUnitSMul_apply, pb.basis_eq_pow, hgb]
    have h1 : (1 ⊗ₜ b : R ⊗[A] B) = algebraMap A R s • pb.gen := by
      rw [algebraMap_smul]
      exact hs.symm
    rw [h1, smul_pow]
  -- the map `(cᵢ) ↦ ∑ cᵢ bⁱ`
  let φ : (Fin pb.dim → A) →ₗ[A] B := Fintype.linearCombination A fun i ↦ b ^ (i : ℕ)
  let fM (T : Type u) [CommRing T] [Algebra A T] : (Fin pb.dim → A) →ₗ[A] (Fin pb.dim → T) :=
    .pi fun i ↦ Algebra.linearMap A T ∘ₗ .proj i
  have hφ : Function.Bijective (IsLocalizedModule.map p.primeCompl (fM R) g φ) := by
    have h : IsLocalizedModule.map p.primeCompl (fM R) g φ =
        bas.equivFun.symm.toLinearMap.restrictScalars A := by
      refine IsLocalizedModule.linearMap_ext p.primeCompl (fM R) g ?_
      rw [IsLocalizedModule.map_comp]
      refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
      have h1 : fM R (Pi.single i 1) = Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [fM]
        · simp [fM, hj]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
        LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, h1]
      rw [Module.Basis.equivFun_symm_apply]
      simp [φ, Fintype.linearCombination_apply, hbas, Pi.single_apply, ite_smul]
    rw [h]
    exact bas.equivFun.symm.bijective
  obtain ⟨r, hr, hrφ⟩ := Module.FinitePresentation.exists_notMem_bijective φ p (fM R) g hφ
  refine ⟨r, hr, fun A₁ B₁ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  let g₁ : B →ₗ[A] B₁ := (IsScalarTower.toAlgHom A B B₁).toLinearMap
  have : IsLocalizedModule (.powers r) g₁ := by
    have : IsLocalization (Algebra.algebraMapSubmonoid B (.powers r)) B₁ := by
      rw [Algebra.algebraMapSubmonoid_powers]
      infer_instance
    exact isLocalizedModule_iff_isLocalization.mpr this
  have hφ₁ : Function.Bijective (IsLocalizedModule.map (.powers r) (fM A₁) g₁ φ) :=
    (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective (fM A₁) g₁).mpr hrφ
  let φ₁ : (Fin pb.dim → A₁) →ₗ[A₁] B₁ :=
    (IsLocalizedModule.map (.powers r) (fM A₁) g₁ φ).extendScalarsOfIsLocalization (.powers r) A₁
  let bas₁ : Module.Basis (Fin pb.dim) A₁ B₁ :=
    .ofEquivFun (LinearEquiv.ofBijective φ₁ hφ₁).symm
  have hbas₁ (i : Fin pb.dim) : bas₁ i = algebraMap B B₁ b ^ (i : ℕ) := by
    have h1 : fM A₁ (Pi.single i 1) = Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [fM]
      · simp [fM, hj]
    have h2 : bas₁ i = φ₁ (Pi.single i 1) := by simp [bas₁]
    rw [h2, ← h1]
    change IsLocalizedModule.map (.powers r) (fM A₁) g₁ φ (fM A₁ (Pi.single i 1)) = _
    rw [IsLocalizedModule.map_apply]
    simp [φ, g₁, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  let pb₁ : PowerBasis A₁ B₁ := ⟨algebraMap B B₁ b, pb.dim, bas₁, hbas₁⟩
  exact ⟨minpoly A₁ pb₁.gen, minpoly.monic pb₁.isIntegral_gen,
    ⟨AdjoinRoot.equiv' _ pb₁ (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      (minpoly.aeval _ _)⟩⟩

end PowerBasis

section Separable

variable {A A₀ : Type u} [CommRing A] [CommRing A₀] [Algebra A A₀]

/-- Let `A ⟶ A₀` be surjective and `F` a monic polynomial over `A` whose image over `A₀` is
separable. Then there is an element `a` of `A` with image `1` in `A₀` such that `F` is separable
over `A[1/a]`. -/
theorem exists_algebraMap_eq_one_and_separable_map (hA : Function.Surjective (algebraMap A A₀))
    {F : A[X]} (hF : F.Monic) (hs : (F.map (algebraMap A A₀)).Separable) :
    ∃ a : A, algebraMap A A₀ a = 1 ∧ ∀ (T : Type u) [CommRing T] [Algebra A T],
      IsUnit (algebraMap A T a) → (F.map (algebraMap A T)).Separable := by
  set I := RingHom.ker (algebraMap A A₀)
  -- `M = A[t]/(F, F')`
  let J : Ideal (AdjoinRoot F) := Ideal.span {AdjoinRoot.mk F (derivative F)}
  have := hF.finite_adjoinRoot
  have hM : LinearMap.range (LinearMap.id (R := A) (M := AdjoinRoot F ⧸ J)) ≤
      I • (⊤ : Submodule A (AdjoinRoot F ⧸ J)) := by
    obtain ⟨u₀, v₀, huv⟩ := hs
    obtain ⟨u, rfl⟩ := Polynomial.map_surjective _ hA u₀
    obtain ⟨v, rfl⟩ := Polynomial.map_surjective _ hA v₀
    rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add] at huv
    have hw : u * F + v * derivative F - 1 ∈ I.map (C : A →+* A[X]) := by
      rw [Ideal.mem_map_C_iff]
      intro n
      rw [RingHom.mem_ker, ← Polynomial.coeff_map, Polynomial.map_sub, huv, Polynomial.map_one,
        sub_self, coeff_zero]
    have hone : (1 : AdjoinRoot F ⧸ J) ∈ I • (⊤ : Submodule A (AdjoinRoot F ⧸ J)) := by
      have h1 : (Ideal.Quotient.mk J).comp (AdjoinRoot.mk F) (u * F + v * derivative F - 1) =
          -1 := by
        have h2 : Ideal.Quotient.mk J (AdjoinRoot.mk F (derivative F)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        rw [RingHom.comp_apply, map_sub, map_add, map_mul, map_mul, AdjoinRoot.mk_self,
          map_sub, map_add, map_mul, map_mul, h2]
        simp
      have h3 : (Ideal.Quotient.mk J).comp (AdjoinRoot.mk F) (u * F + v * derivative F - 1) ∈
          I • (⊤ : Submodule A (AdjoinRoot F ⧸ J)) := by
        have h4 := Ideal.mem_map_of_mem ((Ideal.Quotient.mk J).comp (AdjoinRoot.mk F)) hw
        rw [Ideal.map_map] at h4
        have h5 : ((Ideal.Quotient.mk J).comp (AdjoinRoot.mk F)).comp C =
            algebraMap A (AdjoinRoot F ⧸ J) := rfl
        rw [h5] at h4
        rw [Ideal.smul_top_eq_map]
        exact h4
      rw [h1] at h3
      simpa using neg_mem h3
    rintro _ ⟨x, rfl⟩
    rw [Ideal.smul_top_eq_map] at hone ⊢
    have : (1 : AdjoinRoot F ⧸ J) ∈ I.map (algebraMap A (AdjoinRoot F ⧸ J)) := hone
    rw [(Ideal.eq_top_iff_one _).mpr this]
    trivial
  obtain ⟨P, hPm, -, hPc, hP0⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero _ _ I hM
  have hsum : algebraMap A (AdjoinRoot F ⧸ J) (P.eval 1) = 0 := by
    have h := congr($hP0 1)
    rw [← Module.End.one_eq_id, ← map_one (algebraMap A (Module.End A (AdjoinRoot F ⧸ J))),
      aeval_algebraMap_apply] at h
    simpa [Algebra.algebraMap_eq_smul_one] using h
  refine ⟨P.eval 1, ?_, fun T _ _ hT ↦ ?_⟩
  · rw [eval_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, map_add, map_sum]
    rw [Finset.sum_eq_zero, zero_add]
    · simp
    · intro k hk
      have h1 : P.coeff k ∈ I :=
        Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)) (hPc k)
      rw [one_pow, mul_one]
      exact h1
  · have h1 : AdjoinRoot.mk F (C (P.eval 1)) ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hsum
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h1
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective w
    rw [← map_mul, AdjoinRoot.mk_eq_mk] at hw
    obtain ⟨u, hu⟩ := hw
    have h2 : (u * F + v * derivative F).map (algebraMap A T) = C (algebraMap A T (P.eval 1)) := by
      rw [← Polynomial.map_C]
      congr 1
      linear_combination -hu
    obtain ⟨c, hc⟩ := hT
    refine ⟨C (↑c⁻¹ : T) * u.map (algebraMap A T), C (↑c⁻¹ : T) * v.map (algebraMap A T), ?_⟩
    rw [derivative_map]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul] at h2
    rw [mul_assoc, mul_assoc, ← mul_add, h2, ← hc, ← C_mul, Units.inv_mul, C_1]

end Separable

section Scheme

variable {Y Y₀ X₀ : Scheme.{u}}

/-- `f₀ : X₀ ⟶ Y₀` lifts to a finite étale scheme near `y`: there are an open immersion
`j : U ⟶ Y` whose image contains `i y`, a finite étale `X ⟶ U`, and an isomorphism of `X ×_Y Y₀`
and `X₀ ×_Y U` (both are called `Z`). -/
private def LiftsNear (i : Y₀ ⟶ Y) (f₀ : X₀ ⟶ Y₀) (y : Y₀) : Prop :=
  ∃ (U X Z : Scheme.{u}) (j : U ⟶ Y) (f : X ⟶ U) (b : Z ⟶ X) (c : Z ⟶ X₀),
    IsOpenImmersion j ∧ i y ∈ Set.range j ∧ IsFinite f ∧ Etale f ∧
      IsPullback c (b ≫ f) (f₀ ≫ i) j ∧ IsPullback b (c ≫ f₀) (f ≫ j) i

private lemma LiftsNear.of_isOpenImmersion {Y₁ Y₁₀ X₁₀ : Scheme.{u}} {i : Y₀ ⟶ Y} {f₀ : X₀ ⟶ Y₀}
    {j₁ : Y₁ ⟶ Y} [IsOpenImmersion j₁] {i₁ : Y₁₀ ⟶ Y₁} {f₁ : X₁₀ ⟶ Y₁₀} {k₀ : Y₁₀ ⟶ Y₀}
    {k : X₁₀ ⟶ X₀} (h₀ : IsPullback k₀ i₁ i j₁) (h : IsPullback k f₁ f₀ k₀) {y₁ : Y₁₀}
    (H : LiftsNear i₁ f₁ y₁) : LiftsNear i f₀ (k₀ y₁) := by
  obtain ⟨U, X, Z, j, f, b, c, _, ⟨x, hx⟩, hf, hf', h₁, h₂⟩ := H
  refine ⟨U, X, Z, j ≫ j₁, f, b, c ≫ k, inferInstance, ⟨x, ?_⟩, hf, hf', ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₀.w]
  · exact h₁.paste_horiz (h.paste_vert h₀)
  · have h₃ := h₂.paste_vert h₀.flip
    rw [Category.assoc, Category.assoc, ← h.w] at h₃
    rwa [Category.assoc]

/-- A morphism which factors through a monomorphism is its own base change along it. -/
private lemma isPullback_id_of_mono {A B C : Scheme.{u}} (l : A ⟶ B) (j : B ⟶ C) [Mono j] :
    IsPullback (𝟙 A) l (l ≫ j) j := by
  have h₀ : IsPullback (𝟙 A) l l (𝟙 B) := .of_horiz_isIso ⟨by simp⟩
  simpa using h₀.paste_vert (IsKernelPair.id_of_mono j)

/-- The case of an algebra `T₀ = R₀[t]/(F₀)`. -/
private lemma liftsNear_of_algEquiv_adjoinRoot {R R₀ T₀ : Type u} [CommRing R] [CommRing R₀]
    [CommRing T₀] [Algebra R R₀] [Algebra R₀ T₀] (hR : Function.Surjective (algebraMap R R₀))
    [Algebra.Etale R₀ T₀] (F₀ : R₀[X]) (hF₀ : F₀.Monic) (e : AdjoinRoot F₀ ≃ₐ[R₀] T₀)
    (y : Spec (.of R₀)) :
    LiftsNear (Spec.map (CommRingCat.ofHom (algebraMap R R₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ T₀))) y := by
  have : Algebra.Etale R₀ (AdjoinRoot F₀) := .of_equiv e.symm
  have hs : F₀.Separable := (etale_adjoinRoot_iff hF₀).mp this
  obtain ⟨F, hF, -, hFm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective (algebraMap R R₀) hR F₀) hF₀
  obtain ⟨a, ha, haF⟩ := exists_algebraMap_eq_one_and_separable_map hR hFm (hF ▸ hs)
  let T := Localization.Away a
  let F₁ : T[X] := F.map (algebraMap R T)
  have hF₁m : F₁.Monic := hFm.map _
  have hF₁s : F₁.Separable := haF T (IsLocalization.Away.algebraMap_isUnit a)
  have := etale_adjoinRoot_of_separable hF₁m hF₁s
  have := hF₁m.finite_adjoinRoot
  let π : T →+* R₀ := IsLocalization.Away.lift (g := algebraMap R R₀) a (by rw [ha]; exact isUnit_one)
  have hπ : π.comp (algebraMap R T) = algebraMap R R₀ := IsLocalization.Away.lift_comp a _
  algebraize [π]
  have hF₁ : F₁.map (algebraMap T R₀) = F₀ := by
    rw [Polynomial.map_map]
    exact (congrArg (F.map ·) hπ).trans hF
  let ε : R₀ ⊗[T] AdjoinRoot F₁ ≃ₐ[R₀] T₀ := (tensorAdjoinRootEquiv R₀ F₁).trans
    ((AdjoinRoot.algEquivOfEq R₀ _ _ hF₁).trans e)
  let β : AdjoinRoot F₁ →+* T₀ := (ε : R₀ ⊗[T] AdjoinRoot F₁ →+* T₀).comp
    Algebra.TensorProduct.includeRight.toRingHom
  have hpush : IsPushout (CommRingCat.ofHom (algebraMap T R₀))
      (CommRingCat.ofHom (algebraMap T (AdjoinRoot F₁)))
      (CommRingCat.ofHom (algebraMap R₀ T₀)) (CommRingCat.ofHom β) := by
    refine (CommRingCat.isPushout_tensorProduct T R₀ (AdjoinRoot F₁)).of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ε.toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · ext x
      exact ε.commutes x
    · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
      rfl
  have hpull := isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  let j : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization a
  let i' : Spec (.of R₀) ⟶ Spec (.of T) := Spec.map (CommRingCat.ofHom π)
  have hi : Spec.map (CommRingCat.ofHom (algebraMap R R₀)) = i' ≫ j := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hπ]
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap T (AdjoinRoot F₁)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have het : Etale (Spec.map (CommRingCat.ofHom (algebraMap T (AdjoinRoot F₁)))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  refine ⟨Spec (.of T), Spec (.of (AdjoinRoot F₁)), Spec (.of T₀), j,
    Spec.map (CommRingCat.ofHom (algebraMap T (AdjoinRoot F₁))),
    Spec.map (CommRingCat.ofHom β), 𝟙 _, inferInstance, ?_, hfin, het, ?_, ?_⟩
  · rw [hi]
    exact ⟨i' y, rfl⟩
  · rw [hi, ← hpull.w, ← Category.assoc]
    exact isPullback_id_of_mono _ j
  · rw [hi, Category.id_comp]
    simpa using hpull.flip.paste_vert (isPullback_id_of_mono i' j).flip

/-- The affine case: `R ⟶ R₀` is surjective and `T₀` is finite étale over `R₀`. -/
private lemma liftsNear_SpecMap {R R₀ T₀ : Type u} [CommRing R] [CommRing R₀] [CommRing T₀]
    [Algebra R R₀] [Algebra R₀ T₀] (hR : Function.Surjective (algebraMap R R₀))
    [Module.Finite R₀ T₀] [Algebra.Etale R₀ T₀] (y : PrimeSpectrum R₀)
    [Infinite y.asIdeal.ResidueField] :
    LiftsNear (Spec.map (CommRingCat.ofHom (algebraMap R R₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ T₀))) y := by
  obtain ⟨r, hr, H⟩ := exists_notMem_forall_exists_algEquiv_adjoinRoot (B := T₀) y.asIdeal
  obtain ⟨a, rfl⟩ := hR r
  let A := Localization.Away a
  let A₀ := Localization.Away (algebraMap R R₀ a)
  let B₀ := Localization.Away (algebraMap R₀ T₀ (algebraMap R R₀ a))
  let α : A →+* A₀ := IsLocalization.Away.map A A₀ (algebraMap R R₀) a
  let β : A₀ →+* B₀ := IsLocalization.Away.map A₀ B₀ (algebraMap R₀ T₀) (algebraMap R R₀ a)
  have hα : α.comp (algebraMap R A) = (algebraMap R₀ A₀).comp (algebraMap R R₀) :=
    IsLocalization.map_comp _
  have hβ : β.comp (algebraMap R₀ A₀) = (algebraMap T₀ B₀).comp (algebraMap R₀ T₀) :=
    IsLocalization.map_comp _
  algebraize [α, β]
  have : IsScalarTower R₀ A₀ B₀ := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq R₀ T₀ B₀]
    exact hβ.symm
  have hpow : IsLocalization ((Submonoid.powers a).map (algebraMap R R₀)) A₀ := by
    rw [Submonoid.map_powers]
    infer_instance
  have hpow' : IsLocalization
      ((Submonoid.powers (algebraMap R R₀ a)).map (algebraMap R₀ T₀)) B₀ := by
    rw [Submonoid.map_powers]
    infer_instance
  have hp₀ := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (algebraMap R R₀) α hα (.powers a))
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (algebraMap R₀ T₀) β hβ
      (.powers (algebraMap R R₀ a)))
  have hαs : Function.Surjective (algebraMap A A₀) :=
    IsLocalization.map_surjective_of_surjective (.powers a) A A₀ hR
  have hβe : Algebra.Etale A₀ B₀ := by
    have h1 : Etale (Spec.map (CommRingCat.ofHom (algebraMap R₀ T₀))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    have h2 : Etale (Spec.map (CommRingCat.ofHom β)) := MorphismProperty.of_isPullback hp h1
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h2)
  obtain ⟨F, hF, ⟨e⟩⟩ := H A₀ B₀
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    IsOpenImmersion.of_isLocalization a
  obtain ⟨y₁, rfl⟩ : y ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R₀ A₀))) := by
    change y ∈ Set.range (PrimeSpectrum.comap (algebraMap R₀ A₀))
    rw [PrimeSpectrum.localization_away_comap_range A₀ (algebraMap R R₀ a)]
    exact hr
  exact (liftsNear_of_algEquiv_adjoinRoot hαs F hF e y₁).of_isOpenImmersion hp₀ hp

private lemma infinite_residueField {Y₁ : Scheme.{u}} (k : Y₁ ⟶ Y₀) (y : Y₁)
    [Infinite (Y₀.residueField (k y))] : Infinite (Y₁.residueField y) :=
  .of_injective _ (k.residueFieldMap y).hom.injective

/-- The case of a closed immersion into an affine scheme. -/
private lemma liftsNear_of_isAffine [IsAffine Y] (i : Y₀ ⟶ Y) [IsClosedImmersion i]
    (f₀ : X₀ ⟶ Y₀) [IsFinite f₀] [Etale f₀] (y : Y₀) [Infinite (Y₀.residueField y)] :
    LiftsNear i f₀ y := by
  have : IsAffine Y₀ := isAffine_of_isAffineHom i
  have : IsAffine X₀ := isAffine_of_isAffineHom f₀
  have hR : Function.Surjective i.appTop.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  algebraize [i.appTop.hom, f₀.appTop.hom]
  have h₀ : IsPullback Y₀.isoSpec.inv (Spec.map i.appTop) i Y.isoSpec.inv :=
    .of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality i).symm⟩
  have h : IsPullback X₀.isoSpec.inv (Spec.map f₀.appTop) f₀ Y₀.isoSpec.inv :=
    .of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f₀).symm⟩
  have : Module.Finite Γ(Y₀, ⊤) Γ(X₀, ⊤) := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff _).mp (MorphismProperty.of_isPullback (P := @IsFinite) h ‹_›))
  have : Algebra.Etale Γ(Y₀, ⊤) Γ(X₀, ⊤) := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp ‹Etale f₀›)
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : PrimeSpectrum Γ(Y₀, ⊤), Y₀.isoSpec.inv y₁ = y :=
    Y₀.isoSpec.inv.surjective y
  have := infinite_residueField Y₀.isoSpec.inv y₁
  have : Infinite y₁.asIdeal.ResidueField :=
    .of_injective _ (Scheme.Spec.residueFieldIso _ y₁).commRingCatIsoToRingEquiv.injective
  exact (liftsNear_SpecMap (T₀ := Γ(X₀, ⊤)) hR y₁).of_isOpenImmersion h₀ h

/-- I.8.2: let `Y₀` be a subscheme of `Y`, `X₀` an étale covering of `Y₀`, and `y` a point of `Y₀`
with infinite residue field. Then there are an open neighbourhood `U` of `y` in `Y`, an étale
covering `X` of `U`, and an isomorphism of `X ×_Y Y₀` with the part of `X₀` over `U`. (SGA only
says "an analogous statement holds": the neighbourhood of `y` is implicit.) -/
theorem exists_isFinite_etale_lift_of_infinite (i : Y₀ ⟶ Y) [IsImmersion i] (f₀ : X₀ ⟶ Y₀)
    [IsFinite f₀] [Etale f₀] (y : Y₀) [Infinite (Y₀.residueField y)] :
    ∃ (U : Y.Opens) (X : Scheme.{u}) (f : X ⟶ U) (b : (f₀ ⁻¹ᵁ i ⁻¹ᵁ U).toScheme ⟶ X),
      i y ∈ U ∧ IsFinite f ∧ Etale f ∧ IsPullback b (f₀ ∣_ (i ⁻¹ᵁ U)) f (i ∣_ U) := by
  -- it is enough to lift near `y`
  suffices H : LiftsNear i f₀ y by
    obtain ⟨U, X, Z, j, f, b, c, _, hy, hf, hf', h₁, h₂⟩ := H
    have h₃ : IsPullback ((f₀ ⁻¹ᵁ i ⁻¹ᵁ j.opensRange).ι)
        (f₀ ∣_ (i ⁻¹ᵁ j.opensRange) ≫ i ∣_ j.opensRange) (f₀ ≫ i) j.opensRange.ι :=
      (isPullback_morphismRestrict f₀ _).flip.paste_vert (isPullback_morphismRestrict i _).flip
    have h₁' : IsPullback c (b ≫ f ≫ j.isoOpensRange.hom) (f₀ ≫ i) j.opensRange.ι := by
      refine h₁.of_iso (Iso.refl _) (Iso.refl _) j.isoOpensRange (Iso.refl _) (by simp) (by simp)
        (by simp) (by simp)
    let e : (f₀ ⁻¹ᵁ i ⁻¹ᵁ j.opensRange).toScheme ≅ Z := h₃.isoIsPullback _ _ h₁'
    have he₁ : e.hom ≫ c = (f₀ ⁻¹ᵁ i ⁻¹ᵁ j.opensRange).ι := h₃.isoIsPullback_hom_fst _ _ h₁'
    have he₂ : e.hom ≫ b ≫ f ≫ j.isoOpensRange.hom =
        f₀ ∣_ (i ⁻¹ᵁ j.opensRange) ≫ i ∣_ j.opensRange := h₃.isoIsPullback_hom_snd _ _ h₁'
    refine ⟨j.opensRange, X, f ≫ j.isoOpensRange.hom, e.hom ≫ b, hy, inferInstance,
      inferInstance, ?_⟩
    refine IsPullback.of_bot (h₃₁ := i) (v₂₁ := (i ⁻¹ᵁ j.opensRange).ι) (v₂₂ := j.opensRange.ι)
      ?_ ?_ (isPullback_morphismRestrict i j.opensRange)
    · refine h₂.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) ?_ (by simp)
        (by simp)
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, he₁,
        morphismRestrict_ι]
    · rw [Category.assoc, he₂]
  -- reduction to a closed immersion
  have hc : IsPullback (𝟙 Y₀) i.liftCoborder i i.coborderRange.ι := by
    have := isPullback_id_of_mono i.liftCoborder i.coborderRange.ι
    rwa [i.liftCoborder_ι] at this
  suffices H : LiftsNear i.liftCoborder f₀ y from
    H.of_isOpenImmersion (k := 𝟙 X₀) hc (.of_horiz_isIso ⟨by simp⟩)
  -- reduction to an affine scheme
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := i.liftCoborder y) (U := ⊤) trivial
  have : IsAffine V := hV
  have : Infinite ((i.liftCoborder ⁻¹ᵁ V).toScheme.residueField ⟨y, hyV⟩) :=
    @infinite_residueField _ _ (i.liftCoborder ⁻¹ᵁ V).ι ⟨y, hyV⟩ ‹Infinite (Y₀.residueField y)›
  exact (liftsNear_of_isAffine (i.liftCoborder ∣_ V) (f₀ ∣_ (i.liftCoborder ⁻¹ᵁ V))
    ⟨y, hyV⟩).of_isOpenImmersion (isPullback_morphismRestrict _ V).flip
      (isPullback_morphismRestrict _ _).flip

end Scheme

end SGA.SGA1.ExposeI
