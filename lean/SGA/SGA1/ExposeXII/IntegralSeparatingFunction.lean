/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalPointCount
import SGA.SGA1.ExposeXII.RiemannHigherNormal

/-!
# Integral functions that separate a fibre of a finite covering

Let `A₁` be an algebra of finite type over `ℂ`, `r ∈ A₁`, and `E` a finite covering of the points of `A₁[1/r]`. By the Riemann existence
theorem (XII.5.1) `E` is algebraic. So there is a continuous function `t` on `E` that takes different values at the points of a given fibre
and is a root of two polynomials over `A₁` (`exists_integral_function`). The first polynomial is monic. The second one is separable at the
given point, and its degree does not drop there.
-/

noncomputable section

open CategoryTheory Topology Set Polynomial

namespace SGA.SGA1.ExposeXII

namespace Points

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Algebra A S] [IsScalarTower ℂ A S] [Module.Finite A S]
  [Algebra.Etale A S]

/-- A function on a finite étale covering that separates a fibre is a root of a polynomial that is separable at the point below. -/
theorem exists_polynomial_simpleRoot (x₀ : Points ℂ A) (s : S)
    (hs : Set.InjOn (fun ψ : Points ℂ S ↦ ψ s) (proj A S ⁻¹' {x₀})) :
    ∃ R : A[X], aeval s R = 0 ∧ (R.map (x₀ : A →ₐ[ℂ] ℂ).toRingHom).Monic ∧ (R.map (x₀ : A →ₐ[ℂ] ℂ).toRingHom).Separable ∧
      (R.map (x₀ : A →ₐ[ℂ] ℂ).toRingHom).natDegree = R.natDegree := by
  classical
  have hfin : (proj A S ⁻¹' {x₀} : Set (Points ℂ S)).Finite := finite_proj_preimage x₀
  let Φ := {ψ : Points ℂ S // proj A S ψ = x₀}
  have : Fintype Φ := hfin.fintype
  have hSft : Algebra.FiniteType ℂ S := .trans (S := A) inferInstance inferInstance
  let k := Fintype.card Φ
  let 𝔪 : Ideal A := ker x₀
  have h𝔪 : 𝔪.IsMaximal := inferInstance
  have hx₀ (a : A) : a ∈ 𝔪 ↔ x₀ a = 0 := Iff.rfl
  let N : Submodule A S := Submodule.span A (Set.range fun i : Fin k ↦ s ^ (i : ℕ))
  have hinj : Set.InjOn (fun ψ : Φ ↦ ψ.1 s) (Finset.univ : Finset Φ) := fun a _ b _ h ↦ Subtype.ext (hs a.2 b.2 h)
  -- an element that vanishes on the fibre lies in `𝔪 S`
  have hrad : (𝔪.map (algebraMap A S)).IsRadical := by
    let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let _ : Algebra (A ⧸ 𝔪) (S ⧸ 𝔪.map (algebraMap A S)) := inferInstance
    have h1 : Algebra.FormallyUnramified A (S ⧸ 𝔪.map (algebraMap A S)) := inferInstance
    have h2 : Algebra.FormallyUnramified (A ⧸ 𝔪) (S ⧸ 𝔪.map (algebraMap A S)) := .of_restrictScalars A _ _
    have h3 : Algebra.EssFiniteType (A ⧸ 𝔪) (S ⧸ 𝔪.map (algebraMap A S)) := inferInstance
    have h4 := Algebra.FormallyUnramified.isReduced_of_field (A ⧸ 𝔪) (S ⧸ 𝔪.map (algebraMap A S))
    exact (Ideal.isRadical_iff_quotient_reduced _).mpr h4
  have hvan (y : S) (hy : ∀ ψ : Φ, ψ.1 y = 0) : y ∈ 𝔪.map (algebraMap A S) := by
    have hJ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℂ)
    rw [← (isJacobsonRing_iff.mp hJ) _ hrad, Ideal.jacobson, Submodule.mem_sInf]
    rintro J ⟨hJ1, hJ2⟩
    obtain ⟨ψ, hψ⟩ := exists_ker_eq (K := ℂ) J
    have h1 : proj A S ψ = x₀ := by
      refine eq_of_ker_eq ((h𝔪.eq_of_le (Ideal.IsPrime.ne_top inferInstance) fun a ha ↦ ?_).symm)
      rw [ker_proj, hψ]
      exact hJ1 (Ideal.mem_map_of_mem _ ha)
    rw [← hψ]
    exact hy ⟨ψ, h1⟩
  have hsup : (⊤ : Submodule A S) ≤ N ⊔ 𝔪 • (⊤ : Submodule A S) := by
    intro y _
    let g : ℂ[X] := Lagrange.interpolate Finset.univ (fun ψ : Φ ↦ ψ.1 s) (fun ψ ↦ ψ.1 y)
    have hg : g.degree < k := Lagrange.degree_interpolate_lt _ hinj
    have hgv (ψ : Φ) : g.eval (ψ.1 s) = ψ.1 y := Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ ψ)
    have h1 : aeval s g ∈ N := by
      by_cases h0 : g = 0
      · rw [h0, map_zero]
        exact N.zero_mem
      rw [aeval_eq_sum_range' (n := k) ((natDegree_lt_iff_degree_lt h0).mpr hg)]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [← IsScalarTower.algebraMap_smul A (g.coeff i) (s ^ i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
    have h2 : y - aeval s g ∈ 𝔪.map (algebraMap A S) := hvan _ fun ψ ↦ by
      have h3 : ψ.1 (aeval s g) = g.eval (ψ.1 s) := by
        have h4 := aeval_algHom_apply (ψ.1 : S →ₐ[ℂ] ℂ) s g
        rw [coe_aeval_eq_eval] at h4
        exact h4.symm
      rw [map_sub, h3, hgv, sub_self]
    have h3 : y - aeval s g ∈ 𝔪 • (⊤ : Submodule A S) := by
      rw [Ideal.smul_top_eq_map]
      exact h2
    have h4 := Submodule.add_mem_sup h1 h3
    rwa [add_sub_cancel] at h4
  obtain ⟨h, hh1, hh2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := 𝔪) (N := N) (N' := ⊤)
    Module.Finite.fg_top le_top (by simpa using hsup)
  have hh : x₀ h = 1 := by
    have h1 : x₀ (h - 1) = 0 := hh1
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact h1
  have hmem : h • s ^ k ∈ N := hh2 (Submodule.smul_mem_pointwise_smul _ h ⊤ trivial)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hmem
  let R : A[X] := C h * Polynomial.X ^ k - ∑ i : Fin k, C (a i) * Polynomial.X ^ (i : ℕ)
  have hR : aeval s R = 0 := by
    simp only [R, map_sub, map_mul, aeval_C, map_pow, aeval_X, map_sum, ← Algebra.smul_def, ha, sub_self]
  let ρ : A →+* ℂ := (x₀ : A →ₐ[ℂ] ℂ).toRingHom
  let R₀ : ℂ[X] := R.map ρ
  have hR₀ : R₀ = Polynomial.X ^ k - ∑ i : Fin k, C (ρ (a i)) * Polynomial.X ^ (i : ℕ) := by
    have h1 : ρ h = 1 := hh
    simp only [R₀, R, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Polynomial.map_sum, h1, map_one, one_mul]
  have hsumdeg : (∑ i : Fin k, C (ρ (a i)) * Polynomial.X ^ (i : ℕ)).degree < (k : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ ↦ ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
  have hmonic : R₀.Monic := by
    rw [hR₀]
    exact monic_X_pow_sub (by simpa using hsumdeg)
  have hdeg : R₀.natDegree = k := by
    rw [hR₀]
    exact natDegree_eq_of_degree_eq_some (by rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
  have hroot (φ : Φ) : R₀.IsRoot (φ.1 s) := by
    have h1 : φ.1 (aeval s R) = 0 := by rw [hR, map_zero]
    have h2 : φ.1 (aeval s R) = R.eval₂ ρ (φ.1 s) := by
      rw [aeval_def]
      have h3 := hom_eval₂ R (algebraMap A S) (φ.1 : S →ₐ[ℂ] ℂ).toRingHom s
      refine h3.trans ?_
      congr 1
      have h4 := φ.2
      change (φ.1 : S →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A S) = ρ
      ext b
      exact congrArg (fun z : Points ℂ A ↦ z b) h4
    rw [IsRoot.def, Polynomial.eval_map, ← h2, h1]
  have hprod : R₀ = ∏ φ : Φ, (Polynomial.X - C (φ.1 s)) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (p := ∏ φ : Φ, (Polynomial.X - C (φ.1 s))) (q := R₀)
      (monic_prod_of_monic _ _ fun φ _ ↦ monic_X_sub_C _) hmonic ?_ ?_)
    · refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun φ _ ↦ dvd_iff_isRoot.mpr (hroot φ)
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun h ↦ hab (hinj (Finset.mem_coe.mpr (Finset.mem_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) h)).isUnit
    · rw [hdeg, natDegree_finsetProd_X_sub_C_eq_card]
      rfl
  have hsep : R₀.Separable := by
    rw [hprod]
    exact separable_prod_X_sub_C_iff.mpr fun a b h ↦ hinj (Finset.mem_coe.mpr (Finset.mem_univ _))
      (Finset.mem_coe.mpr (Finset.mem_univ _)) h
  refine ⟨R, hR, hmonic, hsep, le_antisymm natDegree_map_le ?_⟩
  change R.natDegree ≤ R₀.natDegree
  rw [hdeg]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans i.2.le

end Points

/-- **Integral functions that separate a fibre.** On a finite covering of the points of `A₁[1/r]` there is a continuous function that
separates a given fibre, is a root of a monic polynomial over `A₁`, and is a root of a polynomial over `A₁` that is separable at the given point. -/
theorem exists_integral_function {A₁ : Type} [CommRing A₁] [Algebra ℂ A₁] [Algebra.FiniteType ℂ A₁] (r : A₁)
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r)))) (x₀ : Points ℂ (Localization.Away r)) :
    ∃ (t : E.obj.left → ℂ) (R₀ R₁ : A₁[X]), Continuous t ∧ R₀.Monic ∧
      (∀ c, R₀.eval₂ ((E.obj.hom c : Localization.Away r →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A₁ _)) (t c) = 0) ∧
      (∀ c, R₁.eval₂ ((E.obj.hom c : Localization.Away r →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A₁ _)) (t c) = 0) ∧
      (R₁.map ((x₀ : Localization.Away r →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A₁ _))).Separable ∧
      (R₁.map ((x₀ : Localization.Away r →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A₁ _))).natDegree = R₁.natDegree ∧
      Set.InjOn t (E.obj.hom ⁻¹' {x₀}) := by
  let A := Localization.Away r
  have hAft : Algebra.FiniteType ℂ A := .trans (S := A₁) inferInstance inferInstance
  have heq : (pointsFunctor ℂ A).IsEquivalence := riemannExistenceStatement A
  obtain ⟨⟨S⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (pointsFunctor ℂ A) E
  let _ : Algebra ℂ S := algebraOfFiniteEtale ℂ A S
  have : IsScalarTower ℂ A S := isScalarTower_of_finiteEtale ℂ A S
  have : Algebra.FiniteType ℂ S := .trans (S := A) inferInstance inferInstance
  let e : E.obj.left → Points ℂ S := fun c ↦ i.inv.hom.left c
  have he : Continuous e := i.inv.hom.left.hom.continuous
  have hinj : Function.Injective e := fun a b h ↦ by
    have h1 (c : E.obj.left) : i.hom.hom.left (i.inv.hom.left c) = c :=
      congrFun (congrArg (fun f : E ⟶ E ↦ ⇑(ConcreteCategory.hom f.hom.left)) i.inv_hom_id) c
    rw [← h1 a, ← h1 b]
    exact congrArg _ h
  have hproj (c : E.obj.left) : Points.proj A S (e c) = E.obj.hom c :=
    congrArg (fun f : E.obj.left ⟶ (Functor.fromPUnit (TopCat.of (Points ℂ A))).obj E.obj.right ↦ ConcreteCategory.hom f c) (Over.w i.inv.hom)
  have hfin : (E.obj.hom ⁻¹' {x₀}).Finite := E.property.2 x₀
  let Φ := {ψ : Points ℂ S // Points.proj A S ψ = x₀}
  have : Finite Φ := (Points.finite_proj_preimage (B := S) x₀).to_subtype
  obtain ⟨n, ⟨ν⟩⟩ := Finite.exists_equiv_fin Φ
  classical
  obtain ⟨s, hs'⟩ := Points.exists_forall_apply_eq (Points.finite_proj_preimage (B := S) x₀).toFinset
    fun ψ ↦ if h : Points.proj A S ψ = x₀ then ((ν ⟨ψ, h⟩ : ℕ) : ℂ) else 0
  have hs (ψ : Φ) : ψ.1 s = ((ν ψ : ℕ) : ℂ) := by
    rw [hs' ψ.1 ((Set.Finite.mem_toFinset _).mpr ψ.2), dite_eq_left ψ.2]
  have hsI : IsIntegral A s := IsIntegral.of_finite A s
  let _ : Algebra A₁ S := ((algebraMap A S).comp (algebraMap A₁ A)).toAlgebra
  have : IsScalarTower A₁ A S := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨⟨m, hm⟩, hms⟩ := hsI.exists_multiple_integral_of_isLocalization (Submonoid.powers r) s
  obtain ⟨R₀, hR₀, hR₀s⟩ := hms
  let u : S := m • s
  have hu (ψ : Points ℂ S) : ψ u = (Points.proj A S ψ) (algebraMap A₁ A m) * ψ s := by
    change ψ (m • s) = _
    rw [Algebra.smul_def, map_mul]
    rfl
  have hmx : x₀ (algebraMap A₁ A m) ≠ 0 :=
    ((IsLocalization.map_units (M := Submonoid.powers r) A ⟨m, hm⟩).map x₀).ne_zero
  have hsep : Set.InjOn (fun ψ : Points ℂ S ↦ ψ u) (Points.proj A S ⁻¹' {x₀}) := by
    intro ψ (hψ : Points.proj A S ψ = x₀) ψ' (hψ' : Points.proj A S ψ' = x₀) h
    have h1 : ψ u = ψ' u := h
    rw [hu, hu, hψ, hψ'] at h1
    have h2 := mul_left_cancel₀ hmx h1
    have h3 := hs ⟨ψ, hψ⟩
    have h4 := hs ⟨ψ', hψ'⟩
    have h5 : ((ν ⟨ψ, hψ⟩ : ℕ) : ℂ) = ((ν ⟨ψ', hψ'⟩ : ℕ) : ℂ) := h3.symm.trans (h2.trans h4)
    exact congrArg Subtype.val (ν.injective (Fin.ext (Nat.cast_injective h5)))
  obtain ⟨R, hR, hRm, hRs, hRd⟩ := Points.exists_polynomial_simpleRoot x₀ u hsep
  obtain ⟨b, hb, hbR⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers r) R
  have hbx : x₀ (algebraMap A₁ A b) ≠ 0 :=
    ((IsLocalization.map_units (M := Submonoid.powers r) A ⟨b, hb⟩).map x₀).ne_zero
  let R₁ := IsLocalization.integerNormalization (Submonoid.powers r) R
  have hev (p : A₁[X]) (φ : Points ℂ A) (z : ℂ) : p.eval₂ ((φ : A →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A₁ A)) z =
      (p.map (algebraMap A₁ A)).eval₂ (φ : A →ₐ[ℂ] ℂ).toRingHom z := (eval₂_map _ _ _).symm
  have hev' (p : A[X]) (ψ : Points ℂ S) : p.eval₂ (Points.proj A S ψ : A →ₐ[ℂ] ℂ).toRingHom (ψ u) = ψ (aeval u p) :=
    (hom_eval₂ p (algebraMap A S) (ψ : S →ₐ[ℂ] ℂ).toRingHom u).symm
  have hmap : R₁.map ((x₀ : A →ₐ[ℂ] ℂ).toRingHom.comp (algebraMap A₁ A)) =
      C (x₀ (algebraMap A₁ A b)) * R.map (x₀ : A →ₐ[ℂ] ℂ).toRingHom := by
    rw [← Polynomial.map_map, hbR, Algebra.smul_def, Polynomial.map_mul, IsScalarTower.algebraMap_apply A₁ A A[X], algebraMap_eq, map_C]
    rfl
  refine ⟨fun c ↦ e c u, R₀, R₁, (continuous_apply u |>.comp Points.isEmbedding_coe.continuous).comp he, hR₀, fun c ↦ ?_, fun c ↦ ?_, ?_, ?_, ?_⟩
  · rw [hev, ← hproj, hev', aeval_map_algebraMap, aeval_def]
    exact (congrArg (e c) hR₀s).trans (map_zero _)
  · rw [hev, ← hproj, hev', aeval_map_algebraMap, aeval_def, IsScalarTower.algebraMap_eq A₁ A S,
      IsLocalization.integerNormalization_eval₂_eq_zero (Submonoid.powers r) (algebraMap A S) R hR, map_zero]
  · rw [hmap]
    rw [Separable, derivative_C_mul]
    exact (isCoprime_mul_unit_left (isUnit_C.mpr hbx.isUnit) _ _).mpr hRs
  · refine le_antisymm natDegree_map_le ?_
    rw [hmap, natDegree_C_mul hbx, hRd]
    exact natDegree_le_natDegree (degree_mono (IsLocalization.integerNormalization_support (Submonoid.powers r) R))
  · intro a ha c hc h
    exact hinj (hsep ((hproj a).trans ha) ((hproj c).trans hc) h)

end SGA.SGA1.ExposeXII
