/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.FormallySmoothNoetherian
import SGA.SGA1.ExposeII.Differentials
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZero
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormal

/-!
# SGA 1, Exposé XIII, 5.5 over a normal base: the strict localization

In XIII.5.5 over a normal base `S`, the strict localization `A = 𝒪^{sh}_{X,x̄}` at a point of
`Supp D` comes with étale coordinates over `O = 𝒪_{S,s}` (XIII.5.4 over a general base,
`SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinates`): `A` is formally étale over the polynomial
ring `O[tᵢ, u_k]`, `tᵢ ↦ fᵢ`. This file deduces from this alone everything SGA uses about `A`
and `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` in the reduction to codimension one (SGA 2 XIV 1.20):

* `A'` is formally étale over `O[Tᵢ, u_k]` (`KummerAlgebra.formallyEtale_aeval`), so `X'₁` is
  regular over `S`: at every prime `P` of `A'`, `O_p → A'_P` is flat with geometrically regular
  closed fibre (Stacks 07NQ), and `A'` is normal (Stacks 0C22);
* `A` is a normal domain and the `fᵢ` generate distinct nonzero prime ideals (the quotients
  `A/(fᵢ)` are formally smooth over `O`, hence normal);
* over a prime of `A'` containing `∏ fᵢ`, the closed fibre has dimension `≥ 1`, because some `Tⱼ`
  lies in `P` and `dTⱼ` is part of a basis of `Ω¹_{A'/O}`.

The main result is `exists_etale_kummerAlgebra_of_formallyEtale_aeval`: XIII.5.5 in ring form for
such an `A` of equal characteristic, with the tameness on the discrete valuation rings `A_(fᵢ)`.
In residue characteristic `0` that tameness is automatic
(`isTamelyRamifiedAlong_of_charZero_of_isPrime`).
-/

universe u

open IsLocalRing KaehlerDifferential AlgebraicGeometry
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Lifting

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- Infinitesimal lifting for a formally smooth ring map, in ring-hom form. -/
lemma exists_lift_of_formallySmooth {φ : R →+* A} (hφ : φ.FormallySmooth) {J : Ideal B}
    (hJ : J ^ 2 = ⊥) (χ : R →+* B) (g : A →+* B ⧸ J)
    (hg : g.comp φ = (Ideal.Quotient.mk J).comp χ) :
    ∃ a : A →+* B, (Ideal.Quotient.mk J).comp a = g ∧ a.comp φ = χ := by
  let := φ.toAlgebra
  let := χ.toAlgebra
  have : Algebra.FormallySmooth R A := hφ
  let g' : A →ₐ[R] B ⧸ J := { g with commutes' := fun r ↦ congr($hg r) }
  obtain ⟨a, ha⟩ := Algebra.FormallySmooth.exists_lift J ⟨2, hJ⟩ g'
  exact ⟨a.toRingHom, congrArg AlgHom.toRingHom ha, RingHom.ext a.commutes⟩

/-- Unique infinitesimal lifting for a formally étale ring map, in ring-hom form. -/
lemma existsUnique_lift_of_formallyEtale {φ : R →+* A} (hφ : φ.FormallyEtale)
    {J : Ideal B} (hJ : J ^ 2 = ⊥) (χ : R →+* B) (g : A →+* B ⧸ J)
    (hg : g.comp φ = (Ideal.Quotient.mk J).comp χ) :
    ∃! a : A →+* B, (Ideal.Quotient.mk J).comp a = g ∧ a.comp φ = χ := by
  let := φ.toAlgebra
  let := χ.toAlgebra
  have : Algebra.FormallyEtale R A := hφ
  obtain ⟨a, ha₁, ha₂⟩ := exists_lift_of_formallySmooth (φ := φ)
    (inferInstanceAs (Algebra.FormallySmooth R A)) hJ χ g hg
  refine ⟨a, ⟨ha₁, ha₂⟩, ?_⟩
  rintro a' ⟨ha'₁, ha'₂⟩
  let b : A →ₐ[R] B := { a with commutes' := fun r ↦ congr($ha₂ r) }
  let b' : A →ₐ[R] B := { a' with commutes' := fun r ↦ congr($ha'₂ r) }
  have : b' = b := (Algebra.FormallyEtale.comp_bijective R A J hJ).injective (by
    ext x
    change (Ideal.Quotient.mk J).comp a' x = (Ideal.Quotient.mk J).comp a x
    rw [ha₁, ha'₁])
  exact congrArg AlgHom.toRingHom this

/-- A ring map with unique infinitesimal lifts is formally étale. -/
lemma formallyEtale_of_existsUnique_lift {R A : Type u} [CommRing R] [CommRing A]
    {φ : R →+* A}
    (H : ∀ (B : Type u) [CommRing B] (J : Ideal B), J ^ 2 = ⊥ → ∀ (χ : R →+* B)
      (g : A →+* B ⧸ J), g.comp φ = (Ideal.Quotient.mk J).comp χ →
        ∃! a : A →+* B, (Ideal.Quotient.mk J).comp a = g ∧ a.comp φ = χ) :
    φ.FormallyEtale := by
  let := φ.toAlgebra
  change Algebra.FormallyEtale R A
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ J hJ
  refine ⟨fun a₁ a₂ h ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨a, -, ha⟩ := H B J hJ (algebraMap R B) ((Ideal.Quotient.mkₐ R J).comp a₁).toRingHom
      (RingHom.ext fun r ↦ congrArg (Ideal.Quotient.mk J) (a₁.commutes r))
    have e₁ := ha a₁.toRingHom ⟨rfl, RingHom.ext a₁.commutes⟩
    have e₂ := ha a₂.toRingHom ⟨congrArg AlgHom.toRingHom h.symm, RingHom.ext a₂.commutes⟩
    exact AlgHom.coe_ringHom_injective (e₁.trans e₂.symm)
  · obtain ⟨a, ⟨ha₁, ha₂⟩, -⟩ := H B J hJ (algebraMap R B) g.toRingHom
      (RingHom.ext fun r ↦ g.commutes r)
    exact ⟨{ a with commutes' := fun r ↦ congr($ha₂ r) },
      AlgHom.coe_ringHom_injective ha₁⟩

end Lifting

section Kummer

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] {I K : Type}

/-- If `A` is formally étale over `O[tᵢ, u_k]` (`tᵢ ↦ fᵢ`, `u_k ↦ h_k`), then
`A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` is formally étale over `O[Tᵢ, u_k]`: it is the base change of `A`
along `O[tᵢ, u_k] → O[Tᵢ, u_k]`, `tᵢ ↦ Tᵢ^{nᵢ}`. -/
theorem KummerAlgebra.formallyEtale_aeval (f : I → A) (h : K → A)
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale) (n : I → ℕ) :
    (MvPolynomial.aeval (R := O) (Sum.elim (KummerAlgebra.T n f)
      (fun k ↦ algebraMap A (KummerAlgebra n f) (h k)))).toRingHom.FormallyEtale := by
  classical
  let φ : MvPolynomial (I ⊕ K) O →+* A := (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom
  let ψ : MvPolynomial (I ⊕ K) O →+* (KummerAlgebra n f) :=
    (MvPolynomial.aeval (R := O) (Sum.elim (KummerAlgebra.T n f)
      (fun k ↦ algebraMap A (KummerAlgebra n f) (h k)))).toRingHom
  let σ : MvPolynomial (I ⊕ K) O →+* MvPolynomial (I ⊕ K) O :=
    (MvPolynomial.aeval (R := O) (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i) ^ n i)
      (fun k ↦ MvPolynomial.X (Sum.inr k)))).toRingHom
  have hkey : (algebraMap A (KummerAlgebra n f)).comp φ = ψ.comp σ := by
    refine MvPolynomial.ringHom_ext (fun o ↦ ?_) fun v ↦ ?_
    · simp [φ, ψ, σ, ← IsScalarTower.algebraMap_apply]
    · rcases v with i | k
      · simp [φ, ψ, σ, KummerAlgebra.T_pow]
      · simp [φ, ψ, σ]
  refine formallyEtale_of_existsUnique_lift fun B _ J hJ χ g hg ↦ ?_
  -- lift `A` along `χ ∘ σ`
  have hg' : (g.comp (algebraMap A (KummerAlgebra n f))).comp φ =
      (Ideal.Quotient.mk J).comp (χ.comp σ) := by
    rw [RingHom.comp_assoc, hkey, ← RingHom.comp_assoc, hg, RingHom.comp_assoc]
  obtain ⟨a, ⟨ha₁, ha₂⟩, ha⟩ := existsUnique_lift_of_formallyEtale hφ hJ (χ.comp σ) _ hg'
  -- the lift of `A'`
  let _ : Algebra A B := a.toAlgebra
  have hx (i : I) : χ (MvPolynomial.X (Sum.inl i)) ^ n i = algebraMap A B (f i) := by
    change _ = a (f i)
    have : a (φ (MvPolynomial.X (Sum.inl i))) = χ (σ (MvPolynomial.X (Sum.inl i))) :=
      congr($ha₂ _)
    simpa [φ, σ] using this.symm
  let L : KummerAlgebra n f →+* B :=
    (KummerAlgebra.lift (fun i ↦ χ (MvPolynomial.X (Sum.inl i))) hx).toRingHom
  have hLA : L.comp (algebraMap A (KummerAlgebra n f)) = a := by
    ext x
    exact (KummerAlgebra.lift _ hx).commutes x
  have hLT (i : I) : L (KummerAlgebra.T n f i) = χ (MvPolynomial.X (Sum.inl i)) :=
    KummerAlgebra.lift_T n f _ hx i
  -- ring maps out of `A'` agreeing on `A` and on the `Tᵢ` are equal
  have hext : ∀ {C : Type u} [CommRing C] (u₁ u₂ : (KummerAlgebra n f) →+* C),
      u₁.comp (algebraMap A (KummerAlgebra n f)) = u₂.comp (algebraMap A (KummerAlgebra n f)) →
      (∀ i, u₁ (KummerAlgebra.T n f i) = u₂ (KummerAlgebra.T n f i)) → u₁ = u₂ := by
    intro C _ u₁ u₂ h₁ h₂
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun x ↦ ?_) fun i ↦ h₂ i)
    exact congr($h₁ x)
  refine ⟨L, ⟨?_, ?_⟩, fun L' ⟨hL'₁, hL'₂⟩ ↦ ?_⟩
  · refine hext _ _ ?_ fun i ↦ ?_
    · rw [RingHom.comp_assoc, hLA, ha₁]
    · change Ideal.Quotient.mk J (L _) = g _
      rw [hLT]
      have : g (ψ (MvPolynomial.X (Sum.inl i))) = Ideal.Quotient.mk J (χ (MvPolynomial.X
        (Sum.inl i))) := congr($hg _)
      simpa [ψ] using this.symm
  · refine MvPolynomial.ringHom_ext (fun o ↦ ?_) fun v ↦ ?_
    · have : a (φ (MvPolynomial.C o)) = χ (σ (MvPolynomial.C o)) := congr($ha₂ _)
      simp only [φ, σ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq] at this
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply O A (KummerAlgebra n f)]
      rw [← this]
      exact congr($hLA _)
    · rcases v with i | k
      · simp [hLT]
      · have : a (φ (MvPolynomial.X (Sum.inr k))) = χ (σ (MvPolynomial.X (Sum.inr k))) :=
          congr($ha₂ _)
        simp only [φ, σ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          Sum.elim_inr] at this
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Sum.elim_inr]
        rw [← this]
        exact congr($hLA _)
  · have ha' : L'.comp (algebraMap A (KummerAlgebra n f)) = a := by
      refine ha _ ⟨?_, ?_⟩
      · rw [← RingHom.comp_assoc, hL'₁]
      · rw [RingHom.comp_assoc, hkey, ← RingHom.comp_assoc, hL'₂]
    refine hext _ _ (by rw [ha', hLA]) fun i ↦ ?_
    rw [hLT]
    have : L' (ψ (MvPolynomial.X (Sum.inl i))) = χ (MvPolynomial.X (Sum.inl i)) := congr($hL'₂ _)
    simpa [ψ] using this

/-- If `A` is formally smooth over `O[tᵢ]` (`tᵢ ↦ gᵢ`), the quotient `A/(gⱼ)` is formally smooth
over `O`: a lifting problem for `A/(gⱼ)` over `O` is one for `A` over `O[tᵢ]`, with `tⱼ ↦ 0`. -/
theorem formallySmooth_quotient_span_of_formallySmooth_aeval {σ : Type*} (g : σ → A)
    (hφ : (MvPolynomial.aeval (R := O) g).toRingHom.FormallySmooth) (j : σ) :
    Algebra.FormallySmooth O (A ⧸ Ideal.span {g j}) := by
  classical
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ J hJ G ↦ ?_
  let G₀ : A →ₐ[O] B ⧸ J := G.comp (Ideal.Quotient.mkₐ O _)
  let s : B ⧸ J → B := Function.surjInv Ideal.Quotient.mk_surjective
  let χ : MvPolynomial σ O →ₐ[O] B := MvPolynomial.aeval fun i ↦ if i = j then 0 else s (G₀ (g i))
  have hG₀ : G₀ (g j) = 0 := by
    have : Ideal.Quotient.mkₐ O (Ideal.span {g j}) (g j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    exact (congrArg G this).trans (map_zero G)
  have hcomm : (G₀.toRingHom.comp (MvPolynomial.aeval (R := O) g).toRingHom) =
      (Ideal.Quotient.mk J).comp χ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun o ↦ ?_) fun i ↦ ?_
    · simp [χ]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, χ]
      split_ifs with hij
      · subst hij
        rw [hG₀, map_zero]
      · exact (Function.surjInv_eq _ _).symm
  obtain ⟨a, ha₁, ha₂⟩ := exists_lift_of_formallySmooth hφ hJ χ.toRingHom G₀.toRingHom hcomm
  have hgj : a (g j) = 0 := by
    have : a ((MvPolynomial.aeval (R := O) g) (MvPolynomial.X j)) = χ (MvPolynomial.X j) :=
      congr($ha₂ _)
    simpa [χ] using this
  have hker : Ideal.span {g j} ≤ RingHom.ker a := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hgj
  let ā : A ⧸ Ideal.span {g j} →ₐ[O] B :=
    { Ideal.Quotient.lift _ a hker with
      commutes' := fun o ↦ by
        change a (algebraMap O A o) = algebraMap O B o
        have : a ((MvPolynomial.aeval (R := O) g) (MvPolynomial.C o)) = χ (MvPolynomial.C o) :=
          congr($ha₂ _)
        simpa [χ] using this }
  refine ⟨ā, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk J (a y) = G (Ideal.Quotient.mk _ y)
  exact congr($ha₁ y)

/-- Étale coordinates give a basis of differentials: if `C` is formally étale over `O[tᵥ]`,
`tᵥ ↦ gᵥ`, the `dgᵥ` form a basis of `Ω¹_{C/O}` (II.4.8). -/
theorem linearIndependent_and_span_D_of_formallyEtale_aeval {C : Type u} [CommRing C]
    [Algebra O C] {ι : Type} (g : ι → C)
    (hφ : (MvPolynomial.aeval (R := O) g).toRingHom.FormallyEtale) :
    Algebra.FormallySmooth O C ∧ LinearIndependent C (fun v ↦ D O C (g v)) ∧
      Submodule.span C (Set.range fun v ↦ D O C (g v)) = ⊤ := by
  algebraize [(MvPolynomial.aeval (R := O) g).toRingHom]
  have : IsScalarTower O (MvPolynomial ι O) C := .of_algHom (MvPolynomial.aeval g)
  have hFE : Algebra.FormallyEtale (MvPolynomial ι O) C := hφ
  have : Algebra.FormallySmooth O C := .comp O (MvPolynomial ι O) C
  have hfun : (fun v ↦ D O C (algebraMap (MvPolynomial ι O) C (.X v))) = fun v ↦ D O C (g v) := by
    ext v
    simp [RingHom.algebraMap_toAlgebra]
  have h := (SGA.SGA1.ExposeII.formallyEtale_mvPolynomial_iff (R := O) (B := C) (ι := ι)).mp hFE
  rw [hfun] at h
  exact ⟨inferInstance, h⟩

/-- Étale coordinates at a prime: if `C` is formally étale over `O[tᵥ]`, then
`1 ⊗ dgᵥ ≠ 0` in `κ(P) ⊗_C Ω¹_{C/O}` for every prime `P` and every `v`. -/
theorem one_tmul_D_ne_zero_of_formallyEtale_aeval {C : Type u} [CommRing C] [Algebra O C]
    {ι : Type} (g : ι → C) (hφ : (MvPolynomial.aeval (R := O) g).toRingHom.FormallyEtale)
    (P : Ideal C) [P.IsPrime] (v : ι) :
    (1 : P.ResidueField) ⊗ₜ[C] D O C (g v) ≠ 0 := by
  obtain ⟨-, hli, hsp⟩ := linearIndependent_and_span_D_of_formallyEtale_aeval g hφ
  let b := (Module.Basis.mk hli hsp.ge).baseChange P.ResidueField
  have hb : b v = (1 : P.ResidueField) ⊗ₜ[C] D O C (g v) := by simp [b]
  rw [← hb]
  exact b.ne_zero v

end Kummer

section Strict

variable {O A : Type u} [CommRing O] [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A] {I K : Type}
  (f : I → A) (h : K → A)

/-- XIII.5.5, the strict localization over a normal base: if the noetherian local ring `A` is
formally étale over `O[tᵢ, u_k]` (`tᵢ ↦ fᵢ ∈ 𝔪_A`, `u_k ↦ h_k`), `O` a noetherian normal domain,
then `A` is a normal domain and the `fᵢ` are nonzero and generate distinct prime ideals. -/
theorem isDomain_and_isPrime_of_formallyEtale_aeval
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) :
    (IsDomain A ∧ IsIntegrallyClosed A) ∧ (∀ i, f i ≠ 0) ∧ (∀ i, (Ideal.span {f i}).IsPrime) ∧
      ∀ i j, i ≠ j → f i ∉ Ideal.span {f j} := by
  classical
  have hO : IsNormalRing O := IsNormalRing.of_isIntegrallyClosed O
  obtain ⟨hfs, hli, hsp⟩ := linearIndependent_and_span_D_of_formallyEtale_aeval _ hφ
  let b := (Module.Basis.mk hli hsp.ge).baseChange (ResidueField A)
  have hb (v : I ⊕ K) : b v = (1 : ResidueField A) ⊗ₜ[A] D O A (Sum.elim f h v) := by simp [b]
  have hbi (i : I) : b (Sum.inl i) = (1 : ResidueField A) ⊗ₜ[A] D O A (f i) := hb _
  refine ⟨hfs.isDomain_and_isIntegrallyClosed hO, fun i hi ↦ ?_, fun i ↦ ?_, fun i j hij hm ↦ ?_⟩
  · have := b.ne_zero (Sum.inl i)
    rw [hbi, hi, map_zero, TensorProduct.tmul_zero] at this
    exact this rfl
  · have hfs' : Algebra.FormallySmooth O (A ⧸ Ideal.span {f i}) := by
      have : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallySmooth := by
        algebraize [(MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom]
        have : Algebra.FormallyEtale (MvPolynomial (I ⊕ K) O) A := hφ
        exact inferInstanceAs (Algebra.FormallySmooth (MvPolynomial (I ⊕ K) O) A)
      exact formallySmooth_quotient_span_of_formallySmooth_aeval (O := O)
        (Sum.elim f h) this (Sum.inl i)
    have hne : Ideal.span {f i} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr (hf i))
    have : Nontrivial (A ⧸ Ideal.span {f i}) := Ideal.Quotient.nontrivial_iff.mpr hne
    have : IsLocalRing (A ⧸ Ideal.span {f i}) :=
      .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have := (hfs'.isDomain_and_isIntegrallyClosed hO).1
    exact (Ideal.Quotient.isDomain_iff_prime _).mp this
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
    have hdep : b (Sum.inl i) ∈ Submodule.span (ResidueField A) (b '' {Sum.inl j}) := by
      rw [Set.image_singleton, hbi, hbi, ← hc, Derivation.leibniz, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← algebraMap_smul (ResidueField A) c,
        ← algebraMap_smul (ResidueField A) (f j), ResidueField.algebraMap_eq,
        (residue_eq_zero_iff _).mpr (hf j), zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact b.linearIndependent.notMem_span_image (s := {Sum.inl j})
      (by simpa using hij) hdep

/-- XIII.5.5, `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` over a normal base: with `A` as in
`isDomain_and_isPrime_of_formallyEtale_aeval` and all `nᵢ > 0`, `A'` is a normal domain, and at
every prime `P` of `A'` of height `≥ 2` containing `∏ fᵢ` purity holds (SGA 2 XIV 1.20): `X'₁`
is regular over `S`, and the closed fibre at `P` has dimension `≥ 1` because some `Tⱼ ∈ P` is a
coordinate. -/
theorem kummerAlgebra_isDomain_and_hasPurity_of_formallyEtale_aeval [Fintype I]
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (n : I → ℕ) (hn : ∀ i, 0 < n i) :
    (IsDomain (KummerAlgebra n f) ∧ IsIntegrallyClosed (KummerAlgebra n f)) ∧
      ∀ (P : Ideal (KummerAlgebra n f)) [P.IsPrime],
        algebraMap A (KummerAlgebra n f) (∏ i, f i) ∈ P → 2 ≤ P.height →
          HasPurity (Localization.AtPrime P) := by
  classical
  have hO : IsNormalRing O := IsNormalRing.of_isIntegrallyClosed O
  have hφ' := KummerAlgebra.formallyEtale_aeval f h hφ n
  obtain ⟨hfs, -, -⟩ := linearIndependent_and_span_D_of_formallyEtale_aeval _ hφ'
  have : IsLocalRing (KummerAlgebra n f) := KummerAlgebra.isLocalRing hn hf
  refine ⟨hfs.isDomain_and_isIntegrallyClosed hO, fun P _ hP hP2 ↦ ?_⟩
  -- some `Tⱼ` lies in `P`
  obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := ‹P.IsPrime›)).mp (by
    rwa [map_prod] at hP)
  have hTj : KummerAlgebra.T n f j ∈ P := ‹P.IsPrime›.mem_of_pow_mem (n j) (by
    rw [KummerAlgebra.T_pow]
    exact hj)
  have hd := one_tmul_D_ne_zero_of_formallyEtale_aeval _ hφ' P (Sum.inl j)
  simp only [Sum.elim_inl] at hd
  obtain ⟨hflat, hreg⟩ := Algebra.FormallySmooth.flat_and_isGeometricallyRegular_atPrime (O := O) P
  exact hasPurity_atPrime_of_flat_of_isGeometricallyRegular P hP2 hflat hreg
    (Algebra.FormallySmooth.one_le_ringKrullDim_closedFibre_atPrime P hTj hd)

/-- XIII.5.5, ring form, at a strict localization over a normal base: let `O` be a noetherian
normal domain and `A` a noetherian local `O`-algebra of equal characteristic which is formally
étale over `O[tᵢ, u_k]`, `tᵢ ↦ fᵢ ∈ 𝔪_A` (this is XIII.5.4 for `A = 𝒪^{sh}_{X,x̄}` and
`O = 𝒪_{S,s}`, `exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings`). Let `B` be a
finite étale `A[1/∏ fᵢ]`-algebra (any model `Aₕ` of the localization) tamely ramified along
`Σ div fᵢ` (XIII.2.3 c)). Then there are `nᵢ` prime to the residue characteristic and a finite
étale `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`-algebra `W` which restricts to `A' ⊗_A B` over `A'[1/∏ fᵢ]`.

Compared with XIII.5.5: the tameness is assumed on the discrete valuation rings `A_(fᵢ)` rather
than on the geometric fibres over the maximal points of `S`, and equal characteristic replaces
SGA's descent argument for the `nᵢ`. The reduction to codimension one is SGA 2 XIV 1.20
(`exists_etale_of_forall_isEtaleAt_of_hasPurity`), applicable since `A'` is regular over `O`
(`kummerAlgebra_isDomain_and_hasPurity_of_formallyEtale_aeval`). -/
theorem exists_etale_kummerAlgebra_of_formallyEtale_aeval [Fintype I]
    (hchar : ringChar A = ringChar (ResidueField A))
    (hφ : (MvPolynomial.aeval (R := O) (Sum.elim f h)).toRingHom.FormallyEtale)
    (hf : ∀ i, f i ∈ maximalIdeal A) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, f i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B]
    (hB : IsTamelyRamifiedAlong f B) :
    ∃ n : I → ℕ, (∀ i, (n i : A) ∉ maximalIdeal A) ∧
      ∃ (W : Type u) (_ : CommRing W) (_ : Algebra (KummerAlgebra n f) W),
        Module.Finite (KummerAlgebra n f) W ∧ Algebra.Etale (KummerAlgebra n f) W ∧
        ∀ (L : Type u) [CommRing L] [Algebra (KummerAlgebra n f) L]
          [IsLocalization.Away (algebraMap A (KummerAlgebra n f) (∏ i, f i)) L],
          Nonempty (KummerAlgebra n f ⊗[A] B ≃ₐ[KummerAlgebra n f]
            L ⊗[KummerAlgebra n f] W) := by
  classical
  obtain ⟨⟨hdomA, hicA⟩, hne, hfp, hff⟩ := isDomain_and_isPrime_of_formallyEtale_aeval f h hφ hf
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let g : Fin (Fintype.card I) → A := f ∘ e
  have hπ : ∏ i, g i = ∏ i, f i := Equiv.prod_comp e f
  -- `B` as an algebra over `Localization.Away (∏ g)`
  have : IsLocalization.Away (∏ i, g i) Aₕ := hπ ▸ inferInstance
  let ε : Localization.Away (∏ i, g i) ≃ₐ[A] Aₕ :=
    IsLocalization.algEquiv (Submonoid.powers (∏ i, g i)) _ _
  let : Algebra (Localization.Away (∏ i, g i)) Aₕ := ε.toRingEquiv.toRingHom.toAlgebra
  let : Algebra (Localization.Away (∏ i, g i)) B :=
    ((algebraMap Aₕ B).comp (algebraMap (Localization.Away (∏ i, g i)) Aₕ)).toAlgebra
  have : IsScalarTower (Localization.Away (∏ i, g i)) Aₕ B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Localization.Away (∏ i, g i)) B := .of_algebraMap_eq fun x ↦ by
    change _ = algebraMap Aₕ B (ε (algebraMap A _ x))
    rw [ε.commutes, ← IsScalarTower.algebraMap_apply]
  let ε' : Localization.Away (∏ i, g i) ≃ₐ[Localization.Away (∏ i, g i)] Aₕ :=
    { ε.toRingEquiv with commutes' := fun _ ↦ rfl }
  have : Module.Finite (Localization.Away (∏ i, g i)) Aₕ := Module.Finite.equiv ε'.toLinearEquiv
  have : Algebra.Etale (Localization.Away (∏ i, g i)) Aₕ := Algebra.Etale.of_equiv ε'
  have : Module.Finite (Localization.Away (∏ i, g i)) B := Module.Finite.trans Aₕ B
  have : Algebra.Etale (Localization.Away (∏ i, g i)) B :=
    Algebra.Etale.comp (Localization.Away (∏ i, g i)) Aₕ B
  have hgB : IsTamelyRamifiedAlong g B := fun i Q _ hQ ↦ hB (e i) Q hQ
  have hgne (i : Fin (Fintype.card I)) : g i ≠ 0 := hne (e i)
  have hgp (i : Fin (Fintype.card I)) : (Ideal.span {g i}).IsPrime := hfp (e i)
  have hgf (i j : Fin (Fintype.card I)) (hij : i ≠ j) : g i ∉ Ideal.span {g j} :=
    hff (e i) (e j) (e.injective.ne hij)
  -- common multiples of the ramification indices
  have hN : ∀ i : I, ∃ n : ℕ, (n : A) ∉ Ideal.span {f i} ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ n := fun i ↦ by
    have := hgp (e.symm i)
    have := isDiscreteValuationRing_localization_span_singleton (hgne (e.symm i))
    have := exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong g hgne B hgB (e.symm i)
    simpa only [g, Function.comp_apply, Equiv.apply_symm_apply] using this
  choose n hnf hndvd using hN
  have hle (i : I) : Ideal.span {f i} ≤ maximalIdeal A :=
    (Ideal.span_singleton_le_iff_mem _).mpr (hf i)
  have hnm (i : I) : (n i : A) ∉ maximalIdeal A := by
    rw [← natCast_mem_iff_of_ringChar_eq (ringChar_quotient_eq_of_ringChar_eq hchar (hle i))]
    exact hnf i
  have hnpos (i : I) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hnf i (by
    rw [h, Nat.cast_zero]; exact zero_mem _)
  obtain ⟨⟨hdom, hic⟩, hpur⟩ :=
    kummerAlgebra_isDomain_and_hasPurity_of_formallyEtale_aeval f h hφ hf n hnpos
  have hdom' : IsDomain (KummerAlgebra (n ∘ e) g) :=
    MulEquiv.isDomain _ (KummerAlgebra.reindexEquiv e n f).symm.toRingEquiv.toMulEquiv
  have hπ0 : algebraMap A (KummerAlgebra n f) (∏ i, g i) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (KummerAlgebra.injective_algebraMap f hnpos)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hgne i
  obtain ⟨W, _, _, hfin, het, ⟨Φ⟩⟩ := exists_etale_of_forall_isEtaleAt_of_hasPurity (∏ i, g i) B
    (KummerAlgebra n f) hπ0 (fun P _ hP hP2 ↦ hpur P (hπ ▸ hP) hP2) fun q _ hqt hqh ↦
      isEtaleAt_integralClosure_of_isTamelyRamifiedAlong_of_isPrime A g hgne hgp hgf B hgB
        (n ∘ e) (fun i Q _ hQ ↦ hndvd (e i) Q hQ)
        (fun i j h ↦ hnm (e i) (hle (e j) h)) hdom' (KummerAlgebra n f)
        (KummerAlgebra.reindexEquiv e n f) q hqt hqh
  refine ⟨n, hnm, W, _, _, hfin, het, fun L _ _ _ ↦ ?_⟩
  have : IsLocalization.Away (algebraMap A (KummerAlgebra n f) (∏ i, g i)) L :=
    hπ.symm ▸ inferInstance
  let θ : Localization.Away (algebraMap A (KummerAlgebra n f) (∏ i, g i))
      ≃ₐ[KummerAlgebra n f] L :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap A (KummerAlgebra n f) (∏ i, g i))) _ _
  exact ⟨Φ.trans (Algebra.TensorProduct.congr θ AlgEquiv.refl)⟩

end Strict

section CharZero

/-- XIII.2.3 c) in residue characteristic `0`, over a normal base: let `A` be a noetherian local
domain whose residue field has characteristic `0`, `aᵢ ∈ A` nonzero generating prime ideals,
`Aₕ = A[1/∏ aᵢ]` and `B` a finite étale `Aₕ`-algebra. Then `B` is tamely ramified along
`Σ div aᵢ`: the local rings `A_(aᵢ)` are discrete valuation rings with residue fields of
characteristic `0`. (For `A` regular and the `aᵢ` part of a regular system of parameters this is
`isTamelyRamifiedAlong_of_charZero`.) -/
theorem isTamelyRamifiedAlong_of_charZero_of_isPrime (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [CharZero (ResidueField A)] {I : Type} [Fintype I]
    (a : I → A) (hne : ∀ i, a i ≠ 0) (hp : ∀ i, (Ideal.span {a i}).IsPrime) (Aₕ : Type u)
    [CommRing Aₕ] [Algebra A Aₕ] [IsLocalization.Away (∏ i, a i) Aₕ] (B : Type u) [CommRing B]
    [Algebra A B] [Algebra Aₕ B] [IsScalarTower A Aₕ B] [Module.Finite Aₕ B]
    [Algebra.Etale Aₕ B] :
    IsTamelyRamifiedAlong a B := by
  classical
  intro j Q _ hQ
  have := hp j
  have := isDiscreteValuationRing_localization_span_singleton (hne j)
  set p := Ideal.span {a j}
  let R := Localization.AtPrime p
  -- the field of fractions `K = Frac A` as an `R`-algebra and as an `Aₕ`-algebra
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra R (FractionRing A) := (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A R (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing R (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have hπK : IsUnit (algebraMap A (FractionRing A) (∏ i, a i)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i))
  let _ : Algebra Aₕ (FractionRing A) := (IsLocalization.Away.lift _ hπK).toAlgebra
  have : IsScalarTower A Aₕ (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq _ hπK x).symm
  -- `L = Frac A ⊗_A B` is finite étale over `Frac A`
  let eE : FractionRing A ⊗[Aₕ] B ≃ₐ[FractionRing A] FractionRing A ⊗[A] B :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers (∏ i, a i))
      Aₕ (FractionRing A) B).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B) := Algebra.Etale.of_equiv eE
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.equiv eE.toLinearEquiv
  -- the residue field of `R = A_p` has characteristic `0`
  have hchar : ringChar (ResidueField R) = 0 := by
    have : CharZero (ResidueField R) := charZero_of_inj_zero fun n hn ↦ by
      by_contra hn0
      have hu : IsUnit (residue R (algebraMap A R (n : A))) :=
        ((isUnit_natCast_of_charZero hn0).map _).map _
      rw [map_natCast, map_natCast, hn] at hu
      exact not_isUnit_zero hu
    exact ringChar.eq_zero
  have hT : IsTameAlgebra R (K := FractionRing A) (FractionRing A ⊗[A] B) :=
    isTameAlgebra_of_ringChar_eq_zero R hchar _
  exact isTamelyRamifiedAt_of_isTameAlgebra p R (FractionRing A) (FractionRing A ⊗[A] B) hT B
    AlgEquiv.refl Q hQ

end CharZero

end SGA.SGA1.ExposeXIII
