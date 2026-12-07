/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import SGA.SGA1.ExposeI.Permanence
import SGA.SGA1.ExposeXII.Comparison
import SGA.SGA1.ExposeXII.PrimitiveElement

/-!
# Counting points to prove étaleness over a normal base

Let `A` be a normal domain of finite type over `ℂ` and `C ⊇ A` a finite extension which is a domain, of
degree `n = [Frac C : Frac A]`.

* `Points.card_fibre_le_finrank`: there are at most `n` points of `C` over a point `x` of `A`;
* `Points.exists_etale_away_of_card`: if there are `n` points over `x`, then `C` is étale over a neighbourhood
  of `x`;
* `Points.etale_of_card`: if there are `n` points over every `x`, then `C` is étale over `A`.

Proof: choose `θ ∈ C` with different values at the points over `x`. Its minimal polynomial `F` has degree at
most `n` and its reduction at `x` has the values of `θ` as roots. If there are `n` of them, the discriminant of
`F` does not vanish at `x`, so `A[θ]` is étale near `x`, hence normal, hence equal to `C` near `x`.
-/

noncomputable section

open Polynomial Module IntermediateField

namespace SGA.SGA1.ExposeXII

namespace Points

attribute [local instance] FractionRing.liftAlgebra

/-- There is an element with prescribed values at finitely many points. -/
lemma exists_forall_apply_eq {C : Type*} [CommRing C] [Algebra ℂ C] (s : Finset (Points ℂ C))
    (v : Points ℂ C → ℂ) : ∃ θ : C, ∀ φ ∈ s, φ θ = v φ := by
  classical
  have hcop : Pairwise (Function.onFun IsCoprime fun φ : s ↦ ker φ.1) := by
    intro φ ψ hne
    have h₁ : (ker φ.1).IsMaximal := inferInstance
    have h₂ : (ker ψ.1).IsMaximal := inferInstance
    exact Ideal.isCoprime_of_isMaximal fun h ↦ hne (Subtype.ext (eq_of_ker_eq h))
  obtain ⟨θ, hθ⟩ := Ideal.pi_quotient_surjective hcop
    (fun φ ↦ Ideal.Quotient.mk _ (algebraMap ℂ C (v φ.1)))
  refine ⟨θ, fun φ hφ ↦ ?_⟩
  have h := hθ ⟨φ, hφ⟩
  rw [Ideal.Quotient.eq, mem_ker, map_sub, sub_eq_zero] at h
  rw [h]
  exact φ.apply_algebraMap _

variable {A C : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra ℂ A]
  [CommRing C] [IsDomain C] [Algebra ℂ C] [Algebra A C] [IsScalarTower ℂ A C] [Module.Finite A C]
  [FaithfulSMul A C]

/-- An element `θ ∈ C` with different values at the points over `x`: its minimal polynomial has degree at most
`[Frac C : Frac A]` and at least the number of points. -/
lemma exists_separating (x : Points ℂ A) : ∃ θ : C,
    (minpoly A θ).natDegree ≤ finrank (FractionRing A) (FractionRing C) ∧
    (minpoly A θ).natDegree = (minpoly (FractionRing A) (algebraMap C (FractionRing C) θ)).natDegree ∧
    (proj A C ⁻¹' {x}).Finite ∧
    Set.InjOn (fun φ : Points ℂ C ↦ φ θ) (proj A C ⁻¹' {x}) ∧
    ∀ φ : Points ℂ C, proj A C φ = x → ((minpoly A θ).map x.toRingHom).eval (φ θ) = 0 := by
  classical
  have hfin : (proj A C ⁻¹' {x}).Finite := finite_proj_preimage_of_finite x
  obtain ⟨v, hv⟩ : ∃ v : Points ℂ C → ℂ, Set.InjOn v hfin.toFinset := by
    let e := hfin.toFinset.equivFin
    refine ⟨fun φ ↦ if h : φ ∈ hfin.toFinset then ((e ⟨φ, h⟩ : ℕ) : ℂ) else 0, fun φ hφ ψ hψ h ↦ ?_⟩
    have hφ' : φ ∈ hfin.toFinset := hφ
    have hψ' : ψ ∈ hfin.toFinset := hψ
    simp only [hφ', hψ', dite_true] at h
    have := e.injective (Fin.ext (Nat.cast_injective h))
    exact congrArg Subtype.val this
  obtain ⟨θ, hθ⟩ := exists_forall_apply_eq hfin.toFinset v
  have hint : IsIntegral A θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly (FractionRing A) (algebraMap C (FractionRing C) θ) =
      (minpoly A θ).map (algebraMap A (FractionRing A)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions (FractionRing A) (FractionRing C) hint
  have hdeg : (minpoly A θ).natDegree =
      (minpoly (FractionRing A) (algebraMap C (FractionRing C) θ)).natDegree := by
    rw [hmin, (minpoly.monic hint).natDegree_map]
  refine ⟨θ, ?_, hdeg, hfin, fun φ hφ ψ hψ h ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [hdeg]
    exact minpoly.natDegree_le _
  · have hφ' := hfin.mem_toFinset.mpr hφ
    have hψ' := hfin.mem_toFinset.mpr hψ
    refine hv hφ' hψ' ?_
    rw [← hθ φ hφ', ← hθ ψ hψ']
    exact h
  · have h₁ : x.toRingHom = φ.toRingHom.comp (algebraMap A C) := by
      rw [← hφ]
      rfl
    have h₂ : eval₂ (algebraMap A C) θ (minpoly A θ) = 0 := minpoly.aeval A θ
    rw [h₁, eval_map]
    refine (hom_eval₂ (minpoly A θ) (algebraMap A C) φ.toRingHom θ).symm.trans ?_
    rw [h₂, map_zero]

/-- There are at most `[Frac C : Frac A]` points of `C` over a point of `A`. -/
theorem card_fibre_le_finrank (x : Points ℂ A) : Nat.card {ψ : Points ℂ C // proj A C ψ = x} ≤
    finrank (FractionRing A) (FractionRing C) := by
  classical
  obtain ⟨θ, hle, -, hfin, hinj, hroot⟩ := exists_separating (C := C) x
  have hint : IsIntegral A θ := Algebra.IsIntegral.isIntegral θ
  let p := (minpoly A θ).map x.toRingHom
  have hp : p.Monic := (minpoly.monic hint).map _
  have h₁ : Nat.card {ψ : Points ℂ C // proj A C ψ = x} = hfin.toFinset.card := by
    rw [← Nat.card_eq_card_finite_toFinset hfin]
    rfl
  rw [h₁, ← Finset.card_image_of_injOn (s := hfin.toFinset) (f := fun φ : Points ℂ C ↦ φ θ)
    (fun φ hφ ψ hψ h ↦ hinj (hfin.mem_toFinset.mp hφ) (hfin.mem_toFinset.mp hψ) h)]
  have hsub : hfin.toFinset.image (fun φ : Points ℂ C ↦ φ θ) ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hp.ne_zero]
    exact hroot φ (hfin.mem_toFinset.mp hφ)
  refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' p).trans ?_))
  rw [(minpoly.monic hint).natDegree_map]
  exact hle

variable [CharZero A]

/-- **Étaleness by counting points over a normal base**: if there are `[Frac C : Frac A]` points of `C` over
`x`, then `C` is étale over `A` on the inverse image of a neighbourhood of `x`. -/
theorem exists_etale_away_of_card (x : Points ℂ A)
    (hx : finrank (FractionRing A) (FractionRing C) ≤ Nat.card {ψ : Points ℂ C // proj A C ψ = x}) :
    ∃ δ : A, x δ ≠ 0 ∧ Algebra.Etale A (Localization.Away (algebraMap A C δ)) := by
  classical
  let K := FractionRing A
  let L := FractionRing C
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  obtain ⟨θ, hle, hdeg, hfin, hinj, hroot⟩ := exists_separating (C := C) x
  have hint : IsIntegral A θ := Algebra.IsIntegral.isIntegral θ
  set F := minpoly A θ with hF
  have hFm : F.Monic := minpoly.monic hint
  set p := F.map x.toRingHom with hp
  have hpm : p.Monic := hFm.map _
  have hpd : p.natDegree = F.natDegree := hFm.natDegree_map _
  have h₁ : Nat.card {ψ : Points ℂ C // proj A C ψ = x} = hfin.toFinset.card := by
    rw [← Nat.card_eq_card_finite_toFinset hfin]
    rfl
  let T : Finset ℂ := hfin.toFinset.image fun φ : Points ℂ C ↦ φ θ
  have hTcard : T.card = hfin.toFinset.card := Finset.card_image_of_injOn
    (fun φ hφ ψ hψ h ↦ hinj (hfin.mem_toFinset.mp hφ) (hfin.mem_toFinset.mp hψ) h)
  have hsub : T ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hpm.ne_zero]
    exact hroot φ (hfin.mem_toFinset.mp hφ)
  have hn : F.natDegree ≤ T.card := by
    rw [hTcard, ← h₁]
    exact hle.trans hx
  -- the reduction of `F` at `x` is separable
  have hpsep : p.Separable := by
    have hnd : p.roots.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup]
      refine le_antisymm (Multiset.toFinset_card_le _) ?_
      calc Multiset.card p.roots ≤ p.natDegree := card_roots' p
        _ = F.natDegree := hpd
        _ ≤ T.card := hn
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    exact (nodup_roots_iff_of_splits hpm.ne_zero (IsAlgClosed.splits p)).mp hnd
  have hFdeg : F.natDegree = finrank K L := by
    refine le_antisymm hle (hx.trans ?_)
    rw [h₁, ← hTcard]
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' p).trans hpd.le))
  have hF0 : F.natDegree ≠ 0 := by
    rw [hFdeg]
    exact (finrank_pos (R := K) (M := L)).ne'
  -- the discriminant
  let δ : A := resultant F (derivative F) F.natDegree (F.natDegree - 1)
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant F (derivative F) le_rfl
    (natDegree_derivative_le F) (Or.inl hF0)
  have hδ : x δ ≠ 0 := by
    intro h0
    have h2 := resultant_map_map (f := F) (g := derivative F) (m := F.natDegree)
      (n := F.natDegree - 1) x.toRingHom
    rw [← derivative_map] at h2
    have h3 := resultant_ne_zero p (derivative p) hpsep
    have h4 : (derivative p).natDegree = F.natDegree - 1 := by rw [natDegree_derivative, hpd]
    rw [hpd, h4] at h3
    exact h3 (h2.trans h0)
  refine ⟨δ, hδ, ?_⟩
  -- `A[θ]` near `x`
  let SP : StandardEtalePair A :=
    { f := F
      monic_f := hFm
      g := Polynomial.C δ
      cond := ⟨v, u, 1, by rw [pow_one, add_comm]; exact huv⟩ }
  let D := AdjoinRoot F
  let ι : D →ₐ[A] C := AdjoinRoot.liftAlgHom F (Algebra.ofId A C) θ (minpoly.aeval A θ)
  have hιmk (q : A[X]) : ι (AdjoinRoot.mk F q) = aeval θ q := AdjoinRoot.liftAlgHom_mk _ _ _ _ q
  have hιinj : Function.Injective ι := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    induction y using AdjoinRoot.induction_on with
    | ih q =>
      rw [hιmk] at hy
      exact AdjoinRoot.mk_eq_zero.mpr (minpoly.isIntegrallyClosed_dvd hint hy)
  let d : D := AdjoinRoot.mk F (Polynomial.C δ)
  have hιd : ι d = algebraMap A C δ := by rw [hιmk, aeval_C]
  have hδ0 : δ ≠ 0 := fun h0 ↦ hδ (by rw [h0, map_zero])
  have hδC : algebraMap A C δ ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A C)).mpr hδ0
  have hd0 : d ≠ 0 := fun h0 ↦ hδC (by rw [← hιd, h0, map_zero])
  have hD : IsDomain D := hιinj.isDomain ι.toRingHom
  let D₁ := Localization.Away d
  let C₁ := Localization.Away (algebraMap A C δ)
  have hdle : Submonoid.powers d ≤ nonZeroDivisors D := powers_le_nonZeroDivisors_of_noZeroDivisors hd0
  have hCle : Submonoid.powers (algebraMap A C δ) ≤ nonZeroDivisors C :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hδC
  have : IsDomain D₁ := IsLocalization.isDomain_localization hdle
  have : IsDomain C₁ := IsLocalization.isDomain_localization hCle
  have : Algebra.Etale A SP.Ring := inferInstance
  have het : Algebra.Etale A D₁ := .of_equiv SP.equivAwayAdjoinRoot
  have hD₁ : IsIntegrallyClosed D₁ := ExposeI.isIntegrallyClosed_of_etale (A := A)
  -- the map `A[θ] → C` near `x`
  have hud : IsUnit (((algebraMap C C₁).comp ι.toRingHom) d) := by
    change IsUnit (algebraMap C C₁ (ι d))
    rw [hιd]
    exact IsLocalization.Away.algebraMap_isUnit _
  let j : D₁ →+* C₁ := IsLocalization.Away.lift d hud
  have hj : ∀ y : D, j (algebraMap D D₁ y) = algebraMap C C₁ (ι y) := fun y ↦
    IsLocalization.Away.lift_eq d hud y
  have hCC₁ : Function.Injective (algebraMap C C₁) := IsLocalization.injective C₁ hCle
  have hjinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) z
    have h₂ : j (algebraMap D D₁ y) = 0 := by
      rw [← IsLocalization.mk'_spec D₁ y s, map_mul, hz, zero_mul]
    rw [hj] at h₂
    have h₃ : y = 0 := hιinj ((hCC₁ (h₂.trans (map_zero _).symm)).trans (map_zero ι).symm)
    subst h₃
    exact IsLocalization.mk'_zero s
  -- `C` is contained in the fraction field of `A[θ]`
  have hfrac : ∀ c : C, ∃ a : A, a ≠ 0 ∧ ∃ y : D, ι y = algebraMap A C a * c := by
    intro c
    have hθ : IsIntegral K (algebraMap C L θ) := by
      have : IsIntegral A (algebraMap C L θ) := hint.algebraMap
      exact this.tower_top
    have htop : K⟮algebraMap C L θ⟯ = ⊤ := by
      rw [Field.primitive_element_iff_minpoly_natDegree_eq, ← hdeg, hFdeg]
    have hc : algebraMap C L c ∈ (K⟮algebraMap C L θ⟯).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    obtain ⟨β, hβ, hq'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
    refine ⟨β, nonZeroDivisors.ne_zero hβ,
      AdjoinRoot.mk F (IsLocalization.integerNormalization (nonZeroDivisors A) q), ?_⟩
    rw [hιmk]
    refine IsFractionRing.injective C L ?_
    have h1 : aeval (algebraMap C L θ) (IsLocalization.integerNormalization (nonZeroDivisors A) q) =
        β • algebraMap C L c := by
      rw [← aeval_map_algebraMap K, hq', ← algebraMap_smul K β q, map_smul,
        show (aeval (algebraMap C L θ)) q = algebraMap C L c from hq, algebraMap_smul]
    rw [← aeval_algebraMap_apply, h1, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  -- hence `A[θ] = C` near `x`
  have hjsurj : Function.Surjective j := by
    have hC : ∀ c : C, ∃ z : D₁, j z = algebraMap C C₁ c := by
      intro c
      obtain ⟨a, ha, y, hy⟩ := hfrac c
      -- the element `y / a` of the fraction field of `A[θ]` is integral
      let M := FractionRing D₁
      have haD : algebraMap A D₁ a ≠ 0 := by
        intro h0
        have h₂ : algebraMap D D₁ (AdjoinRoot.mk F (Polynomial.C a)) = 0 := h0
        have h₃ := congrArg j h₂
        rw [hj, hιmk, aeval_C, map_zero] at h₃
        exact ha (FaithfulSMul.algebraMap_injective A C
          ((hCC₁ (h₃.trans (map_zero _).symm)).trans (map_zero _).symm))
      let w : M := algebraMap D₁ M (algebraMap D D₁ y) / algebraMap D₁ M (algebraMap A D₁ a)
      have hjM : Function.Injective ((algebraMap C₁ (FractionRing C₁)).comp j) :=
        (IsFractionRing.injective C₁ (FractionRing C₁)).comp hjinj
      let J : M →+* FractionRing C₁ := IsFractionRing.lift hjM
      have hJ : ∀ z : D₁, J (algebraMap D₁ M z) = algebraMap C₁ (FractionRing C₁) (j z) := fun z ↦
        IsFractionRing.lift_algebraMap hjM z
      have hja : j (algebraMap A D₁ a) = algebraMap C C₁ (algebraMap A C a) := by
        have h₂ : algebraMap A D₁ a = algebraMap D D₁ (AdjoinRoot.mk F (Polynomial.C a)) := rfl
        rw [h₂, hj, hιmk, aeval_C]
      have hJw : J w = algebraMap C₁ (FractionRing C₁) (algebraMap C C₁ c) := by
        have hne : algebraMap C₁ (FractionRing C₁) (j (algebraMap A D₁ a)) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective C₁ (FractionRing C₁))).mpr
            ((map_ne_zero_iff _ hjinj).mpr haD)
        rw [map_div₀, hJ, hJ, div_eq_iff hne, hj, hy, hja, map_mul, map_mul, mul_comm]
      have hwint : IsIntegral D₁ w := by
        obtain ⟨Q, hQm, hQ⟩ : IsIntegral A c := Algebra.IsIntegral.isIntegral c
        refine ⟨Q.map (algebraMap A D₁), hQm.map _, J.injective ?_⟩
        rw [eval₂_map, map_zero, hom_eval₂, hJw]
        have h₂ : J.comp ((algebraMap D₁ M).comp (algebraMap A D₁)) =
            ((algebraMap C₁ (FractionRing C₁)).comp (algebraMap C C₁)).comp (algebraMap A C) := by
          ext a'
          change J (algebraMap D₁ M (algebraMap A D₁ a')) = _
          rw [hJ]
          refine congrArg (algebraMap C₁ (FractionRing C₁)) ?_
          have h₃ : algebraMap A D₁ a' = algebraMap D D₁ (AdjoinRoot.mk F (Polynomial.C a')) := rfl
          rw [h₃, hj, hιmk, aeval_C]
        rw [h₂]
        have h₃ := hom_eval₂ Q (algebraMap A C) ((algebraMap C₁ (FractionRing C₁)).comp
          (algebraMap C C₁)) c
        rw [hQ, map_zero] at h₃
        exact h₃.symm
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hwint
      refine ⟨z, IsFractionRing.injective C₁ (FractionRing C₁) ?_⟩
      rw [← hJ, hz, hJw]
    intro w
    obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (algebraMap A C δ)) w
    obtain ⟨z, hz⟩ := hC c
    have hdu : IsUnit (algebraMap D D₁ d) := IsLocalization.Away.algebraMap_isUnit d
    refine ⟨z * ↑(hdu.unit⁻¹) ^ k, ?_⟩
    refine (IsLocalization.eq_mk'_iff_mul_eq).mpr ?_
    have h₂ : j (↑(hdu.unit⁻¹) : D₁) * algebraMap C C₁ (algebraMap A C δ) = 1 := by
      have e₁ : algebraMap C C₁ (algebraMap A C δ) = j (algebraMap D D₁ d) :=
        ((hj d).trans (congrArg (algebraMap C C₁) hιd)).symm
      have e₂ : (↑(hdu.unit⁻¹) : D₁) * algebraMap D D₁ d = 1 := hdu.val_inv_mul
      rw [e₁, ← map_mul, e₂, map_one]
    change j (z * ↑(hdu.unit⁻¹) ^ k) * algebraMap C C₁ (algebraMap A C δ ^ k) = algebraMap C C₁ c
    rw [map_mul, map_pow, map_pow, mul_assoc, ← mul_pow, h₂, one_pow, mul_one, hz]
  let e : D₁ ≃ₐ[A] C₁ := AlgEquiv.ofBijective
    { j with
      commutes' := fun a ↦ by
        change j (algebraMap A D₁ a) = algebraMap A C₁ a
        have h₂ : algebraMap A D₁ a = algebraMap D D₁ (AdjoinRoot.mk F (Polynomial.C a)) := rfl
        rw [h₂, hj, hιmk, aeval_C]
        rfl } ⟨hjinj, hjsurj⟩
  exact .of_equiv e

/-- If there are `[Frac C : Frac A]` points over every point of `A`, then `C` is étale over `A`. -/
theorem etale_of_card [Algebra.FiniteType ℂ A]
    (hx : ∀ x : Points ℂ A, finrank (FractionRing A) (FractionRing C) ≤
      Nat.card {ψ : Points ℂ C // proj A C ψ = x}) : Algebra.Etale A C := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FiniteType ℂ C := .trans (S := A) inferInstance inferInstance
  have : Algebra.FinitePresentation A C :=
    Algebra.FinitePresentation.of_finiteType.mp (Algebra.FiniteType.of_restrictScalars_finiteType ℂ A C)
  suffices h : Algebra.FormallyEtale A C from { }
  refine (Algebra.etaleLocus_eq_univ_iff (R := A) (A := C)).mp (Set.eq_univ_of_forall fun Q ↦ ?_)
  obtain ⟨m, hm, hQm⟩ := Q.asIdeal.exists_le_maximal Q.isPrime.ne_top
  obtain ⟨ψ, hψ⟩ := exists_ker_eq (K := ℂ) m
  obtain ⟨δ, hδ, het⟩ := exists_etale_away_of_card (C := C) (proj A C ψ) (hx _)
  refine (Algebra.basicOpen_subset_etaleLocus_iff (R := A) (A := C) (f := algebraMap A C δ)).mpr inferInstance ?_
  intro hmem
  have h₁ : algebraMap A C δ ∈ ker ψ := by
    rw [hψ]
    exact hQm hmem
  exact hδ (mem_ker.mp h₁)

end Points

end SGA.SGA1.ExposeXII
