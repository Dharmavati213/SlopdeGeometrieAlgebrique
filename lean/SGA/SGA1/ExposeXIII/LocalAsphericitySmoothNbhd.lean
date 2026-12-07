/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.PrincipalCoveringField
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothSplit
import StacksFrontier.RingTheory.Etale.Lifting

/-!
# SGA 4 XV 2.1: a covering of the generic fibre becomes trivial near each point

Let `O` be a strictly local normal domain with separably closed fraction field `K`, and `R` a smooth `O`-algebra. Let `E` be a principal covering of the
generic fibre `R ⊗ K`, with group of order invertible in `O`. Then every point of the closed fibre of `R` has an étale neighbourhood over which `E` has a
section.

* `exists_etale_of_isPrincipalCovering`: the case where `E` has a section along a hypersurface `t = 0` through the point.
-/

universe u

open scoped TensorProduct
open IsLocalRing

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Section

variable {O : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] [IsSepClosed K]

include K

set_option maxHeartbeats 1600000 in
-- many algebra structures on the residue field of the covering
/-- Let `R` be a normal domain, étale over `O[t, x₁, …, xₙ]`, such that `R/t` is a domain, and `S` the localization of `R` at the nonzero elements of `O`. Let `E` be
a principal covering of `S` with group `G` of order invertible in `O`, and `s` a map from `E` to the fraction field of `R/t` which extends `R → R/t`. Then
every prime of `R` which contains `t` has an étale neighbourhood `R'` such that `E` maps to every `R'`-algebra in which the nonzero elements of `O` are
invertible. -/
theorem exists_etale_of_isPrincipalCovering {σ : Type} [Finite σ] {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra O R]
    [Algebra (MvPolynomial (Option σ) O) R] [IsScalarTower O (MvPolynomial (Option σ) O) R] [Algebra.Etale (MvPolynomial (Option σ) O) R]
    (t : R) (ht : t = algebraMap (MvPolynomial (Option σ) O) R (MvPolynomial.X none)) [htp : (Ideal.span {t}).IsPrime] (ht0 : t ≠ 0)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S] {E : Type u} [CommRing E] [Algebra S E]
    {G : Type*} [Group G] [Finite G] [MulSemiringAction G E] [SMulCommClass G S E] (hE : IsPrincipalCovering S E G) (hn : IsUnit (Nat.card G : O))
    {F' : Type u} [Field F'] [Algebra (R ⧸ Ideal.span {t}) F'] [IsFractionRing (R ⧸ Ideal.span {t}) F'] (s : E →+* F')
    (hs : ∀ r, s (algebraMap S E (algebraMap R S r)) = algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ r)) (𝔮 : Ideal R) [𝔮.IsPrime]
    (ht𝔮 : t ∈ 𝔮) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (𝔮' : Ideal R') (_ : 𝔮'.IsPrime),
      𝔮'.comap (algebraMap R R') = 𝔮 ∧ ∀ (T : Type u) [CommRing T] (τ : R' →+* T),
        (∀ o : O, o ≠ 0 → IsUnit (τ (algebraMap R R' (algebraMap O R o)))) →
        ∃ φ : E →+* T, ∀ r, φ (algebraMap S E (algebraMap R S r)) = τ (algebraMap R R' r) := by
  classical
  have hMP : Algebra.Smooth O (MvPolynomial (Option σ) O) := { }
  have hsmR : Algebra.Smooth O R := Algebra.Smooth.comp O (MvPolynomial (Option σ) O) R
  have hsmD : Algebra.Smooth O (R ⧸ Ideal.span {t}) := by
    subst ht
    exact Algebra.smooth_quotient_span_X_none O R
  have hdomD : IsDomain (R ⧸ Ideal.span {t}) := Ideal.Quotient.isDomain _
  have hinj : ∀ (X : Type u) [CommRing X] [IsDomain X] [Algebra O X] [Module.Flat O X], Function.Injective (algebraMap O X) := by
    intro X _ _ _ _
    rw [injective_iff_map_eq_zero]
    intro o ho
    by_contra ho0
    have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := X) (mem_nonZeroDivisors_of_ne_zero ho0)).right_eq_zero_of_smul
      (x := (1 : X)) (by rw [Algebra.smul_def, mul_one, ho])
    exact one_ne_zero h2
  have hOR : Function.Injective (algebraMap O R) := hinj R
  have hOD : Function.Injective (algebraMap O (R ⧸ Ideal.span {t})) := hinj _
  -- the fraction field of `R`
  let M := Algebra.algebraMapSubmonoid R (nonZeroDivisors O)
  have hM : M ≤ nonZeroDivisors R := by
    rintro _ ⟨o, ho, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero ho (hOR (h.trans (map_zero _).symm))
  have hdomS : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have hicS : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization (S := S) M hM
  let Q := FractionRing R
  let : Algebra S Q := IsLocalization.localizationAlgebraOfSubmonoidLe S Q M (nonZeroDivisors R) hM
  have : IsScalarTower R S Q := IsLocalization.localization_isScalarTower_of_submonoid_le S Q M (nonZeroDivisors R) hM
  have hfrS : IsFractionRing S Q := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M S Q
  -- a component of the covering on which `s` is defined
  have hEt := hE.etale
  have hEf := hE.finite
  have hEi := hE.isInvariant
  have : (RingHom.ker s).IsPrime := RingHom.ker_isPrime s
  obtain ⟨𝔢, h𝔢s, h𝔢p, h𝔢⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal S)) (q := (RingHom.ker s).under S) (RingHom.ker s) bot_le
  let E₁ := E ⧸ 𝔢
  have hdomE₁ : IsDomain E₁ := Ideal.Quotient.isDomain _
  obtain ⟨Ω, _, _, _⟩ : ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra E₁ Ω), IsFractionRing E₁ Ω :=
    ⟨FractionRing E₁, inferInstance, inferInstance, inferInstance⟩
  let q : E →+* Ω := (algebraMap E₁ Ω).comp (Ideal.Quotient.mk 𝔢)
  have hqinj : Function.Injective (q.comp (algebraMap S E)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : Ideal.Quotient.mk 𝔢 (algebraMap S E x) = 0 := IsFractionRing.injective E₁ Ω (hx.trans (map_zero _).symm)
    have h2 : algebraMap S E x ∈ 𝔢 := Ideal.Quotient.eq_zero_iff_mem.1 h1
    have h2 : x ∈ 𝔢.under S := h2
    rw [← h𝔢.over] at h2
    exact (Ideal.mem_bot).1 h2
  let : Algebra Q Ω := (IsFractionRing.lift hqinj).toAlgebra
  have hQΩ : ∀ x : S, algebraMap Q Ω (algebraMap S Q x) = q (algebraMap S E x) := fun x => IsFractionRing.lift_algebraMap hqinj x
  let : Algebra S Ω := (q.comp (algebraMap S E)).toAlgebra
  have : IsScalarTower S Q Ω := .of_algebraMap_eq fun x => (hQΩ x).symm
  let : Algebra R Ω := ((algebraMap Q Ω).comp (algebraMap R Q)).toAlgebra
  have : IsScalarTower R Q Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S Ω := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R Q Ω, IsScalarTower.algebraMap_apply R S Q, ← IsScalarTower.algebraMap_apply S Q Ω]
  have hRΩ : ∀ r : R, algebraMap R Ω r = q (algebraMap S E (algebraMap R S r)) := fun r => IsScalarTower.algebraMap_apply R S Ω r
  let qS : E →ₐ[S] Ω := { q with commutes' := fun _ => rfl }
  -- the covering of the fraction field
  let : MulSemiringAction G (Q ⊗[S] E) := tensorAction (B := S) (A := E) Q G
  have hcommQ : SMulCommClass G Q (Q ⊗[S] E) := tensorAction_smulCommClass (B := S) (A := E) Q G
  have hnS : IsUnit (Nat.card G : S) := by
    have := (hn.map (algebraMap O R)).map (algebraMap R S)
    rwa [map_natCast, map_natCast] at this
  have hEQ : IsPrincipalCovering Q (Q ⊗[S] E) G := hE.tensorProduct hnS Q
  let p : Q ⊗[S] E →ₐ[Q] Ω := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId Q Ω) qS
  have hp1 : ∀ e : E, p (1 ⊗ₜ e) = q e := fun e =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  have hEQf := hEQ.finite
  have hpsurj : Function.Surjective p := by
    intro ω
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := E₁) ω
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : q x ∈ p.range := ⟨1 ⊗ₜ x, hp1 x⟩
    have hy : q y ∈ p.range := ⟨1 ⊗ₜ y, hp1 y⟩
    have halg : IsAlgebraic Q (q y) := by
      rw [← hp1]
      exact ((Algebra.IsIntegral.isIntegral (R := Q) (1 ⊗ₜ y : Q ⊗[S] E)).map p).isAlgebraic
    have hinv : (q y)⁻¹ ∈ p.range := Subalgebra.inv_mem_of_algebraic (A := p.range) (x := ⟨q y, hy⟩) halg
    rw [div_eq_mul_inv]
    exact mul_mem hx hinv
  obtain ⟨hfd, hgal⟩ := hEQ.isGalois_of_surjective p hpsurj
  -- the automorphisms
  have haut : ∀ τ : Gal(Ω/Q), ∃ g : G, ∀ e : E, τ (q e) = q (g • e) := fun τ => by
    obtain ⟨g, hg⟩ := hEQ.exists_smul_eq p τ
    refine ⟨g, fun e => ?_⟩
    have h1 := hg (1 ⊗ₜ e)
    rwa [tensorAction_tmul, hp1, hp1] at h1
  choose γ hγ using haut
  obtain ⟨n, x, y, hxy1, hxy2⟩ := hE.exists_dual
  have hgen : ∀ τ : Gal(Ω/Q), (∀ e : E, τ (q e) = q e) → τ = 1 := by
    intro τ hτ
    refine AlgEquiv.ext fun ω => ?_
    obtain ⟨z, rfl⟩ := hpsurj ω
    rw [AlgEquiv.one_apply]
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul r e =>
      have h1 : (r ⊗ₜ[S] e : Q ⊗[S] E) = algebraMap Q _ r * (1 ⊗ₜ e) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl
      rw [h1, map_mul, map_mul, AlgHom.commutes, AlgEquiv.commutes, hp1, hτ]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  have hfree : ∀ g h : G, (∀ e : E, q (g • e) = q (h • e)) → g = h := by
    intro g h hgh
    by_contra hne
    have h1 : h⁻¹ * g ≠ 1 := fun h2 => hne (inv_mul_eq_one.1 h2).symm
    have h2 : ∑ i, q (h • x i) * q (g • y i) = 0 := by
      have h3 := congrArg q (congrArg (h • ·) (hxy2 _ h1))
      simp only [Finset.smul_sum, smul_mul', smul_smul, mul_inv_cancel_left, smul_zero, map_sum, map_mul, map_zero] at h3
      exact h3
    have h3 : ∑ i, q (h • x i) * q (h • y i) = 1 := by
      have h4 := congrArg q (congrArg (h • ·) hxy1)
      simp only [Finset.smul_sum, smul_mul', smul_one, map_sum, map_mul, map_one] at h4
      exact h4
    simp_rw [hgh] at h2
    exact one_ne_zero (h3.symm.trans h2)
  let Γ : Gal(Ω/Q) →* G :=
    { toFun := γ
      map_one' := hfree _ _ fun e => by rw [← hγ, AlgEquiv.one_apply, one_smul]
      map_mul' := fun τ τ' => hfree _ _ fun e => by rw [← hγ, AlgEquiv.mul_apply, hγ τ', hγ τ, mul_smul] }
  have hΓ : Function.Injective Γ := by
    rw [injective_iff_map_eq_one]
    intro τ hτ
    refine hgen τ fun e => ?_
    rw [hγ]
    have h1 : γ τ = 1 := hτ
    rw [h1, one_smul]
  have hnΩ : IsUnit (Nat.card Gal(Ω/Q) : O) := by
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_injective Γ hΓ
    rw [hk, Nat.cast_mul] at hn
    exact isUnit_of_mul_isUnit_left hn
  -- a multiple of the dual basis is integral over `R`
  have hqint : ∀ e : E, IsIntegral S (q e) := fun e => (Algebra.IsIntegral.isIntegral (R := S) e).map qS
  have hmult : ∀ e : E, ∃ o : O, o ≠ 0 ∧ IsIntegral R (algebraMap R Ω (algebraMap O R o) * q e) := fun e => by
    obtain ⟨⟨_, o, ho, rfl⟩, h1⟩ := (hqint e).exists_multiple_integral_of_isLocalization M _
    refine ⟨o, nonZeroDivisors.ne_zero ho, ?_⟩
    rwa [Submonoid.smul_def, Algebra.smul_def] at h1
  choose d hd0 hd using hmult
  let c₀ : O := ∏ i, (d (x i) * d (y i))
  have hc₀ : c₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hd0 _) (hd0 _)
  have hdvd : ∀ (o : O) (e : E), d e ∣ o → IsIntegral R (algebraMap R Ω (algebraMap O R o) * q e) := by
    rintro _ e ⟨k, rfl⟩
    rw [map_mul, map_mul, mul_comm (algebraMap R Ω (algebraMap O R (d e))), mul_assoc]
    exact isIntegral_algebraMap.mul (hd e)
  let a : Fin n → Ω := fun i => algebraMap R Ω (algebraMap O R c₀) * q (x i)
  let b : Fin n → Ω := fun i => algebraMap R Ω (algebraMap O R c₀) * q (y i)
  have ha : ∀ i, IsIntegral R (a i) := fun i =>
    hdvd c₀ (x i) ((dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => d (x i) * d (y i)) (Finset.mem_univ i)))
  have hb : ∀ i, IsIntegral R (b i) := fun i =>
    hdvd c₀ (y i) ((dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem (fun i => d (x i) * d (y i)) (Finset.mem_univ i)))
  have hτR : ∀ (τ : Gal(Ω/Q)) (r : R), τ (algebraMap R Ω r) = algebraMap R Ω r := fun τ r => by
    rw [IsScalarTower.algebraMap_apply R Q Ω]
    exact τ.commutes _
  have hab₁ : ∀ τ : Gal(Ω/Q), ∑ i, q (x i) * τ (q (y i)) = if τ = 1 then 1 else 0 := by
    intro τ
    split_ifs with hτ
    · subst hτ
      simp only [AlgEquiv.one_apply, ← map_mul, ← map_sum, hxy1, map_one]
    · have h1 : γ τ ≠ 1 := fun h => hτ (hgen τ fun e => by rw [hγ, h, one_smul])
      simp only [hγ, ← map_mul, ← map_sum, hxy2 _ h1, map_zero]
  have hab : ∀ τ : Gal(Ω/Q), ∑ i, a i * τ (b i) = if τ = 1 then algebraMap R Ω (algebraMap O R (c₀ * c₀)) else 0 := by
    intro τ
    have h1 : ∀ i, a i * τ (b i) = algebraMap R Ω (algebraMap O R (c₀ * c₀)) * (q (x i) * τ (q (y i))) := fun i => by
      simp only [a, b, map_mul, hτR]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum, hab₁]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  have hct : ¬ t ∣ algebraMap O R (c₀ * c₀) := by
    intro h
    refine mul_ne_zero hc₀ hc₀ (hOD ?_)
    rw [map_zero, IsScalarTower.algebraMap_apply O R (R ⧸ Ideal.span {t})]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)
  -- the map to `F'`
  have hE₁Ω : Function.Injective (algebraMap E₁ Ω) := IsFractionRing.injective E₁ Ω
  have hrange : ∀ z : integralClosure R Ω, (z : Ω) ∈ (algebraMap E₁ Ω).range := by
    intro z
    have h1 : ∀ i, ∃ r : S, algebraMap S Ω r = algebraMap Q Ω (Algebra.trace Q Ω (q (y i) * z)) := by
      intro i
      have h2 : IsIntegral S (Algebra.trace Q Ω (q (y i) * z)) := Algebra.isIntegral_trace ((hqint (y i)).mul (z.2.tower_top))
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
      exact ⟨r, by rw [IsScalarTower.algebraMap_apply S Q Ω, hr]⟩
    choose r hr using h1
    have h2 := GaloisDualBasis.mul_eq_sum_trace hab₁ (z : Ω)
    rw [one_mul] at h2
    rw [h2]
    refine sum_mem fun i _ => ?_
    rw [← hr]
    exact ⟨Ideal.Quotient.mk 𝔢 (x i * algebraMap S E (r i)), by rw [map_mul, map_mul]; rfl⟩
  obtain ⟨θ, hθ⟩ := exists_ringHom_of_forall_mem_range (integralClosure R Ω).val.toRingHom (algebraMap E₁ Ω) hE₁Ω hrange
  let s₁ : E₁ →+* F' := Ideal.Quotient.lift 𝔢 s fun e he => h𝔢s he
  have hs₁ : ∀ r : R, (s₁.comp θ) (algebraMap R _ r) = algebraMap (R ⧸ Ideal.span {t}) F' (Ideal.Quotient.mk _ r) := by
    intro r
    have h1 : θ (algebraMap R _ r) = Ideal.Quotient.mk 𝔢 (algebraMap S E (algebraMap R S r)) := hE₁Ω (by
      rw [hθ]
      exact hRΩ r)
    rw [RingHom.comp_apply, h1, ← hs]
    rfl
  obtain ⟨R', _, _, hEt', 𝔮', h𝔮', hc𝔮', hφ⟩ := exists_etale_of_splits (K := K) t ht ht0 a b (c₀ * c₀) hct
    (fun τ => by convert! hab τ) ha hb hnΩ (s₁.comp θ) hs₁ 𝔮 ht𝔮
  refine ⟨R', inferInstance, inferInstance, hEt', 𝔮', h𝔮', hc𝔮', fun T _ τ hτ => ?_⟩
  obtain ⟨φ₀, hφ₀⟩ := hφ T τ (hτ _ (mul_ne_zero hc₀ hc₀))
  -- invert the elements of `O`
  let I := integralClosure R Ω
  let MI : Submonoid I := Algebra.algebraMapSubmonoid I M
  let Loc := Localization MI
  let lam : Loc →+* T := IsLocalization.lift (M := MI) (g := φ₀) (by
    rintro ⟨_, _, ⟨o, ho, rfl⟩, rfl⟩
    change IsUnit (φ₀ (algebraMap R I (algebraMap O R o)))
    rw [hφ₀]
    exact hτ o (nonZeroDivisors.ne_zero ho))
  have hlam : ∀ z : I, lam (algebraMap I Loc z) = φ₀ z := fun z => IsLocalization.lift_eq _ z
  have hunitΩ : ∀ z : MI, IsUnit (I.val.toRingHom z) := by
    rintro ⟨_, _, ⟨o, ho, rfl⟩, rfl⟩
    change IsUnit (algebraMap R Ω (algebraMap O R o))
    refine isUnit_iff_ne_zero.2 fun h0 => nonZeroDivisors.ne_zero ho (hOR (IsFractionRing.injective R Q ((algebraMap Q Ω).injective ?_)))
    rw [← IsScalarTower.algebraMap_apply R Q Ω, h0, map_zero, map_zero, map_zero]
  let κ : Loc →+* Ω := IsLocalization.lift hunitΩ
  have hκ : ∀ z : I, κ (algebraMap I Loc z) = z := fun z => IsLocalization.lift_eq hunitΩ z
  have hκinj : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨w, m⟩, hw⟩ := IsLocalization.surj MI z
    have h1 : ((w : I) : Ω) = 0 := by rw [← hκ, ← hw, map_mul, hz, zero_mul]
    have h2 : w = 0 := Subtype.ext h1
    simp only [h2, map_zero] at hw
    exact (IsLocalization.map_units Loc m).mul_left_eq_zero.1 hw
  obtain ⟨ψ, hψ⟩ := exists_ringHom_of_forall_mem_range q κ hκinj fun e => by
    let z : I := ⟨_, hd e⟩
    let m : MI := ⟨algebraMap R I (algebraMap O R (d e)), _, ⟨d e, mem_nonZeroDivisors_of_ne_zero (hd0 e), rfl⟩, rfl⟩
    refine ⟨IsLocalization.mk' Loc z m, ?_⟩
    have h1 := congrArg κ (IsLocalization.mk'_spec Loc z m)
    rw [map_mul, hκ, hκ] at h1
    have h2 : ((m : I) : Ω) = algebraMap R Ω (algebraMap O R (d e)) := rfl
    have h3 : (z : Ω) = algebraMap R Ω (algebraMap O R (d e)) * q e := rfl
    rw [h2, h3, mul_comm] at h1
    exact (hunitΩ m).mul_left_cancel h1
  refine ⟨lam.comp ψ, fun r => ?_⟩
  have h1 : ψ (algebraMap S E (algebraMap R S r)) = algebraMap I Loc (algebraMap R I r) := hκinj (by
    rw [hψ, hκ]
    exact (hRΩ r).symm)
  rw [RingHom.comp_apply, h1, hlam, hφ₀]

end Section

section Shrink

/-- A smooth algebra over a normal domain is a domain near each point. -/
theorem exists_isDomain_away {O R : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [CommRing R] [Algebra O R] [Algebra.Smooth O R]
    (𝔮 : Ideal R) [𝔮.IsPrime] : ∃ f ∉ 𝔮, IsDomain (Localization.Away f) := by
  classical
  have hloc : ∀ (Q : Ideal R) [Q.IsPrime], IsDomain (Localization.AtPrime Q) := fun Q _ =>
    (ExposeII.isDomain_and_isIntegrallyClosed_localization_of_smooth (A := O) Q).1
  have hred : IsReduced R := isReduced_ofLocalizationMaximal R fun Q hQ =>
    have := hQ.isPrime
    have := hloc Q
    inferInstance
  -- the minimal primes are finitely many
  let K := FractionRing O
  let S := R ⊗[O] K
  have hnoeth : IsNoetherianRing S := by
    have h1 : IsNoetherianRing (K ⊗[O] R) := Algebra.FiniteType.isNoetherianRing K _
    exact isNoetherianRing_of_ringEquiv (K ⊗[O] R) (Algebra.TensorProduct.comm O K R).toRingEquiv
  let M := Algebra.algebraMapSubmonoid R (nonZeroDivisors O)
  have hlocS : IsLocalization M S := inferInstance
  have hfin : (minimalPrimes R).Finite := by
    refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing S ⊥).image (Ideal.comap (algebraMap R S))).subset fun P hP => ?_
    have hPp : P.IsPrime := hP.1.1
    obtain ⟨P', hP', hP'p, hP'0⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal O)) (q := P.under O) P bot_le
    obtain rfl : P' = P := le_antisymm hP' (hP.2 ⟨hP'p, bot_le⟩ hP')
    have hdisj : Disjoint (M : Set R) (P' : Set R) := by
      rw [Set.disjoint_left]
      rintro _ ⟨o, ho, rfl⟩ hmem
      have h1 : o ∈ P'.under O := hmem
      rw [← hP'0.over] at h1
      exact nonZeroDivisors.ne_zero ho h1
    have hmp := IsLocalization.isPrime_of_isPrime_disjoint M S P' hPp hdisj
    have hmu : (P'.map (algebraMap R S)).comap (algebraMap R S) = P' := IsLocalization.under_map_of_isPrime_disjoint M S hPp hdisj
    refine ⟨P'.map (algebraMap R S), ⟨⟨hmp, bot_le⟩, fun J hJ hJP => ?_⟩, hmu⟩
    have hJp := hJ.1
    have h1 : J.comap (algebraMap R S) ≤ P' := (Ideal.comap_mono hJP).trans hmu.le
    have h2 : P' ≤ J.comap (algebraMap R S) := hP.2 ⟨Ideal.comap_isPrime _ _, bot_le⟩ h1
    exact Ideal.map_le_iff_le_comap.2 h2
  -- only one of them is contained in `𝔮`
  let P₀ : Ideal R := (⊥ : Ideal (Localization.AtPrime 𝔮)).comap (algebraMap R _)
  have hP₀p : P₀.IsPrime := by
    have := hloc 𝔮
    exact Ideal.comap_isPrime _ _
  have huniq : ∀ P ∈ minimalPrimes R, P ≤ 𝔮 → P = P₀ := by
    intro P hP hle
    have hPp : P.IsPrime := hP.1.1
    have hdisj : Disjoint (𝔮.primeCompl : Set R) (P : Set R) := by
      rw [Set.disjoint_left]
      exact fun r hr hr' => hr (hle hr')
    have hmu : (P.map (algebraMap R (Localization.AtPrime 𝔮))).comap (algebraMap R _) = P :=
      IsLocalization.under_map_of_isPrime_disjoint 𝔮.primeCompl _ hPp hdisj
    have h1 : P₀ ≤ P := (Ideal.comap_mono bot_le).trans hmu.le
    exact le_antisymm (hP.2 ⟨hP₀p, bot_le⟩ h1) h1
  have hex : ∀ P : Ideal R, ∃ f : R, f ∉ 𝔮 ∧ (P ∈ minimalPrimes R → P ≠ P₀ → f ∈ P) := by
    intro P
    by_cases h : P ∈ minimalPrimes R ∧ P ≠ P₀
    · obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 fun hle => h.2 (huniq P h.1 hle)
      exact ⟨f, hf', fun _ _ => hf⟩
    · exact ⟨1, (Ideal.ne_top_iff_one _).1 (Ideal.IsPrime.ne_top inferInstance), fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose f hf hfP using hex
  let g := ∏ P ∈ hfin.toFinset, f P
  have hg : g ∉ 𝔮 := fun h => by
    obtain ⟨P, -, hP⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
    exact hf P hP
  have hP₀𝔮 : P₀ ≤ 𝔮 := by
    have h1 := Ideal.comap_mono (f := algebraMap R (Localization.AtPrime 𝔮)) (bot_le (a := maximalIdeal (Localization.AtPrime 𝔮)))
    exact h1.trans (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime 𝔮) 𝔮).le
  have hkill : ∀ r ∈ P₀, g * r = 0 := by
    intro r hr
    have h1 : g * r ∈ sInf (minimalPrimes R) := by
      rw [Submodule.mem_sInf]
      intro P hP
      by_cases h : P = P₀
      · rw [h]
        exact P₀.mul_mem_left _ hr
      · refine Ideal.mul_mem_right _ (P : Ideal R) (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f (hfin.mem_toFinset.2 hP)) (hfP P hP h))
    have h2 : sInf (minimalPrimes R) = nilradical R := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes]
      rfl
    rw [h2, nilradical_eq_zero] at h1
    exact h1
  refine ⟨g, hg, ?_⟩
  let L := Localization.Away g
  have hgL : IsUnit (algebraMap R L g) := IsLocalization.Away.algebraMap_isUnit g
  have hnz : ∀ r : R, algebraMap R L r = 0 ↔ r ∈ P₀ := by
    intro r
    constructor
    · intro h
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) L r).1 h
      have h1 : g ^ k * r ∈ P₀ := by
        have e : g ^ k * r = 0 := hk
        rw [e]
        exact zero_mem _
      exact (hP₀p.mem_or_mem h1).resolve_left fun h2 => hg (hP₀𝔮 (hP₀p.mem_of_pow_mem k h2))
    · intro h
      have h1 := congrArg (algebraMap R L) (hkill r h)
      rw [map_mul, map_zero] at h1
      exact (hgL.mul_right_eq_zero).1 h1
  have hnt : Nontrivial L := ⟨0, 1, fun h => by
    have h1 : (1 : R) ∈ P₀ := (hnz 1).1 (by rw [map_one, h])
    exact hP₀p.ne_top ((Ideal.eq_top_iff_one _).2 h1)⟩
  have hdiv : NoZeroDivisors L := ⟨fun {x y} hxy => by
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) x
    obtain ⟨⟨b, u⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) y
    have hs : IsUnit (algebraMap R L s) := IsLocalization.map_units L s
    have hu : IsUnit (algebraMap R L u) := IsLocalization.map_units L u
    have h1 : algebraMap R L (a * b) = 0 := by
      rw [map_mul, ← ha, ← hb, mul_mul_mul_comm, hxy, zero_mul]
    rcases hP₀p.mem_or_mem ((hnz _).1 h1) with h | h
    · left
      have h2 := (hnz a).2 h
      rw [← ha] at h2
      exact (hs.mul_left_eq_zero).1 h2
    · right
      have h2 := (hnz b).2 h
      rw [← hb] at h2
      exact (hu.mul_left_eq_zero).1 h2⟩
  exact NoZeroDivisors.to_isDomain _

/-- Let `R` and `R/t` be smooth over a normal domain. An étale neighbourhood `D'` of a point of `R/t` extends to an étale neighbourhood `R₂` of the same point of
`R`, such that `R₂` and `R₂/t` are domains. -/
theorem exists_domain_lift {O R : Type u} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [CommRing R] [Algebra O R] [Algebra.Smooth O R] (t : R)
    [Algebra.Smooth O (R ⧸ Ideal.span {t})] (D' : Type u) [CommRing D'] [Algebra (R ⧸ Ideal.span {t}) D'] [Algebra.Etale (R ⧸ Ideal.span {t}) D']
    (𝔮' : Ideal D') [𝔮'.IsPrime] :
    ∃ (R₂ : Type u) (_ : CommRing R₂) (_ : IsDomain R₂) (_ : Algebra R R₂) (_ : Algebra.Etale R R₂) (_ : (Ideal.span {algebraMap R R₂ t}).IsPrime)
      (𝔮₂ : Ideal R₂) (_ : 𝔮₂.IsPrime) (π : D' →+* R₂ ⧸ Ideal.span {algebraMap R R₂ t}),
      (∀ r, π (algebraMap (R ⧸ Ideal.span {t}) D' (Ideal.Quotient.mk _ r)) = Ideal.Quotient.mk _ (algebraMap R R₂ r)) ∧
      𝔮₂.comap (algebraMap R R₂) = (𝔮'.comap (algebraMap (R ⧸ Ideal.span {t}) D')).comap (Ideal.Quotient.mk _) ∧ algebraMap R R₂ t ∈ 𝔮₂ := by
  let D := R ⧸ Ideal.span {t}
  let : Algebra R D' := ((algebraMap D D').comp (algebraMap R D)).toAlgebra
  have : IsScalarTower R D D' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨C, _, _, _, ψ, hψ, hker⟩ := etale_lift_along_surjection R D D' Ideal.Quotient.mk_surjective
  have hker' : RingHom.ker (ψ : C →+* D') = Ideal.span {algebraMap R C t} := by
    rw [hker]
    have h1 : RingHom.ker (algebraMap R D) = Ideal.span {t} := Ideal.mk_ker
    rw [h1, Ideal.map_span, Set.image_singleton]
  -- make `D'` a domain
  let : Algebra O D' := ((algebraMap D D').comp (algebraMap O D)).toAlgebra
  have : IsScalarTower O D D' := .of_algebraMap_eq fun _ => rfl
  have hsmD' : Algebra.Smooth O D' := Algebra.Smooth.comp O D D'
  obtain ⟨g', hg', hdomD'⟩ := exists_isDomain_away (O := O) 𝔮'
  obtain ⟨g, rfl⟩ := hψ g'
  let C₁ := Localization.Away g
  let D₁ := Localization.Away (ψ g)
  let M : Submonoid C := Submonoid.powers g
  let M' : Submonoid D' := Submonoid.powers (ψ g)
  have hMM : M.map (ψ : C →+* D') = M' := Submonoid.map_powers _ _
  let ψ₁ : C₁ →+* D₁ := IsLocalization.map D₁ (ψ : C →+* D') (Submonoid.map_le_iff_le_comap.1 hMM.le)
  have hψ₁ : ∀ x : C, ψ₁ (algebraMap C C₁ x) = algebraMap D' D₁ (ψ x) := fun x => IsLocalization.map_eq _ x
  have hker₁ : RingHom.ker ψ₁ = Ideal.span {algebraMap R C₁ t} := by
    have h1 := IsLocalization.ker_map (M := M) (S := C₁) (Q := D₁) (T := M') (g := (ψ : C →+* D')) hMM
    rw [hker', Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply R C C₁] at h1
    exact h1
  have hprime₁ : (Ideal.span {algebraMap R C₁ t}).IsPrime := hker₁ ▸ RingHom.ker_isPrime ψ₁
  -- the prime of `C₁`
  let 𝔮C : Ideal C := 𝔮'.comap (ψ : C →+* D')
  have h𝔮C : 𝔮C.IsPrime := Ideal.comap_isPrime _ _
  have hdisj : Disjoint (M : Set C) (𝔮C : Set C) := (Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hg'
  have hp₁ : (𝔮C.map (algebraMap C C₁)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M C₁ 𝔮C h𝔮C hdisj
  have hu₁ : (𝔮C.map (algebraMap C C₁)).under C = 𝔮C := IsLocalization.under_map_of_isPrime_disjoint M C₁ h𝔮C hdisj
  let 𝔮₁ : Ideal C₁ := 𝔮C.map (algebraMap C C₁)
  -- make `C₁` a domain
  have hEt₁ : Algebra.Etale R C₁ := Algebra.Etale.comp R C C₁
  let : Algebra O C₁ := ((algebraMap R C₁).comp (algebraMap O R)).toAlgebra
  have : IsScalarTower O R C₁ := .of_algebraMap_eq fun _ => rfl
  have hsm₁ : Algebra.Smooth O C₁ := Algebra.Smooth.comp O R C₁
  obtain ⟨f, hf, hdom⟩ := exists_isDomain_away (O := O) 𝔮₁
  let R₂ := Localization.Away f
  have hEt₂ : Algebra.Etale R R₂ := Algebra.Etale.comp R C₁ R₂
  have htC : algebraMap R C t ∈ 𝔮C := by
    have h1 : algebraMap R C t ∈ RingHom.ker (ψ : C →+* D') := hker' ▸ Ideal.mem_span_singleton_self _
    change ψ (algebraMap R C t) ∈ 𝔮'
    have h2 : ψ (algebraMap R C t) = 0 := h1
    rw [h2]
    exact zero_mem _
  have ht₁ : algebraMap R C₁ t ∈ 𝔮₁ := by
    rw [IsScalarTower.algebraMap_apply R C C₁]
    exact Ideal.mem_map_of_mem _ htC
  have hdisj₂ : Disjoint (Submonoid.powers f : Set C₁) (𝔮₁ : Set C₁) := (Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hf
  have hp₂ : (𝔮₁.map (algebraMap C₁ R₂)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) R₂ 𝔮₁ hp₁ hdisj₂
  have hu₂ : (𝔮₁.map (algebraMap C₁ R₂)).under C₁ = 𝔮₁ := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) R₂ hp₁ hdisj₂
  have hprime₂ : (Ideal.span {algebraMap R R₂ t}).IsPrime := by
    have h1 : (Ideal.span {algebraMap R C₁ t}).map (algebraMap C₁ R₂) = Ideal.span {algebraMap R R₂ t} := by
      rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply R C₁ R₂]
    rw [← h1]
    refine IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) R₂ _ hprime₁ (hdisj₂.mono_right ?_)
    exact (Ideal.span_singleton_le_iff_mem _).2 ht₁
  -- the map from `D'`
  let χ : C →+* R₂ ⧸ Ideal.span {algebraMap R R₂ t} := (Ideal.Quotient.mk _).comp ((algebraMap C₁ R₂).comp (algebraMap C C₁))
  have hχ : ∀ x ∈ RingHom.ker (ψ : C →+* D'), χ x = 0 := by
    intro x hx
    rw [hker', Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [map_mul, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R C C₁, ← IsScalarTower.algebraMap_apply R C₁ R₂]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let π : D' →+* R₂ ⧸ Ideal.span {algebraMap R R₂ t} := (ψ : C →+* D').liftOfSurjective hψ ⟨χ, hχ⟩
  have hπ : ∀ x : C, π (ψ x) = χ x := fun x => RingHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨R₂, inferInstance, hdom, inferInstance, hEt₂, hprime₂, 𝔮₁.map (algebraMap C₁ R₂), hp₂, π, fun r => ?_, ?_, ?_⟩
  · have h1 : algebraMap D D' (Ideal.Quotient.mk _ r) = ψ (algebraMap R C r) := (ψ.commutes r).symm
    rw [h1, hπ]
    change Ideal.Quotient.mk _ (algebraMap C₁ R₂ (algebraMap C C₁ (algebraMap R C r))) = _
    rw [← IsScalarTower.algebraMap_apply R C C₁, ← IsScalarTower.algebraMap_apply R C₁ R₂]
  · rw [IsScalarTower.algebraMap_eq R C₁ R₂, ← Ideal.comap_comap]
    change Ideal.comap (algebraMap R C₁) ((𝔮₁.map (algebraMap C₁ R₂)).under C₁) = _
    rw [hu₂, IsScalarTower.algebraMap_eq R C C₁, ← Ideal.comap_comap]
    change Ideal.comap (algebraMap R C) ((𝔮C.map (algebraMap C C₁)).under C) = _
    rw [hu₁, Ideal.comap_comap, Ideal.comap_comap]
    congr 1
    exact ψ.comp_algebraMap
  · rw [IsScalarTower.algebraMap_apply R C₁ R₂]
    exact Ideal.mem_map_of_mem _ ht₁

end Shrink

end SGA.SGA1.ExposeXIII
