/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.HenselianLifting
import SGA.Foundations.StrictlyHenselianLift
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothNbhd

/-!
# SGA 4 XV 2.1: induction on the number of coordinates

Let `O` be a strictly henselian normal domain with separably closed fraction field `K`, `R` an étale algebra over `O[x₁, …, xₙ]`, and `𝔮` a prime of `R` which contains
the maximal ideal of `O` and the `xᵢ`. Every principal covering of `R ⊗ K`, with group of order invertible in `O`, gets a section on an étale neighbourhood of `𝔮`
(`hasEtaleSection_of_etale_mvPolynomial`).

For `n = 0` there is a map from `R` to `O`, since `O` is strictly henselian, and every étale covering of `K` is trivial. For `n + 1`, the covering has a section on an
étale neighbourhood of `𝔮` in the hypersurface `t = 0`, where `t` is one of the coordinates. This neighbourhood extends to `R` (`exists_domain_lift`), and
`exists_etale_of_isPrincipalCovering` applies.
-/

universe u

open scoped TensorProduct
open IsLocalRing

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- Let `E` be an algebra over `S`, the localization of `R` at the nonzero elements of `O`. We say that `E` has a section near `𝔮` if there is an étale neighbourhood `R'` of
`𝔮` such that `E` maps to every `R'`-algebra in which the nonzero elements of `O` are invertible. -/
def HasEtaleSection (O : Type u) [CommRing O] {R : Type u} [CommRing R] [Algebra O R] (S : Type u) [CommRing S] [Algebra R S] (E : Type u) [CommRing E]
    [Algebra S E] (𝔮 : Ideal R) : Prop :=
  ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (𝔮' : Ideal R') (_ : 𝔮'.IsPrime),
    𝔮'.comap (algebraMap R R') = 𝔮 ∧ ∀ (T : Type u) [CommRing T] (τ : R' →+* T),
      (∀ o : O, o ≠ 0 → IsUnit (τ (algebraMap R R' (algebraMap O R o)))) →
      ∃ φ : E →+* T, ∀ r, φ (algebraMap S E (algebraMap R S r)) = τ (algebraMap R R' r)

section

variable {O : Type u} [CommRing O] [IsDomain O] (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] [IsSepClosed K]

include K

omit [IsDomain O] in
/-- The case of relative dimension zero. -/
theorem hasEtaleSection_of_etale [IsStrictlyHenselian O] {R : Type u} [CommRing R] [Algebra O R] [Algebra.Etale O R] (𝔮 : Ideal R) [𝔮.IsPrime]
    (h𝔮 : maximalIdeal O ≤ 𝔮.comap (algebraMap O R)) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S] {E : Type u} [CommRing E] [Algebra S E] {G : Type u} [Group G] [Finite G]
    [MulSemiringAction G E] [SMulCommClass G S E] (hE : IsPrincipalCovering S E G) (hn : IsUnit (Nat.card G : O)) : HasEtaleSection O S E 𝔮 := by
  let k := ResidueField O
  -- the point of `R` over the residue field of `O`
  let Ω := 𝔮.ResidueField
  let α : R →+* Ω := algebraMap R Ω
  have hα : ∀ r, α r = 0 ↔ r ∈ 𝔮 := fun r => Ideal.algebraMap_residueField_eq_zero
  have hαm : ∀ o ∈ maximalIdeal O, (α.comp (algebraMap O R)) o = 0 := fun o ho => (hα _).2 (h𝔮 ho)
  let β : k →+* Ω := Ideal.Quotient.lift (maximalIdeal O) (α.comp (algebraMap O R)) hαm
  let : Algebra k Ω := β.toAlgebra
  let : Algebra O Ω := (α.comp (algebraMap O R)).toAlgebra
  have : IsScalarTower O k Ω := .of_algebraMap_eq fun _ => rfl
  have hex : ∀ r, ∃ x : k, algebraMap k Ω x = α r := fun r => by
    let α' : R →ₐ[O] Ω := { α with commutes' := fun _ => rfl }
    let χ : k ⊗[O] R →ₐ[k] Ω := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k Ω) α'
    obtain ⟨x, hx⟩ := AlgHom.mem_range_algebraMap_of_etale_of_isSepClosed χ (1 ⊗ₜ r)
    refine ⟨x, hx.trans ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_)⟩
    rw [map_one, one_mul]
    rfl
  obtain ⟨t, ht⟩ := exists_ringHom_of_forall_mem_range α (algebraMap k Ω) (algebraMap k Ω).injective hex
  let t' : R →ₐ[O] k := { t with commutes' := fun o => (algebraMap k Ω).injective ((ht _).trans rfl) }
  obtain ⟨φ, hφ⟩ := HenselianLocalRing.exists_algHom_lift t'
  have hφ' : ∀ r, residue O (φ r) = t r := fun r => DFunLike.congr_fun hφ r
  -- `O` is an étale neighbourhood
  let : Algebra R O := φ.toRingHom.toAlgebra
  have hRO : ∀ r, algebraMap R O r = φ r := fun _ => rfl
  have : IsScalarTower O R O := .of_algebraMap_eq fun o => (φ.commutes o).symm
  have hfe : Algebra.FormallyEtale R O := Algebra.FormallyEtale.of_restrictScalars (R := O)
  have hfp : Algebra.FinitePresentation R O := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation O R O
  have hEt : Algebra.Etale R O := ⟨hfe, hfp⟩
  refine ⟨O, inferInstance, inferInstance, hEt, maximalIdeal O, inferInstance, ?_, fun T _ τ hτ => ?_⟩
  · ext r
    rw [Ideal.mem_comap, hRO, ← residue_eq_zero_iff, hφ', ← hα, ← ht, map_eq_zero (algebraMap k Ω)]
  -- the covering of `K`
  let κ : R →+* K := (algebraMap O K).comp φ.toRingHom
  have hκunit : ∀ m : Algebra.algebraMapSubmonoid R (nonZeroDivisors O), IsUnit (κ m) := by
    rintro ⟨_, o, ho, rfl⟩
    have h1 : κ (algebraMap O R o) = algebraMap O K o := congrArg (algebraMap O K) (φ.commutes o)
    rw [h1]
    exact IsLocalization.map_units K (⟨o, ho⟩ : nonZeroDivisors O)
  let : Algebra S K := (IsLocalization.lift hκunit).toAlgebra
  have hSK : ∀ r, algebraMap S K (algebraMap R S r) = κ r := fun r => IsLocalization.lift_eq hκunit r
  let : MulSemiringAction G (K ⊗[S] E) := tensorAction (B := S) (A := E) K G
  have hcommK : SMulCommClass G K (K ⊗[S] E) := tensorAction_smulCommClass (B := S) (A := E) K G
  have hnS : IsUnit (Nat.card G : S) := by
    have := (hn.map (algebraMap O R)).map (algebraMap R S)
    rwa [map_natCast, map_natCast] at this
  have hEK : IsPrincipalCovering K (K ⊗[S] E) G := hE.tensorProduct hnS K
  have : Nontrivial (K ⊗[S] E) := hEK.injective.nontrivial
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (K ⊗[S] E)
  let Λ := (K ⊗[S] E) ⧸ 𝔪
  let : Field Λ := Ideal.Quotient.field 𝔪
  obtain ⟨_, _⟩ := hEK.isGalois_of_surjective (Ideal.Quotient.mkₐ K 𝔪) (Ideal.Quotient.mkₐ_surjective K 𝔪)
  have hbij : Function.Bijective (algebraMap K Λ) := ⟨(algebraMap K Λ).injective, IsSepClosed.algebraMap_surjective K Λ⟩
  let ρ : K ⊗[S] E →+* K := ((RingEquiv.ofBijective (algebraMap K Λ) hbij).symm : Λ →+* K).comp (Ideal.Quotient.mk 𝔪)
  have hρ : ∀ x : K, ρ (algebraMap K _ x) = x := fun x => (RingEquiv.ofBijective (algebraMap K Λ) hbij).symm_apply_apply x
  -- the map to `T`
  let lam : K →+* T := IsLocalization.lift (M := nonZeroDivisors O) (g := τ) (by
    rintro ⟨o, ho⟩
    have h1 := hτ o (nonZeroDivisors.ne_zero ho)
    rwa [hRO, φ.commutes] at h1)
  have hlam : ∀ o : O, lam (algebraMap O K o) = τ o := fun o => IsLocalization.lift_eq _ o
  refine ⟨(lam.comp ρ).comp (Algebra.TensorProduct.includeRight : E →ₐ[S] K ⊗[S] E).toRingHom, fun r => ?_⟩
  change lam (ρ ((Algebra.TensorProduct.includeRight : E →ₐ[S] K ⊗[S] E) (algebraMap S E (algebraMap R S r)))) = τ (φ r)
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S K (K ⊗[S] E), hρ, hSK]
  exact hlam (φ r)

end

section Step

/-- The polynomials in the other variables, modulo the variable `none`. -/
theorem bijective_mk_rename_some {σ : Type} (A : Type u) [CommRing A] :
    Function.Bijective ((Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X none : MvPolynomial (Option σ) A)})).comp
      (MvPolynomial.rename (R := A) (some : σ → Option σ)).toRingHom) := by
  let I : Ideal (MvPolynomial (Option σ) A) := Ideal.span {MvPolynomial.X none}
  let g : MvPolynomial (Option σ) A →ₐ[A] MvPolynomial σ A := MvPolynomial.aeval fun i => i.elim 0 MvPolynomial.X
  have hg : ∀ x ∈ I, g x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [map_mul, MvPolynomial.aeval_X]
    exact zero_mul _
  let g' : MvPolynomial (Option σ) A ⧸ I →+* MvPolynomial σ A := Ideal.Quotient.lift I g.toRingHom hg
  have h1 : ∀ p : MvPolynomial σ A, g (MvPolynomial.rename some p) = p := fun p => by
    rw [MvPolynomial.aeval_rename]
    exact MvPolynomial.aeval_X_left_apply p
  refine ⟨fun p q hpq => ?_, fun z => ?_⟩
  · have h2 := congrArg g' hpq
    exact (h1 p).symm.trans (h2.trans (h1 q))
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C a, congrArg (Ideal.Quotient.mk I) (MvPolynomial.rename_C _ _)⟩
    | add p q hp hq =>
      obtain ⟨p', hp⟩ := hp
      obtain ⟨q', hq⟩ := hq
      exact ⟨p' + q', by rw [map_add, hp, hq, map_add]⟩
    | mul_X p i hp =>
      obtain ⟨p', hp⟩ := hp
      cases i with
      | none =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))).symm
      | some i =>
        refine ⟨p' * MvPolynomial.X i, ?_⟩
        rw [map_mul, hp, map_mul]
        exact congrArg (Ideal.Quotient.mk I p * ·) (congrArg (Ideal.Quotient.mk I) (MvPolynomial.rename_X _ _))

/-- Let `R` be étale over `A[t, x₁, …, xₙ]`. Then `R/t` is étale over `A[x₁, …, xₙ]`. -/
theorem etale_quotient_span_X_none {σ : Type} (A R : Type u) [CommRing A] [CommRing R] [Algebra (MvPolynomial (Option σ) A) R]
    [Algebra.Etale (MvPolynomial (Option σ) A) R] (t : R) (ht : t = algebraMap (MvPolynomial (Option σ) A) R (MvPolynomial.X none)) :
    ((Ideal.Quotient.mk (Ideal.span {t})).comp ((algebraMap (MvPolynomial (Option σ) A) R).comp
      (MvPolynomial.rename (R := A) (some : σ → Option σ)).toRingHom)).Etale := by
  let P := MvPolynomial (Option σ) A
  let I : Ideal P := Ideal.span {MvPolynomial.X none}
  have hmap : I.map (algebraMap P R) = Ideal.span {t} := by rw [Ideal.map_span, Set.image_singleton, ← ht]
  let f : P ⧸ I →+* R ⧸ Ideal.span {t} := Ideal.quotientMap (Ideal.span {t}) (algebraMap P R) (Ideal.map_le_iff_le_comap.1 hmap.le)
  let : Algebra (P ⧸ I) (R ⧸ Ideal.span {t}) := f.toAlgebra
  have : IsScalarTower P (P ⧸ I) (R ⧸ Ideal.span {t}) := .of_algebraMap_eq fun _ => rfl
  have e : (R ⧸ I.map (algebraMap P R)) ≃ₐ[R] R ⊗[P] (P ⧸ I) := Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I
  let e₁ : (P ⧸ I) ⊗[P] R ≃ₐ[P] (R ⧸ Ideal.span {t}) :=
    (Algebra.TensorProduct.comm P (P ⧸ I) R).trans ((e.symm.restrictScalars P).trans ((Ideal.quotientEquivAlgOfEq R hmap).restrictScalars P))
  have h1 : ∀ z : P ⧸ I, e₁ (algebraMap (P ⧸ I) _ z) = algebraMap (P ⧸ I) _ z := fun z => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h2 : algebraMap (P ⧸ I) ((P ⧸ I) ⊗[P] R) (Ideal.Quotient.mk I p) = algebraMap P _ p := rfl
    rw [h2, AlgEquiv.commutes]
    rfl
  have h2 : Algebra.Etale (P ⧸ I) (R ⧸ Ideal.span {t}) :=
    Algebra.Etale.of_equiv (A := (P ⧸ I) ⊗[P] R) (AlgEquiv.ofRingEquiv (f := e₁.toRingEquiv) h1)
  have h3 : f.Etale := RingHom.etale_algebraMap.2 h2
  have h4 := RingHom.Etale.of_bijective (bijective_mk_rename_some (σ := σ) A)
  have h5 : (f.comp ((Ideal.Quotient.mk I).comp (MvPolynomial.rename (R := A) (some : σ → Option σ)).toRingHom)).Etale :=
    RingHom.Etale.stableUnderComposition _ _ h4 h3
  exact h5

/-- The base change of a covering `E` of the generic fibre of `R` to an `R`-algebra `D`: a covering `E'` of the generic fibre of `D`, with a map from `E`. A map from
`E'` is given by a map from `E` and a map from `D` which agree on `R`. -/
theorem exists_covering_baseChange {O R D : Type u} [CommRing O] [IsDomain O] [CommRing R] [CommRing D] [Algebra O R] [Algebra O D] [Algebra R D]
    [IsScalarTower O R D] (S : Type u) [CommRing S] [Algebra R S] [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S] {E : Type u} [CommRing E]
    [Algebra S E] {G : Type u} [Group G] [Finite G] [MulSemiringAction G E] [SMulCommClass G S E] (hE : IsPrincipalCovering S E G)
    (hn : IsUnit (Nat.card G : O)) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra D S') (_ : IsLocalization (Algebra.algebraMapSubmonoid D (nonZeroDivisors O)) S') (E' : Type u) (_ : CommRing E')
      (_ : Algebra S' E') (_ : MulSemiringAction G E') (_ : SMulCommClass G S' E') (ε : E →+* E'), IsPrincipalCovering S' E' G ∧
      (∀ r, ε (algebraMap S E (algebraMap R S r)) = algebraMap S' E' (algebraMap D S' (algebraMap R D r))) ∧
      ∀ (T : Type u) [CommRing T] (s : E →+* T) (κ : D →+* T), (∀ o : O, o ≠ 0 → IsUnit (κ (algebraMap O D o))) →
        (∀ r, s (algebraMap S E (algebraMap R S r)) = κ (algebraMap R D r)) →
        ∃ s' : E' →+* T, ∀ d, s' (algebraMap S' E' (algebraMap D S' d)) = κ d := by
  let MR := Algebra.algebraMapSubmonoid R (nonZeroDivisors O)
  let MD := Algebra.algebraMapSubmonoid D (nonZeroDivisors O)
  let S' := Localization MD
  have hunit : ∀ m : MR, IsUnit (((algebraMap D S').comp (algebraMap R D)) m) := by
    rintro ⟨_, o, ho, rfl⟩
    have h1 : ((algebraMap D S').comp (algebraMap R D)) (algebraMap O R o) = algebraMap D S' (algebraMap O D o) := by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply O R D]
    rw [h1]
    exact IsLocalization.map_units S' (⟨algebraMap O D o, o, ho, rfl⟩ : MD)
  let : Algebra S S' := (IsLocalization.lift hunit).toAlgebra
  have hSS' : ∀ r, algebraMap S S' (algebraMap R S r) = algebraMap D S' (algebraMap R D r) := fun r => IsLocalization.lift_eq hunit r
  have hnS : IsUnit (Nat.card G : S) := by
    have := (hn.map (algebraMap O R)).map (algebraMap R S)
    rwa [map_natCast, map_natCast] at this
  let : MulSemiringAction G (S' ⊗[S] E) := tensorAction (B := S) (A := E) S' G
  have hcomm : SMulCommClass G S' (S' ⊗[S] E) := tensorAction_smulCommClass (B := S) (A := E) S' G
  refine ⟨S', inferInstance, inferInstance, inferInstance, S' ⊗[S] E, inferInstance, inferInstance, inferInstance, hcomm,
    (Algebra.TensorProduct.includeRight : E →ₐ[S] S' ⊗[S] E).toRingHom, hE.tensorProduct hnS S', fun r => ?_, fun T _ s κ hκ hsκ => ?_⟩
  · change (Algebra.TensorProduct.includeRight : E →ₐ[S] S' ⊗[S] E) (algebraMap S E (algebraMap R S r)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S S' (S' ⊗[S] E), hSS']
  · have hTunit : ∀ m : MD, IsUnit (κ m) := by
      rintro ⟨_, o, ho, rfl⟩
      exact hκ o (nonZeroDivisors.ne_zero ho)
    let κ' : S' →+* T := IsLocalization.lift hTunit
    have hκ' : ∀ d, κ' (algebraMap D S' d) = κ d := fun d => IsLocalization.lift_eq hTunit d
    let : Algebra S T := (κ'.comp (algebraMap S S')).toAlgebra
    have hST : s.comp (algebraMap S E) = algebraMap S T := by
      refine IsLocalization.ringHom_ext MR (RingHom.ext fun r => ?_)
      change s (algebraMap S E (algebraMap R S r)) = κ' (algebraMap S S' (algebraMap R S r))
      rw [hsκ, hSS', hκ']
    let κ'' : S' →ₐ[S] T := { κ' with commutes' := fun _ => rfl }
    let s' : E →ₐ[S] T := { s with commutes' := fun x => RingHom.congr_fun hST x }
    refine ⟨(Algebra.TensorProduct.productMap κ'' s').toRingHom, fun d => ?_⟩
    have h1 : algebraMap S' (S' ⊗[S] E) (algebraMap D S' d) = (algebraMap D S' d) ⊗ₜ 1 := rfl
    rw [h1]
    refine (Algebra.TensorProduct.productMap_apply_tmul κ'' s' _ _).trans ?_
    rw [map_one, mul_one]
    exact hκ' d

variable (O : Type u) [CommRing O] [IsDomain O]

/-- The statement to prove, for the coordinates indexed by `σ`. -/
def EtaleSectionStatement [IsLocalRing O] (σ : Type) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra O R] [Algebra (MvPolynomial σ O) R] [IsScalarTower O (MvPolynomial σ O) R] [Algebra.Etale (MvPolynomial σ O) R]
    (𝔮 : Ideal R) [𝔮.IsPrime], maximalIdeal O ≤ 𝔮.comap (algebraMap O R) → (∀ i, algebraMap (MvPolynomial σ O) R (MvPolynomial.X i) ∈ 𝔮) →
    ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S] (E : Type u) [CommRing E] [Algebra S E]
      (G : Type u) [Group G] [Finite G] [MulSemiringAction G E] [SMulCommClass G S E], IsPrincipalCovering S E G → IsUnit (Nat.card G : O) →
      HasEtaleSection O S E 𝔮

variable {O} [IsIntegrallyClosed O] (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] [IsSepClosed K]

include K

set_option maxHeartbeats 1000000 in
-- the algebra structures on the successive étale neighbourhoods
/-- The induction step. -/
theorem etaleSectionStatement_option [IsLocalRing O] {σ : Type} [Finite σ] (IH : EtaleSectionStatement O σ) :
    EtaleSectionStatement O (Option σ) := by
  intro R _ _ _ _ _ 𝔮 _ h𝔮 hX S _ _ _ E _ _ G _ _ _ _ hE hn
  let P := MvPolynomial (Option σ) O
  obtain ⟨t, ht⟩ : ∃ t : R, t = algebraMap P R (MvPolynomial.X none) := ⟨_, rfl⟩
  let D := R ⧸ Ideal.span {t}
  have hMP : Algebra.Smooth O P := { }
  have hsmR : Algebra.Smooth O R := Algebra.Smooth.comp O P R
  have hsmD : Algebra.Smooth O (R ⧸ Ideal.span {t}) := by
    subst ht
    exact Algebra.smooth_quotient_span_X_none O R
  -- the hypersurface
  have hetD := etale_quotient_span_X_none O R t ht
  let : Algebra (MvPolynomial σ O) D := RingHom.toAlgebra ((Ideal.Quotient.mk (Ideal.span {t})).comp ((algebraMap P R).comp
    (MvPolynomial.rename (R := O) (some : σ → Option σ)).toRingHom))
  have hEtD : Algebra.Etale (MvPolynomial σ O) D := RingHom.etale_algebraMap.1 hetD
  have hPD : ∀ p : MvPolynomial σ O, algebraMap (MvPolynomial σ O) D p = Ideal.Quotient.mk _ (algebraMap P R (MvPolynomial.rename some p)) := fun _ => rfl
  have : IsScalarTower O (MvPolynomial σ O) D := .of_algebraMap_eq fun o => by
    rw [hPD, AlgHom.commutes, ← IsScalarTower.algebraMap_apply O P R]
    rfl
  have ht𝔮 : Ideal.span {t} ≤ 𝔮 := (Ideal.span_singleton_le_iff_mem _).2 (ht ▸ hX none)
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {t})) ≤ 𝔮 := by rwa [Ideal.mk_ker]
  let 𝔮D : Ideal D := 𝔮.map (Ideal.Quotient.mk (Ideal.span {t}))
  have h𝔮D : 𝔮D.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have h𝔮Dc : 𝔮D.comap (Ideal.Quotient.mk (Ideal.span {t})) = 𝔮 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hker
  -- the covering on the hypersurface
  obtain ⟨SD, _, _, _, ED, _, _, _, _, εD, hED, hεD, -⟩ := exists_covering_baseChange (O := O) (R := R) (D := R ⧸ Ideal.span {t}) S hE hn
  obtain ⟨D', _, _, _, 𝔮', _, hc𝔮', hφD⟩ := IH D 𝔮D (fun o ho => Ideal.mem_map_of_mem _ (h𝔮 ho))
    (fun i => by
      rw [hPD, MvPolynomial.rename_X]
      exact Ideal.mem_map_of_mem _ (hX (some i))) SD ED G hED hn
  -- extend the neighbourhood
  obtain ⟨R₂, _, _, _, _, hprime, 𝔮₂, _, π, hπ, hc𝔮₂, ht𝔮₂⟩ := exists_domain_lift (O := O) t D' 𝔮'
  rw [hc𝔮', h𝔮Dc] at hc𝔮₂
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : R₂, t₂ = algebraMap R R₂ t := ⟨_, rfl⟩
  revert hπ
  revert π
  rw [← ht₂] at hprime ht𝔮₂ ⊢
  intro π hπ
  let : Algebra O R₂ := ((algebraMap R R₂).comp (algebraMap O R)).toAlgebra
  have : IsScalarTower O R R₂ := .of_algebraMap_eq fun _ => rfl
  let : Algebra P R₂ := ((algebraMap R R₂).comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P R R₂ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O P R₂ := .of_algebraMap_eq fun o => by
    rw [IsScalarTower.algebraMap_apply P R R₂, ← IsScalarTower.algebraMap_apply O P R, ← IsScalarTower.algebraMap_apply O R R₂]
  have hEt₂ : Algebra.Etale P R₂ := Algebra.Etale.comp P R R₂
  have hsm₂ : Algebra.Smooth O R₂ := Algebra.Smooth.comp O P R₂
  have hic₂ : IsIntegrallyClosed R₂ := isIntegrallyClosed_of_smooth (A := O)
  have htP : t₂ = algebraMap P R₂ (MvPolynomial.X none) := by rw [ht₂, ht, ← IsScalarTower.algebraMap_apply P R R₂]
  have hsmD₂ : Algebra.Smooth O (R₂ ⧸ Ideal.span {t₂}) := by
    rw [htP]
    exact Algebra.smooth_quotient_span_X_none O R₂
  have hdomD₂ : IsDomain (R₂ ⧸ Ideal.span {t₂}) := Ideal.Quotient.isDomain _
  have hinj₂ : Function.Injective (algebraMap O (R₂ ⧸ Ideal.span {t₂})) := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    by_contra ho0
    have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R₂ ⧸ Ideal.span {t₂})
      (mem_nonZeroDivisors_of_ne_zero ho0)).right_eq_zero_of_smul (x := 1) (by rw [Algebra.smul_def, mul_one, ho])
    exact one_ne_zero h2
  -- the section on the hypersurface
  let F' := FractionRing (R₂ ⧸ Ideal.span {t₂})
  let τ : D' →+* F' := (algebraMap (R₂ ⧸ Ideal.span {t₂}) F').comp π
  have hτ : ∀ r : R, τ (algebraMap D D' (Ideal.Quotient.mk _ r)) = algebraMap (R₂ ⧸ Ideal.span {t₂}) F' (Ideal.Quotient.mk _ (algebraMap R R₂ r)) := fun r =>
    congrArg (algebraMap (R₂ ⧸ Ideal.span {t₂}) F') (hπ r)
  have hunitF : ∀ o : O, o ≠ 0 → IsUnit (algebraMap (R₂ ⧸ Ideal.span {t₂}) F' (Ideal.Quotient.mk _ (algebraMap R R₂ (algebraMap O R o)))) := by
    intro o ho
    refine isUnit_iff_ne_zero.2 fun h0 => ho (hinj₂ ?_)
    rw [map_zero]
    exact IsFractionRing.injective (R₂ ⧸ Ideal.span {t₂}) F' (h0.trans (map_zero _).symm)
  obtain ⟨φD, hφD'⟩ := hφD F' τ fun o ho => by
    have h1 := hunitF o ho
    rw [← hτ] at h1
    exact h1
  -- the covering of `R₂`
  obtain ⟨S₂, _, _, _, E₂, _, _, _, _, ε₂, hE₂, hε₂, hs₂⟩ := exists_covering_baseChange (O := O) (R := R) (D := R₂) S hE hn
  obtain ⟨s₂, hs₂'⟩ := hs₂ F' (φD.comp εD) ((algebraMap (R₂ ⧸ Ideal.span {t₂}) F').comp (Ideal.Quotient.mk _)) (fun o ho => hunitF o ho) fun r => by
    rw [RingHom.comp_apply, hεD, hφD']
    exact hτ r
  have ht₂0 : t₂ ≠ 0 := by
    intro h0
    have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R₂)
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (R := O) (none : Option σ)))).right_eq_zero_of_smul (x := (1 : R₂))
      (by rw [Algebra.smul_def, mul_one, ← htP, h0])
    exact one_ne_zero h2
  obtain ⟨R₃, _, _, _, 𝔮₃, _, hc𝔮₃, hφ₃⟩ := exists_etale_of_isPrincipalCovering (O := O) K (R := R₂) t₂ htP ht₂0 S₂ hE₂ hn s₂ hs₂' 𝔮₂ ht𝔮₂
  let : Algebra R R₃ := ((algebraMap R₂ R₃).comp (algebraMap R R₂)).toAlgebra
  have : IsScalarTower R R₂ R₃ := .of_algebraMap_eq fun _ => rfl
  refine ⟨R₃, inferInstance, inferInstance, Algebra.Etale.comp R R₂ R₃, 𝔮₃, inferInstance, ?_, fun T _ τ₃ hτ₃ => ?_⟩
  · rw [IsScalarTower.algebraMap_eq R R₂ R₃, ← Ideal.comap_comap, hc𝔮₃, hc𝔮₂]
  · obtain ⟨φ₃, hφ₃'⟩ := hφ₃ T τ₃ fun o ho => hτ₃ o ho
    refine ⟨φ₃.comp ε₂, fun r => ?_⟩
    rw [RingHom.comp_apply, hε₂, hφ₃', ← IsScalarTower.algebraMap_apply R R₂ R₃]

end Step

end SGA.SGA1.ExposeXIII
