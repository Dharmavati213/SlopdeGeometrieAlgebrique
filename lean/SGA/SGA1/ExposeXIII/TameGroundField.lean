/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.WeaklyEtaleDiscreteValuationRing
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModel
import SGA.SGA1.ExposeXIII.RelativeAbhyankarNormal
import SGA.SGA1.ExposeXIII.TameAtLocalRing
import StacksFrontier.FieldTheory.Separable.PerfectField
import StacksFrontier.RingTheory.WeaklyEtale.ResidueField

/-!
# SGA 1, Exposé XIII, 2.0 and 5.5: tameness and the ground field

Let `k ⊆ K` be fields, `K` perfect, and `B` an étale `k[x_σ]`-algebra. Let `D` be a discrete valuation
ring, weakly étale over `K[x_σ]`, with uniformizer `x_j` and `𝔪_D ∩ K[x_σ] = (x_j)`, and `φ : B → D` a
map over `k[x_σ] → K[x_σ]`. Put `𝔮 = φ⁻¹(𝔪_D)`.

* `exists_isDiscreteValuationRing_localization_of_etale_mvPolynomial`: `B_𝔮` is a discrete valuation
  ring with uniformizer `x_j`.
* `isTameAtLocalRing_localization_of_groundField`: an étale algebra over `B` which is tamely ramified
  over `D` is tamely ramified over `B_𝔮`. So tameness can be checked after *any* extension of the
  ground field.

The proof passes through the perfect closure `k'` of `k` in `K`: `k'/k` is radicial, and `K/k'` is
separable.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Ideals

/-- The ideal `(x_j)` of `F[x_σ]` is prime, for a field `F`. -/
instance isPrime_span_X {σ : Type*} {F : Type*} [Field F] (j : σ) :
    (Ideal.span {(MvPolynomial.X j : MvPolynomial σ F)}).IsPrime :=
  (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j)).mpr MvPolynomial.X_prime

/-- `(x_j) ∩ k[x_σ] = (x_j)` for a subring `k` of `K`. -/
lemma comap_map_span_X {σ : Type*} {k K : Type*} [CommRing k] [CommRing K] (f : k →+* K)
    (hf : Function.Injective f) (j : σ) :
    (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}).comap (MvPolynomial.map f) =
      Ideal.span {MvPolynomial.X j} := by
  classical
  ext p
  have h₁ : Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} =
      Ideal.span (MvPolynomial.X '' {j}) := by rw [Set.image_singleton]
  have h₂ : Ideal.span {(MvPolynomial.X j : MvPolynomial σ k)} =
      Ideal.span (MvPolynomial.X '' {j}) := by rw [Set.image_singleton]
  rw [Ideal.mem_comap, h₁, h₂, MvPolynomial.mem_ideal_span_X_image,
    MvPolynomial.mem_ideal_span_X_image, MvPolynomial.support_map_of_injective p hf]

end Ideals

section DiscreteValuationRing

variable {σ : Type} [Finite σ] (j : σ) {F : Type u} [Field F]

/-- `F[x_σ]_{(x_j)}` is a discrete valuation ring. -/
instance isDiscreteValuationRing_localization_span_X : IsDiscreteValuationRing
    (Localization.AtPrime (Ideal.span {(MvPolynomial.X j : MvPolynomial σ F)})) :=
  isDiscreteValuationRing_localization_span_singleton (MvPolynomial.X_ne_zero j)

/-- The local ring of an étale algebra over `F[x_σ]` at a prime over `(x_j)` is a discrete valuation
ring with uniformizer `x_j`. -/
theorem exists_isDiscreteValuationRing_localization_of_etale_mvPolynomial {B : Type u} [CommRing B]
    [Algebra (MvPolynomial σ F) B] [Algebra.Etale (MvPolynomial σ F) B] (𝔮 : Ideal B) [𝔮.IsPrime]
    (h𝔮 : 𝔮.comap (algebraMap (MvPolynomial σ F) B) = Ideal.span {MvPolynomial.X j}) :
    ∃ _ : IsDomain (Localization.AtPrime 𝔮), IsDiscreteValuationRing (Localization.AtPrime 𝔮) ∧
      maximalIdeal (Localization.AtPrime 𝔮) =
        Ideal.span {algebraMap (MvPolynomial σ F) (Localization.AtPrime 𝔮) (MvPolynomial.X j)} := by
  have h₁ : Algebra.WeaklyEtale B (Localization.AtPrime 𝔮) :=
    (weaklyEtale_of_isLocalization_etale_filteredColimit.{u, u, u} B).1 _ 𝔮.primeCompl
  have h₂ : Algebra.WeaklyEtale (MvPolynomial σ F) (Localization.AtPrime 𝔮) := .trans _ B _
  refine Algebra.WeaklyEtale.exists_isDiscreteValuationRing_of_comap ?_
  rw [IsScalarTower.algebraMap_eq _ B, ← Ideal.comap_comap]
  refine Eq.trans (congrArg _ ?_) h𝔮
  exact Localization.AtPrime.under_maximalIdeal (I := 𝔮)

end DiscreteValuationRing

section FormallySmooth

/-- `(A/I) ⊗_A E → E/IE` is bijective. -/
lemma bijective_lift_quotient {A E : Type u} [CommRing A] [CommRing E] [Algebra A E] (I : Ideal A)
    (J : Ideal E) (hJ : I.map (algebraMap A E) = J) [Algebra (A ⧸ I) (E ⧸ J)]
    [IsScalarTower A (A ⧸ I) (E ⧸ J)] :
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId (A ⧸ I) (E ⧸ J))
      (IsScalarTower.toAlgHom A E (E ⧸ J)) fun _ _ ↦ .all _ _ :
        (A ⧸ I) ⊗[A] E →ₐ[A ⧸ I] E ⧸ J) := by
  let l : (A ⧸ I) ⊗[A] E →ₐ[A ⧸ I] E ⧸ J :=
    Algebra.TensorProduct.lift (Algebra.ofId (A ⧸ I) (E ⧸ J))
      (IsScalarTower.toAlgHom A E (E ⧸ J)) fun _ _ ↦ .all _ _
  have hl (x : E) : l (1 ⊗ₜ x) = Ideal.Quotient.mk J x := by
    change Algebra.TensorProduct.lift _ _ _ ((1 : A ⧸ I) ⊗ₜ[A] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hsurj (z : (A ⧸ I) ⊗[A] E) : ∃ x : E, (1 : A ⧸ I) ⊗ₜ[A] x = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul a x =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨a • x, ?_⟩
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, TensorProduct.tmul_add _ _ _⟩
  refine ⟨?_, fun y ↦ ?_⟩
  · change Function.Injective l
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := hsurj z
    rw [hl, Ideal.Quotient.eq_zero_iff_mem, ← hJ] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩
      change (1 : A ⧸ I) ⊗ₜ[A] (algebraMap A E a) = 0
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
      have : algebraMap A (A ⧸ I) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [this, TensorProduct.zero_tmul]
    · exact TensorProduct.tmul_zero _ _
    · intro x y _ _ hx hy
      rw [TensorProduct.tmul_add, hx, hy, add_zero]
    · intro c x _ hx
      have : (1 : A ⧸ I) ⊗ₜ[A] (c • x) = ((1 : A ⧸ I) ⊗ₜ[A] c) * ((1 : A ⧸ I) ⊗ₜ[A] x) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, smul_eq_mul]
      rw [this, hx, mul_zero]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨1 ⊗ₜ x, hl x⟩

/-- If `f : A → E` is formally étale, so is `A/I → E/IE`. -/
lemma formallyEtale_quotientMap {A E : Type u} [CommRing A] [CommRing E] (f : A →+* E)
    (hf : f.FormallyEtale) (I : Ideal A) (J : Ideal E) (hJ : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.le)).FormallyEtale := by
  let _ : Algebra A E := f.toAlgebra
  have hf' : Algebra.FormallyEtale A E := hf
  let _ : Algebra (A ⧸ I) (E ⧸ J) :=
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.le)).toAlgebra
  have hst : IsScalarTower A (A ⧸ I) (E ⧸ J) := .of_algebraMap_eq fun x ↦ rfl
  exact RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective _ (bijective_lift_quotient I J hJ)))

/-- If `f : A → E` is formally smooth, so is `A/I → E/IE`. -/
lemma formallySmooth_quotientMap {A E : Type u} [CommRing A] [CommRing E] (f : A →+* E)
    (hf : f.FormallySmooth) (I : Ideal A) (J : Ideal E) (hJ : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.le)).FormallySmooth := by
  let _ : Algebra A E := f.toAlgebra
  have hf' : Algebra.FormallySmooth A E := hf
  let _ : Algebra (A ⧸ I) (E ⧸ J) :=
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.le)).toAlgebra
  have hst : IsScalarTower A (A ⧸ I) (E ⧸ J) := .of_algebraMap_eq fun x ↦ rfl
  exact RingHom.formallySmooth_algebraMap.mpr (Algebra.FormallySmooth.of_equiv
    (AlgEquiv.ofBijective _ (bijective_lift_quotient I J hJ)))

/-- Let `D` be a local ring, weakly étale over `A`, with `𝔪_D` over the prime `I`. Then the residue field
of `D` is formally étale over `A/I`: it is a separable algebraic extension of `Frac (A/I)`. -/
lemma formallyEtale_quotientMap_of_weaklyEtale {A D : Type u} [CommRing A] [CommRing D] [IsLocalRing D]
    (d : A →+* D) (hd : @Algebra.WeaklyEtale A D _ _ d.toAlgebra) (I : Ideal A) [I.IsPrime]
    (hI : (maximalIdeal D).comap d = I) :
    (Ideal.quotientMap (maximalIdeal D) d hI.ge).FormallyEtale := by
  let _ : Algebra A D := d.toAlgebra
  have hd' : Algebra.WeaklyEtale A D := hd
  let 𝔪 := maximalIdeal D
  let _ : Algebra I.ResidueField 𝔪.ResidueField :=
    (Ideal.ResidueField.map I 𝔪 (algebraMap A D) hI.symm).toAlgebra
  have hsep : Algebra.IsSeparable I.ResidueField 𝔪.ResidueField :=
    (isSeparable_and_isAlgebraic_residueField_of_weaklyEtale A D hd' I 𝔪 hI.symm).1
  have h₁ : Algebra.FormallyEtale I.ResidueField 𝔪.ResidueField := .of_isSeparable _ _
  have h₂ : Algebra.FormallyEtale (A ⧸ I) I.ResidueField :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (A ⧸ I))
  let ρ : A ⧸ I →+* D ⧸ 𝔪 := Ideal.quotientMap 𝔪 d hI.ge
  let _ : Algebra (A ⧸ I) (D ⧸ 𝔪) := ρ.toAlgebra
  let _ : Algebra (A ⧸ I) 𝔪.ResidueField :=
    ((algebraMap I.ResidueField 𝔪.ResidueField).comp (algebraMap (A ⧸ I) I.ResidueField)).toAlgebra
  have t₁ : IsScalarTower (A ⧸ I) I.ResidueField 𝔪.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  have h₃ : Algebra.FormallyEtale (A ⧸ I) 𝔪.ResidueField := .comp _ I.ResidueField _
  have t₂ : IsScalarTower (A ⧸ I) (D ⧸ 𝔪) 𝔪.ResidueField := by
    refine .of_algebraMap_eq fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change algebraMap I.ResidueField 𝔪.ResidueField (algebraMap A I.ResidueField x) =
      algebraMap D 𝔪.ResidueField (d x)
    exact Ideal.ResidueField.map_algebraMap I 𝔪 (algebraMap A D) hI.symm x
  have hbij : Function.Bijective (algebraMap (D ⧸ 𝔪) 𝔪.ResidueField) :=
    𝔪.bijective_algebraMap_quotient_residueField
  let e : 𝔪.ResidueField ≃ₐ[A ⧸ I] D ⧸ 𝔪 :=
    (AlgEquiv.ofBijective (IsScalarTower.toAlgHom (A ⧸ I) (D ⧸ 𝔪) 𝔪.ResidueField) hbij).symm
  exact RingHom.formallyEtale_algebraMap.mpr (Algebra.FormallyEtale.of_equiv e)

/-- For a perfect field `k` and an extension `K` of `k`, `k[x_σ] → K[x_σ]` is formally smooth. -/
lemma formallySmooth_mvPolynomial_map (σ : Type) (k K : Type u) [Field k] [Field K] [Algebra k K]
    [PerfectField k] : (MvPolynomial.map (σ := σ) (algebraMap k K)).FormallySmooth := by
  have h₂ : Algebra.FormallySmooth k K :=
    (Algebra.FormallySmooth.iff_isSeparableExtension k K).mpr
      (Algebra.isSeparableExtension_of_perfectField k K)
  let _ : Algebra (MvPolynomial σ k) (MvPolynomial σ K) :=
    (MvPolynomial.map (algebraMap k K)).toAlgebra
  let e : MvPolynomial σ k ⊗[k] K ≃+* MvPolynomial σ K :=
    (Algebra.TensorProduct.comm k (MvPolynomial σ k) K).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv
  have he (p : MvPolynomial σ k) : e (algebraMap _ _ p) = algebraMap _ _ p := by
    change MvPolynomial.algebraTensorAlgEquiv k K ((1 : K) ⊗ₜ p) = MvPolynomial.map _ p
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  exact RingHom.formallySmooth_algebraMap.mpr
    (Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) he))

end FormallySmooth

/-- A map from a discrete valuation ring to a domain which does not kill the uniformizer is
injective. -/
lemma injective_of_isDiscreteValuationRing {R R' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] (f : R →+* R') {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) (h : f ϖ ≠ 0) : Function.Injective f := by
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hirr
  rw [map_mul, map_pow] at hx
  exact mul_ne_zero ((v.isUnit.map f).ne_zero) (pow_ne_zero n h) hx

section GroundField

variable {σ : Type} [Finite σ] (j : σ) {k K : Type u} [Field k] [Field K] [Algebra k K]
  {B : Type u} [CommRing B] [Algebra (MvPolynomial σ k) B] [Algebra.Etale (MvPolynomial σ k) B]
  {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] (d : MvPolynomial σ K →+* D)
  (hd : @Algebra.WeaklyEtale (MvPolynomial σ K) D _ _ d.toAlgebra) (hm : maximalIdeal D = Ideal.span {d (MvPolynomial.X j)})
  (hc : (maximalIdeal D).comap d = Ideal.span {MvPolynomial.X j}) (φ : B →+* D)
  (hφ : φ.comp (algebraMap (MvPolynomial σ k) B) = d.comp (MvPolynomial.map (algebraMap k K)))

omit [Finite σ] [Algebra.Etale (MvPolynomial σ k) B] in
include hc hφ in
lemma comap_comap_maximalIdeal :
    ((maximalIdeal D).comap φ).comap (algebraMap (MvPolynomial σ k) B) =
      Ideal.span {MvPolynomial.X j} := by
  rw [Ideal.comap_comap, hφ, ← Ideal.comap_comap, hc,
    comap_map_span_X _ (algebraMap k K).injective]

include hd hm hc hφ in
/-- Tameness and the ground field, `k` perfect. -/
theorem isTameAtLocalRing_localization_of_perfectField [PerfectField k] :
    ∃ (_ : IsDomain (Localization.AtPrime ((maximalIdeal D).comap φ))),
      IsDiscreteValuationRing (Localization.AtPrime ((maximalIdeal D).comap φ)) ∧
      maximalIdeal (Localization.AtPrime ((maximalIdeal D).comap φ)) =
        Ideal.span {algebraMap (MvPolynomial σ k) _ (MvPolynomial.X j)} ∧
      ∀ {B₁ W : Type u} [CommRing B₁] [CommRing W] [Algebra B₁ W] [Algebra.Etale B₁ W]
        (b : B₁ →+* B), IsTameAtLocalRing W (φ.comp b) →
        IsTameAtLocalRing W ((algebraMap B (Localization.AtPrime ((maximalIdeal D).comap φ))).comp
          b) := by
  have h𝔮 := comap_comap_maximalIdeal j d hc φ hφ
  obtain ⟨hdom, hdvr, hmax⟩ :=
    exists_isDiscreteValuationRing_localization_of_etale_mvPolynomial j _ h𝔮
  refine ⟨hdom, hdvr, hmax, fun {B₁ W} _ _ _ _ b h ↦ ?_⟩
  let R := Localization.AtPrime ((maximalIdeal D).comap φ)
  obtain ⟨f, hfloc, hf⟩ := exists_isLocalHom_localization φ
  let x : R := algebraMap (MvPolynomial σ k) R (MvPolynomial.X j)
  have hfP : f.comp (algebraMap (MvPolynomial σ k) R) =
      d.comp (MvPolynomial.map (algebraMap k K)) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial σ k) B R, ← hφ]
    exact RingHom.ext fun y ↦ hf _
  have hfx : f x = d (MvPolynomial.X j) := by
    have := congr($hfP (MvPolynomial.X j))
    rwa [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X] at this
  have hx0 : f x ≠ 0 := by
    intro h0
    rw [hfx] at h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hm
    exact IsDiscreteValuationRing.not_a_field D hm
  have hinj := injective_of_isDiscreteValuationRing f hmax hx0
  have hmap : (maximalIdeal R).map f = maximalIdeal D := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
    exact (congrArg (fun z ↦ Ideal.span {z}) hfx).trans hm.symm
  have hcomp : φ.comp b = f.comp ((algebraMap B R).comp b) := RingHom.ext fun y ↦ (hf (b y)).symm
  rw [hcomp] at h
  refine IsTameAtLocalRing.of_comp_of_formallySmooth W hinj hmap ?_ h
  -- the residue extension
  let I : Ideal (MvPolynomial σ k) := Ideal.span {MvPolynomial.X j}
  let J : Ideal (MvPolynomial σ K) := Ideal.span {MvPolynomial.X j}
  have hIR : I.map (algebraMap (MvPolynomial σ k) R) = maximalIdeal R := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have hIJ : I.map (MvPolynomial.map (algebraMap k K)) = J := by
    rw [Ideal.map_span, Set.image_singleton, MvPolynomial.map_X]
  have hJD : J.map d = maximalIdeal D := by rw [hm, Ideal.map_span, Set.image_singleton]
  have hFR : Algebra.FormallyEtale (MvPolynomial σ k) R :=
    have : Algebra.FormallyEtale B R := .of_isLocalization ((maximalIdeal D).comap φ).primeCompl
    .comp _ B _
  have h₁ := formallyEtale_quotientMap _ (RingHom.formallyEtale_algebraMap.mpr hFR) I _ hIR
  have h₂ := formallySmooth_quotientMap _ (formallySmooth_mvPolynomial_map σ k K) I J hIJ
  have h₃ := formallyEtale_quotientMap_of_weaklyEtale d hd J hc
  let α : MvPolynomial σ k ⧸ I →+* ResidueField R :=
    Ideal.quotientMap (maximalIdeal R) _ (Ideal.map_le_iff_le_comap.mp hIR.le)
  let β : MvPolynomial σ k ⧸ I →+* MvPolynomial σ K ⧸ J :=
    Ideal.quotientMap J _ (Ideal.map_le_iff_le_comap.mp hIJ.le)
  let γ : MvPolynomial σ K ⧸ J →+* ResidueField D :=
    Ideal.quotientMap (maximalIdeal D) d (Ideal.map_le_iff_le_comap.mp hJD.le)
  have hαγ : (ResidueField.map f).comp α = γ.comp β := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ ?_)
    exact congrArg (residue D) congr($hfP p)
  let _ : Algebra (MvPolynomial σ k ⧸ I) (ResidueField R) := α.toAlgebra
  let _ : Algebra (ResidueField R) (ResidueField D) := (ResidueField.map f).toAlgebra
  let _ : Algebra (MvPolynomial σ k ⧸ I) (ResidueField D) := (γ.comp β).toAlgebra
  have hst : IsScalarTower (MvPolynomial σ k ⧸ I) (ResidueField R) (ResidueField D) :=
    .of_algebraMap_eq fun y ↦ congr($hαγ.symm y)
  have hα : Algebra.FormallyEtale (MvPolynomial σ k ⧸ I) (ResidueField R) := h₁
  have hγ : (γ.comp β).FormallySmooth := by
    refine RingHom.FormallySmooth.comp h₂ ?_
    let _ : Algebra (MvPolynomial σ K ⧸ J) (ResidueField D) := γ.toAlgebra
    have : Algebra.FormallyEtale (MvPolynomial σ K ⧸ J) (ResidueField D) := h₃
    exact inferInstanceAs (Algebra.FormallySmooth (MvPolynomial σ K ⧸ J) (ResidueField D))
  have hγ' : Algebra.FormallySmooth (MvPolynomial σ k ⧸ I) (ResidueField D) := hγ
  exact RingHom.formallySmooth_algebraMap.mpr
    (Algebra.FormallySmooth.of_restrictScalars (MvPolynomial σ k ⧸ I) (ResidueField R)
      (ResidueField D))

include hd hm hc hφ in
/-- Tameness and the ground field, when a perfect field `k'` between `k` and `K` is radicial over `k`. -/
theorem isTameAtLocalRing_localization_of_isPurelyInseparable (k' : Type u) [Field k'] [Algebra k k']
    [Algebra k' K] [IsScalarTower k k' K] [IsPurelyInseparable k k'] [PerfectField k'] :
    ∃ (_ : IsDomain (Localization.AtPrime ((maximalIdeal D).comap φ))),
      IsDiscreteValuationRing (Localization.AtPrime ((maximalIdeal D).comap φ)) ∧
      maximalIdeal (Localization.AtPrime ((maximalIdeal D).comap φ)) =
        Ideal.span {algebraMap (MvPolynomial σ k) _ (MvPolynomial.X j)} ∧
      ∀ {B₁ W : Type u} [CommRing B₁] [CommRing W] [Algebra B₁ W] [Algebra.Etale B₁ W]
        (b : B₁ →+* B), IsTameAtLocalRing W (φ.comp b) →
        IsTameAtLocalRing W ((algebraMap B (Localization.AtPrime ((maximalIdeal D).comap φ))).comp
          b) := by
  have h𝔮 := comap_comap_maximalIdeal j d hc φ hφ
  obtain ⟨hdom, hdvr, hmax⟩ :=
    exists_isDiscreteValuationRing_localization_of_etale_mvPolynomial j _ h𝔮
  refine ⟨hdom, hdvr, hmax, fun {B₁ W} _ _ _ _ b h ↦ ?_⟩
  -- `B' = B ⊗_k k'`
  let P := MvPolynomial σ k
  let P' := MvPolynomial σ k'
  let _ : Algebra P P' := (MvPolynomial.map (algebraMap k k')).toAlgebra
  let B' := P' ⊗[P] B
  let d' : P' →+* D := d.comp (MvPolynomial.map (algebraMap k' K))
  let _ : Algebra P D := (φ.comp (algebraMap P B)).toAlgebra
  have hd' : d'.comp (algebraMap P P') = algebraMap P D := by
    refine Eq.trans ?_ hφ.symm
    refine RingHom.ext fun p ↦ congrArg d ?_
    change MvPolynomial.map (algebraMap k' K) (MvPolynomial.map (algebraMap k k') p) = _
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let d'' : P' →ₐ[P] D := { d' with commutes' := fun p ↦ congr($hd' p) }
  let φ₀ : B →ₐ[P] D := { φ with commutes' := fun _ ↦ rfl }
  let φ' : B' →ₐ[P] D := Algebra.TensorProduct.lift d'' φ₀ fun _ _ ↦ .all _ _
  let ι : B →+* B' := (Algebra.TensorProduct.includeRight : B →ₐ[P] B').toRingHom
  have hφι (x : B) : φ' (ι x) = φ x := by
    change Algebra.TensorProduct.lift d'' φ₀ _ ((1 : P') ⊗ₜ[P] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hφ' : φ'.toRingHom.comp (algebraMap P' B') = d.comp (MvPolynomial.map (algebraMap k' K)) := by
    refine RingHom.ext fun p ↦ ?_
    change Algebra.TensorProduct.lift d'' φ₀ (fun _ _ ↦ .all _ _) (p ⊗ₜ[P] (1 : B)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  obtain ⟨hdom', hdvr', hmax', htame⟩ :=
    isTameAtLocalRing_localization_of_perfectField (B := B') j d hd hm hc φ'.toRingHom hφ'
  have hcomp : φ.comp b = φ'.toRingHom.comp (ι.comp b) := RingHom.ext fun y ↦ (hφι (b y)).symm
  rw [hcomp] at h
  have h' := htame (ι.comp b) h
  -- `R = B_𝔮 → R' = B'_𝔮'`
  let 𝔮 := (maximalIdeal D).comap φ
  let 𝔮' := (maximalIdeal D).comap φ'.toRingHom
  have h𝔮' : 𝔮 = 𝔮'.comap ι := by
    ext x
    change φ x ∈ maximalIdeal D ↔ φ' (ι x) ∈ maximalIdeal D
    rw [hφι]
  let R := Localization.AtPrime 𝔮
  let R' := Localization.AtPrime 𝔮'
  let f : R →+* R' := Localization.localRingHom 𝔮 𝔮' ι h𝔮'
  have hfloc : IsLocalHom f := Localization.isLocalHom_localRingHom _ _ _ h𝔮'
  have hf (x : B) : f (algebraMap B R x) = algebraMap B' R' (ι x) :=
    Localization.localRingHom_to_map _ _ _ h𝔮' x
  have hfP (p : P) : f (algebraMap P R p) = algebraMap P' R' (algebraMap P P' p) := by
    rw [IsScalarTower.algebraMap_apply P B R, hf, IsScalarTower.algebraMap_apply P' B' R']
    refine congrArg _ ?_
    change (1 : P') ⊗ₜ[P] algebraMap P B p = algebraMap P P' p ⊗ₜ[P] (1 : B)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hfx : f (algebraMap P R (MvPolynomial.X j)) = algebraMap P' R' (MvPolynomial.X j) := by
    rw [hfP]
    exact congrArg _ (MvPolynomial.map_X _ _)
  have hx0 : f (algebraMap P R (MvPolynomial.X j)) ≠ 0 := by
    intro h0
    rw [hfx] at h0
    refine IsDiscreteValuationRing.not_a_field R' (hmax'.trans ?_)
    exact Ideal.span_singleton_eq_bot.mpr h0
  have hinj := injective_of_isDiscreteValuationRing f hmax hx0
  -- `R → R'` is radicial
  let r := ringExpChar k
  have hr : ExpChar k r := ringExpChar.expChar k
  have hrP' : ExpChar P' r :=
    expChar_of_injective_ringHom (f := (MvPolynomial.C : k' →+* P').comp (algebraMap k k'))
      ((MvPolynomial.C_injective σ k').comp (algebraMap k k').injective) r
  have hB'nt : Nontrivial B' := ⟨0, 1, fun h01 ↦ by
    have h₁ : φ' 0 = φ' 1 := congrArg φ' h01
    rw [map_zero, map_one] at h₁
    exact zero_ne_one h₁⟩
  have hrB' : ExpChar B' r :=
    expChar_of_injective_ringHom
      (f := (algebraMap P' B').comp ((MvPolynomial.C : k' →+* P').comp (algebraMap k k')))
      (RingHom.injective _) r
  have hrR : ExpChar R r :=
    expChar_of_injective_ringHom (f := (algebraMap P R).comp (MvPolynomial.C : k →+* P))
      (RingHom.injective _) r
  have hP' (p : P') : p ∈ Subalgebra.perfectClosure P P' r := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem k r c
      refine ⟨n, MvPolynomial.C y, ?_⟩
      change MvPolynomial.map _ (MvPolynomial.C y) = _
      rw [MvPolynomial.map_C, hy, map_pow]
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp =>
      refine mul_mem hp ⟨0, MvPolynomial.X i, ?_⟩
      rw [pow_zero, pow_one]
      exact MvPolynomial.map_X _ _
  let _ : Algebra B B' := ι.toAlgebra
  have hB' (z : B') : z ∈ Subalgebra.perfectClosure B B' r := by
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul p x =>
      obtain ⟨n, y, hy⟩ := hP' p
      refine ⟨n, algebraMap P B y * x ^ r ^ n, ?_⟩
      change (1 : P') ⊗ₜ[P] (algebraMap P B y * x ^ r ^ n) = (p ⊗ₜ[P] x) ^ r ^ n
      rw [Algebra.TensorProduct.tmul_pow, ← hy, Algebra.algebraMap_eq_smul_one (A := P'),
        TensorProduct.smul_tmul, Algebra.smul_def]
    | add x y hx hy => exact add_mem hx hy
  have hrad (z : R') : ∃ n : ℕ, z ^ r ^ n ∈ f.range := by
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮'.primeCompl z
    obtain ⟨n, y, hy⟩ := hB' x
    obtain ⟨m, t, ht⟩ := hB' s
    have hy' : ι (y ^ r ^ m) = x ^ r ^ (n + m) := by
      rw [map_pow, pow_add, pow_mul]
      exact congrArg (· ^ r ^ m) hy
    have ht' : ι (t ^ r ^ n) = (s : B') ^ r ^ (n + m) := by
      rw [map_pow, add_comm n m, pow_add, pow_mul]
      exact congrArg (· ^ r ^ n) ht
    have htq : t ^ r ^ n ∈ 𝔮.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, h𝔮', Ideal.mem_comap, ht']
      exact fun hs ↦ s.2 (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hs)
    refine ⟨n + m, IsLocalization.mk' R (y ^ r ^ m) ⟨t ^ r ^ n, htq⟩, ?_⟩
    change Localization.localRingHom 𝔮 𝔮' ι h𝔮' _ = _
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_iff_eq_mul]
    change algebraMap B' R' (ι (y ^ r ^ m)) = _ * algebraMap B' R' (ι (t ^ r ^ n))
    rw [hy', ht', map_pow, map_pow, ← mul_pow, IsLocalization.mk'_spec]
  have hcomp' : (algebraMap B' R').comp (ι.comp b) = f.comp ((algebraMap B R).comp b) :=
    RingHom.ext fun y ↦ (hf (b y)).symm
  refine IsTameAtLocalRing.of_comp_of_radicial W hinj r hrad ?_
  rw [← hcomp']
  exact h'

include hd hm hc hφ in
/-- **Tameness can be checked after any extension of the ground field.** Let `K/k` be an extension of
fields, `K` perfect, `B` étale over `k[x_σ]`, and `D` a discrete valuation ring, weakly étale over
`K[x_σ]`, with uniformizer `x_j` and `𝔪_D ∩ K[x_σ] = (x_j)`. Let `φ : B → D` be a map over `k[x_σ]`,
`𝔮 = φ⁻¹(𝔪_D)`. Then `B_𝔮` is a discrete valuation ring with uniformizer `x_j`, and an étale algebra
which is tamely ramified over `D` is tamely ramified over `B_𝔮`. -/
theorem isTameAtLocalRing_localization_of_groundField [PerfectField K] :
    ∃ (_ : IsDomain (Localization.AtPrime ((maximalIdeal D).comap φ))),
      IsDiscreteValuationRing (Localization.AtPrime ((maximalIdeal D).comap φ)) ∧
      maximalIdeal (Localization.AtPrime ((maximalIdeal D).comap φ)) =
        Ideal.span {algebraMap (MvPolynomial σ k) _ (MvPolynomial.X j)} ∧
      ∀ {B₁ W : Type u} [CommRing B₁] [CommRing W] [Algebra B₁ W] [Algebra.Etale B₁ W]
        (b : B₁ →+* B), IsTameAtLocalRing W (φ.comp b) →
        IsTameAtLocalRing W ((algebraMap B (Localization.AtPrime ((maximalIdeal D).comap φ))).comp
          b) :=
  isTameAtLocalRing_localization_of_isPurelyInseparable j d hd hm hc φ hφ (perfectClosure k K)

end GroundField

end SGA.SGA1.ExposeXIII
