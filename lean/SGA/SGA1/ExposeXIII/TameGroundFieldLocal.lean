/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarTame
import SGA.SGA1.ExposeXIII.TameGroundField

/-!
# SGA 1, Exposé XIII, 2.0 and 5.5: from a large ground field to a local ring over a small base

Let `R ⊆ K` be a subring of a perfect field, `B₀` étale over `R₀[x_σ]`, `R₀ → R`, and `Λ` a domain over
`R` and `B₀` in which `x_j` generates a prime ideal `p`. Let `D` be a discrete valuation ring over
`K[x_σ]`, as in `TameGroundField`, with maps `B₀ → Λ → D`.

* `isTameAtLocalRing_localization_of_lam`: an étale `B₀`-algebra which is tamely ramified over `D` is
  tamely ramified over `Λ_p`.
* `isTamelyRamifiedAt_of_isTameAtLocalRing`: then the normalization of `Λ` in it is tamely ramified at
  the primes over `p` (XIII 2.3 c)).
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Local

variable {σ : Type} [Finite σ] (j : σ) {k K : Type u} [Field k] [Field K] [Algebra k K] [PerfectField K]
  {B : Type u} [CommRing B] [Algebra (MvPolynomial σ k) B] [Algebra.Etale (MvPolynomial σ k) B]
  {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] (d : MvPolynomial σ K →+* D)
  (hd : @Algebra.WeaklyEtale (MvPolynomial σ K) D _ _ d.toAlgebra) (hm : maximalIdeal D = Ideal.span {d (MvPolynomial.X j)})
  (hc : (maximalIdeal D).comap d = Ideal.span {MvPolynomial.X j}) (φ : B →+* D)
  (hφ : φ.comp (algebraMap (MvPolynomial σ k) B) = d.comp (MvPolynomial.map (algebraMap k K)))

include hd hm hc hφ in
/-- Tameness passes from `D` to `Λ_p`, when `B → D` factors through the local ring of `Λ` below `D`. -/
theorem isTameAtLocalRing_localization_of_lift {Λ : Type u} [CommRing Λ] [IsDomain Λ] (lam : Λ →+* D)
    (x : Λ) (hx0 : x ≠ 0) [(Ideal.span {x}).IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {x}))] (hx : lam x = d (MvPolynomial.X j))
    (ε : B →+* Localization.AtPrime ((maximalIdeal D).comap lam))
    (z : Localization.AtPrime ((maximalIdeal D).comap lam) →+* D) [IsLocalHom z]
    (hzε : ∀ y, z (ε y) = φ y) (hεX : ε (algebraMap (MvPolynomial σ k) B (MvPolynomial.X j)) =
      algebraMap Λ _ x) {B₀ W : Type u} [CommRing B₀] [CommRing W] [Algebra B₀ W] [Algebra.Etale B₀ W]
    (b : B₀ →+* B) (g : B₀ →+* Λ) (hεb : ∀ y, ε (b y) = algebraMap Λ _ (g y))
    (h : IsTameAtLocalRing W (φ.comp b)) :
    IsTameAtLocalRing W ((algebraMap Λ (Localization.AtPrime (Ideal.span {x}))).comp g) := by
  obtain ⟨hR₁dom, hR₁dvr, hR₁m, hR₁⟩ :=
    isTameAtLocalRing_localization_of_groundField j d hd hm hc φ hφ
  let R₁ := Localization.AtPrime ((maximalIdeal D).comap φ)
  let 𝔷 := (maximalIdeal D).comap lam
  let Z := Localization.AtPrime 𝔷
  let p := Ideal.span {x}
  let E := Localization.AtPrime p
  have htame₁ : IsTameAtLocalRing W ((algebraMap B R₁).comp b) := hR₁ b h
  have h𝔮 : (maximalIdeal D).comap φ = (maximalIdeal Z).comap ε := by
    ext y
    change φ y ∈ maximalIdeal D ↔ ε y ∈ maximalIdeal Z
    rw [← hzε, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  have huZ (y : ((maximalIdeal D).comap φ).primeCompl) : IsUnit (ε y) := by
    by_contra hy
    have hy' : (y : B) ∈ (maximalIdeal Z).comap ε := hy
    rw [← h𝔮] at hy'
    exact y.2 hy'
  let fZ : R₁ →+* Z := IsLocalization.lift huZ
  have hfZ (y : B) : fZ (algebraMap B R₁ y) = ε y := IsLocalization.lift_eq huZ y
  have hp𝔷 : p ≤ 𝔷 := by
    rw [Ideal.span_singleton_le_iff_mem]
    change lam x ∈ maximalIdeal D
    rw [hx, hm]
    exact Ideal.mem_span_singleton_self _
  have huE (y : 𝔷.primeCompl) : IsUnit (algebraMap Λ E y) :=
    IsLocalization.map_units E (⟨y, fun hy ↦ y.2 (hp𝔷 hy)⟩ : p.primeCompl)
  let zE : Z →+* E := IsLocalization.lift huE
  have hzE (y : Λ) : zE (algebraMap Λ Z y) = algebraMap Λ E y := IsLocalization.lift_eq huE y
  let f : R₁ →+* E := zE.comp fZ
  have hfb (y : B₀) : f (algebraMap B R₁ (b y)) = algebraMap Λ E (g y) := by
    change zE (fZ _) = _
    rw [hfZ, hεb]
    exact hzE _
  have hfX : f (algebraMap (MvPolynomial σ k) R₁ (MvPolynomial.X j)) = algebraMap Λ E x := by
    change zE (fZ _) = _
    rw [IsScalarTower.algebraMap_apply (MvPolynomial σ k) B R₁, hfZ, hεX]
    exact hzE _
  have hne : f (algebraMap (MvPolynomial σ k) R₁ (MvPolynomial.X j)) ≠ 0 := by
    rw [hfX]
    exact (map_ne_zero_iff _ (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)).mpr hx0
  have hinj := injective_of_isDiscreteValuationRing f hR₁m hne
  have hfloc : IsLocalHom f := by
    refine ((local_hom_TFAE f).out 1 3).mpr ?_
    rw [hR₁m, Ideal.map_span, Set.image_singleton]
    refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
    have h₁ : algebraMap Λ E x ∈ maximalIdeal E := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    exact hfX ▸ h₁
  have h₁ := IsTameAtLocalRing.comp W hinj htame₁
  have h₂ : f.comp ((algebraMap B R₁).comp b) = (algebraMap Λ E).comp g := RingHom.ext hfb
  rwa [h₂] at h₁

end Local

section Lam

variable {σ : Type} [Finite σ] (j : σ) {R₀ R K : Type u} [CommRing R₀] [CommRing R] [IsDomain R]
  [Field K] [PerfectField K] (i : R →+* K) (hi : Function.Injective i) (ρR : R₀ →+* R)
  {B₀ : Type u} [CommRing B₀] [Algebra (MvPolynomial σ R₀) B₀] [Algebra.Etale (MvPolynomial σ R₀) B₀]
  {D : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] (d : MvPolynomial σ K →+* D)
  (hd : @Algebra.WeaklyEtale (MvPolynomial σ K) D _ _ d.toAlgebra) (hm : maximalIdeal D = Ideal.span {d (MvPolynomial.X j)})
  (hc : (maximalIdeal D).comap d = Ideal.span {MvPolynomial.X j})
  {Λ : Type u} [CommRing Λ] [IsDomain Λ] [Algebra R Λ] (g : B₀ →+* Λ) (lam : Λ →+* D)
  (hgC : ∀ x, g (algebraMap (MvPolynomial σ R₀) B₀ (MvPolynomial.C x)) = algebraMap R Λ (ρR x))
  (hlX : ∀ v, lam (g (algebraMap (MvPolynomial σ R₀) B₀ (MvPolynomial.X v))) = d (MvPolynomial.X v))
  (hlR : ∀ x, lam (algebraMap R Λ x) = d (MvPolynomial.C (i x)))

omit [Finite σ] [PerfectField K] [IsDomain Λ] in
include hi hlR in
/-- The map from the fraction field of `R` to the local ring of `Λ` below `D`. -/
lemma exists_fractionRing_hom (z : Localization.AtPrime ((maximalIdeal D).comap lam) →+* D)
    [IsLocalHom z] (hz : ∀ x, z (algebraMap Λ _ x) = lam x) :
    ∃ kZ : FractionRing R →+* Localization.AtPrime ((maximalIdeal D).comap lam),
      (∀ x, kZ (algebraMap R _ x) = algebraMap Λ _ (algebraMap R Λ x)) ∧
      ∀ x, z (kZ x) = d (MvPolynomial.C (IsFractionRing.lift (K := FractionRing R) hi x)) := by
  let Z := Localization.AtPrime ((maximalIdeal D).comap lam)
  have hkZ (y : nonZeroDivisors R) : IsUnit ((algebraMap Λ Z).comp (algebraMap R Λ) y) := by
    refine isUnit_of_map_unit z _ ?_
    rw [RingHom.comp_apply, hz, hlR]
    refine RingHom.isUnit_map _ (RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr ?_))
    exact (map_ne_zero_iff i hi).mpr (nonZeroDivisors.coe_ne_zero y)
  let kZ : FractionRing R →+* Z := IsLocalization.lift hkZ
  have hkZ' (x : R) : kZ (algebraMap R _ x) = algebraMap Λ Z (algebraMap R Λ x) :=
    IsLocalization.lift_eq hkZ x
  refine ⟨kZ, hkZ', fun x ↦ ?_⟩
  have h₁ : z.comp kZ = (d.comp MvPolynomial.C).comp (IsFractionRing.lift (K := FractionRing R) hi) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun y ↦ ?_)
    change z (kZ (algebraMap R _ y)) = d (MvPolynomial.C (IsFractionRing.lift hi (algebraMap R _ y)))
    rw [hkZ', hz, hlR, IsFractionRing.lift_algebraMap]
  exact congr($h₁ x)

include hi hd hm hc hgC hlX hlR in
/-- **Tameness passes from `D` to `Λ_p`.** -/
theorem isTameAtLocalRing_localization_of_lam
    (hx0 : g (algebraMap (MvPolynomial σ R₀) B₀ (MvPolynomial.X j)) ≠ 0)
    [(Ideal.span {g (algebraMap (MvPolynomial σ R₀) B₀ (MvPolynomial.X j))}).IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime
      (Ideal.span {g (algebraMap (MvPolynomial σ R₀) B₀ (MvPolynomial.X j))}))]
    {W : Type u} [CommRing W] [Algebra B₀ W] [Algebra.Etale B₀ W]
    (h : IsTameAtLocalRing W (lam.comp g)) :
    IsTameAtLocalRing W ((algebraMap Λ (Localization.AtPrime
      (Ideal.span {g (algebraMap (MvPolynomial σ R₀) B₀ (MvPolynomial.X j))}))).comp g) := by
  obtain ⟨z, hzloc, hz⟩ := exists_isLocalHom_localization lam
  obtain ⟨kZ, hkZ, hzkZ⟩ := exists_fractionRing_hom i hi d lam hlR z hz
  let Z := Localization.AtPrime ((maximalIdeal D).comap lam)
  let k := FractionRing R
  let _ : Algebra k K := (IsFractionRing.lift (K := k) hi).toAlgebra
  have hkK (x : R) : algebraMap k K (algebraMap R k x) = i x := IsFractionRing.lift_algebraMap hi x
  let P₀ := MvPolynomial σ R₀
  let Pk := MvPolynomial σ k
  let _ : Algebra P₀ Pk := (MvPolynomial.map ((algebraMap R k).comp ρR)).toAlgebra
  let φ₀ : B₀ →+* D := lam.comp g
  let _ : Algebra P₀ D := (φ₀.comp (algebraMap P₀ B₀)).toAlgebra
  let _ : Algebra P₀ Z := (((algebraMap Λ Z).comp g).comp (algebraMap P₀ B₀)).toAlgebra
  let PZ : Pk →+* Z := MvPolynomial.eval₂Hom kZ fun v ↦ algebraMap Λ Z (g (algebraMap P₀ B₀ (.X v)))
  have hPZC (x : k) : PZ (MvPolynomial.C x) = kZ x := MvPolynomial.eval₂_C _ _ _
  have hPZX (v : σ) : PZ (MvPolynomial.X v) = algebraMap Λ Z (g (algebraMap P₀ B₀ (.X v))) :=
    MvPolynomial.eval₂_X _ _ _
  have hPZ : PZ.comp (algebraMap P₀ Pk) = ((algebraMap Λ Z).comp g).comp (algebraMap P₀ B₀) := by
    refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
    · change PZ (MvPolynomial.map _ (MvPolynomial.C x)) =
        algebraMap Λ Z (g (algebraMap P₀ B₀ (MvPolynomial.C x)))
      rw [MvPolynomial.map_C, hgC, hPZC, RingHom.comp_apply, hkZ]
    · change PZ (MvPolynomial.map _ (MvPolynomial.X v)) = algebraMap Λ Z (g (algebraMap P₀ B₀ (.X v)))
      rw [MvPolynomial.map_X, hPZX]
  have hzPZ : z.comp PZ = d.comp (MvPolynomial.map (algebraMap k K)) := by
    refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hPZC, MvPolynomial.map_C, hzkZ]
      rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, hPZX, MvPolynomial.map_X, hz, hlX]
  let B := Pk ⊗[P₀] B₀
  let b : B₀ →+* B := (Algebra.TensorProduct.includeRight : B₀ →ₐ[P₀] B).toRingHom
  let PZ' : Pk →ₐ[P₀] Z := { PZ with commutes' := fun x ↦ congr($hPZ x) }
  let gZ : B₀ →ₐ[P₀] Z := { (algebraMap Λ Z).comp g with commutes' := fun _ ↦ rfl }
  let ε : B →ₐ[P₀] Z := Algebra.TensorProduct.lift PZ' gZ fun _ _ ↦ .all _ _
  have hεb (x : B₀) : ε (b x) = algebraMap Λ Z (g x) := by
    change Algebra.TensorProduct.lift PZ' gZ (fun _ _ ↦ .all _ _) ((1 : Pk) ⊗ₜ[P₀] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hεP (x : Pk) : ε (algebraMap Pk B x) = PZ x := by
    change Algebra.TensorProduct.lift PZ' gZ (fun _ _ ↦ .all _ _) (x ⊗ₜ[P₀] (1 : B₀)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  let φ : B →+* D := z.comp ε.toRingHom
  have hφ : φ.comp (algebraMap Pk B) = d.comp (MvPolynomial.map (algebraMap k K)) := by
    rw [← hzPZ]
    exact RingHom.ext fun x ↦ congrArg z (hεP x)
  have hφb : φ.comp b = lam.comp g := by
    refine RingHom.ext fun x ↦ ?_
    change z (ε (b x)) = lam (g x)
    rw [hεb, hz]
  refine isTameAtLocalRing_localization_of_lift j d hd hm hc φ hφ lam _ hx0 (hlX j) ε.toRingHom z
    (fun _ ↦ rfl) ?_ b g hεb (hφb ▸ h)
  exact (hεP _).trans (hPZX j)

end Lam

/-- XIII.2.3 c) from tameness at the local ring `E = Λ_p` with fraction field `K'`. -/
lemma isTamelyRamifiedAt_of_isTameAlgebra_tensorProduct {Λ B₀ W N E K' : Type u} [CommRing Λ]
    [IsDomain Λ] [CommRing B₀] [CommRing W] [Algebra B₀ W] [Algebra.Etale B₀ W] [CommRing N]
    [Algebra Λ N] (p : Ideal Λ) [p.IsPrime] [CommRing E] [Algebra Λ E] [IsLocalization.AtPrime E p]
    [IsDomain E] [IsDiscreteValuationRing E] [Field K'] [Algebra E K'] [IsFractionRing E K']
    [Algebra Λ K'] [IsScalarTower Λ E K'] [Algebra B₀ Λ] [Algebra B₀ K'] [IsScalarTower B₀ Λ K']
    (eN : N ≃ₐ[Λ] Λ ⊗[B₀] W) (h : IsTameAlgebra E (K := K') (K' ⊗[B₀] W))
    (Q : Ideal (integralClosure Λ (FractionRing Λ ⊗[Λ] N))) [Q.IsPrime] (hQ : Q.LiesOver p) :
    IsTamelyRamifiedAt Λ Q := by
  have hinj : Function.Injective (algebraMap Λ K') := by
    rw [IsScalarTower.algebraMap_eq Λ E K']
    exact (IsFractionRing.injective E K').comp
      (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)
  have hfs : FaithfulSMul Λ K' := (faithfulSMul_iff_algebraMap_injective Λ K').mpr hinj
  have hfr : IsFractionRing Λ K' := by
    refine IsFractionRing.of_field Λ K' fun z ↦ ?_
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := E) z
    obtain ⟨x₁, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    obtain ⟨y₁, u, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
    refine ⟨x₁ * u, y₁ * s, ?_⟩
    have hs (w : p.primeCompl) : algebraMap Λ K' w ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr fun h0 ↦ w.2 (h0 ▸ zero_mem p)
    have hmk (x : Λ) (w : p.primeCompl) : algebraMap E K' (IsLocalization.mk' E x w) =
        algebraMap Λ K' x / algebraMap Λ K' w := by
      rw [eq_div_iff (hs w), IsScalarTower.algebraMap_apply Λ E K' x,
        IsScalarTower.algebraMap_apply Λ E K' w, ← map_mul, IsLocalization.mk'_spec]
    rw [hmk, hmk, map_mul, map_mul, div_div_div_eq, mul_comm (algebraMap Λ K' y₁)]
  let e₁ : FractionRing Λ ≃ₐ[Λ] K' := FractionRing.algEquiv Λ K'
  let e₂ : FractionRing Λ ⊗[Λ] N ≃ₐ[Λ] K' ⊗[Λ] (Λ ⊗[B₀] W) := Algebra.TensorProduct.congr e₁ eN
  let e₃ : K' ⊗[Λ] (Λ ⊗[B₀] W) ≃ₐ[Λ] K' ⊗[B₀] W :=
    (Algebra.TensorProduct.cancelBaseChange B₀ Λ Λ K' W)
  exact isTamelyRamifiedAt_of_isTameAlgebra p E K' (K' ⊗[B₀] W) h N (e₂.trans e₃) Q hQ

/-- XIII.2.3 c) from tameness at the local ring `E = Λ_p`: let `N ≅ Λ ⊗_{B₀} W` with `W` étale over
`B₀`, tamely ramified over the discrete valuation ring `E`. Then every prime over `p` of the
normalization of `Λ` in `Frac Λ ⊗_Λ N` is tamely ramified over `Λ`. -/
theorem isTamelyRamifiedAt_of_isTameAtLocalRing {Λ B₀ W N E : Type u} [CommRing Λ] [IsDomain Λ]
    [CommRing B₀] [CommRing W] [Algebra B₀ W] [Algebra.Etale B₀ W] [CommRing N] [Algebra Λ N]
    (g : B₀ →+* Λ) (p : Ideal Λ) [p.IsPrime] [CommRing E] [Algebra Λ E] [IsLocalization.AtPrime E p]
    [IsDomain E] [IsDiscreteValuationRing E]
    (eN : letI := g.toAlgebra
      Nonempty (N ≃ₐ[Λ] Λ ⊗[B₀] W))
    (h : IsTameAtLocalRing W ((algebraMap Λ E).comp g))
    (Q : Ideal (integralClosure Λ (FractionRing Λ ⊗[Λ] N))) [Q.IsPrime] (hQ : Q.LiesOver p) :
    IsTamelyRamifiedAt Λ Q := by
  let a₁ : Algebra B₀ Λ := g.toAlgebra
  obtain ⟨eN⟩ := eN
  let K' := FractionRing E
  let a₂ : Algebra Λ K' := ((algebraMap E K').comp (algebraMap Λ E)).toAlgebra
  let a₃ : Algebra B₀ K' := ((algebraMap E K').comp ((algebraMap Λ E).comp g)).toAlgebra
  have t₁ : @IsScalarTower Λ E K' _ _ a₂.toSMul :=
    @IsScalarTower.of_algebraMap_eq Λ E K' _ _ _ _ _ a₂ fun _ ↦ rfl
  have t₂ : @IsScalarTower B₀ Λ K' a₁.toSMul a₂.toSMul a₃.toSMul :=
    @IsScalarTower.of_algebraMap_eq B₀ Λ K' _ _ _ a₁ a₂ a₃ fun _ ↦ rfl
  exact @isTamelyRamifiedAt_of_isTameAlgebra_tensorProduct Λ B₀ W N E K' _ _ _ _ _ _ _ _ p _ _ _ _ _
    _ _ _ _ a₂ t₁ a₁ a₃ t₂ eN h Q _ hQ

end SGA.SGA1.ExposeXIII
