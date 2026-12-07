/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GaloisDualBasis
import SGA.Foundations.Ramification.InertiaAfterRoot
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothCore

/-!
# SGA 4 XV 3.1: two levels

Let `Ω/Q` be a Galois extension with a dual basis `a i`, `b i`, up to a factor `c` (`GaloisDualBasis`). It is defined over a noetherian normal domain
`R₁`, with normalization `N₁`. Let `R₂` be a noetherian normal domain, integral over `R₁`, which contains a root of high order of `c`. Suppose that `R₂` is
smooth over a noetherian normal domain `A₂`, as well as `R₂/t`, and that `Ω` splits along `t = 0`. Then the normalization of `R₂` is étale over `R₂` near
`t = 0` (`exists_normalization_etale_away`). This is the proof of SGA 4 XV 3.1, with the two rings `A` and `A₁` of SGA.
-/

universe u

open IsLocalRing

namespace SGA.SGA1.ExposeXIII

/-- A ring map with values in the image of an injective map. -/
theorem exists_ringHom_of_forall_mem_range {X Y Z : Type*} [CommRing X] [CommRing Y] [CommRing Z] (φ : X →+* Z) (ψ : Y →+* Z)
    (hψ : Function.Injective ψ) (h : ∀ x, φ x ∈ ψ.range) : ∃ θ : X →+* Y, ∀ x, ψ (θ x) = φ x := by
  choose θ hθ using h
  exact ⟨{ toFun := θ
           map_one' := hψ (by rw [hθ, map_one, map_one])
           map_mul' := fun x y => hψ (by rw [hθ, map_mul, map_mul, hθ, hθ])
           map_zero' := hψ (by rw [hθ, map_zero, map_zero])
           map_add' := fun x y => hψ (by rw [hθ, map_add, map_add, hθ, hθ]) }, hθ⟩

section Dual

variable {Q Ω : Type*} [Field Q] [Field Ω] [Algebra Q Ω] {ι : Type*} [Fintype ι] {a b : ι → Ω} {c : Ω} {N : Type*} [CommRing N]
  [MulSemiringAction Gal(Ω/Q) N] {j : N →+* Ω}

open Classical in
/-- The inertia groups are trivial where `c ≠ 0`. -/
theorem eq_one_of_mem_inertia_of_dual (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then c else 0) (hj : Function.Injective j)
    (hjg : ∀ (g : Gal(Ω/Q)) x, j (g • x) = g (j x)) (ha : ∀ i, a i ∈ j.range) (hb : ∀ i, b i ∈ j.range) {γ : N} (hγ : j γ = c)
    (P : Ideal N) (hP : γ ∉ P) (g : Gal(Ω/Q)) (hg : g ∈ P.inertia Gal(Ω/Q)) : g = 1 := by
  choose α hα using ha
  choose β hβ using hb
  by_contra hne
  refine hP ?_
  have h0 : ∑ i, α i * g • β i = 0 := hj (by
    rw [map_sum, map_zero]
    simp_rw [map_mul, hjg, hα, hβ]
    rw [hab, ite_eq_right hne])
  have h1 : ∑ i, α i * β i = γ := hj (by
    rw [map_sum, hγ]
    simp_rw [map_mul, hα, hβ]
    have := hab 1
    simpa using this)
  have h2 : γ = -∑ i, α i * (g • β i - β i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, h0, h1, zero_sub, neg_neg]
  rw [h2]
  exact P.neg_mem (P.sum_mem fun i _ => P.mul_mem_left _ (hg _))

end Dual

open Classical in
/-- **SGA 4 XV 3.1.** Let `Ω/Q` be a finite Galois extension with a dual basis `a i`, `b i`, up to the factor `c`. Suppose that it is defined over a
noetherian normal domain `N₁ ⊆ Ω`, stable by the Galois group, which contains the `a i` and the `b i`, and let `M` bound the valuations of `c` in
codimension one on `N₁`. Let `A₂` be a noetherian normal domain, and `R₂ ⊆ Q` a smooth `A₂`-algebra such that the extension is defined over `R₂`. Let
`t ∈ R₂` be such that `R₂/t` is a domain, smooth over `A₂`, and `c ≠ 0` in `R₂/t`. Suppose that `R₂` is integral over `N₁`, and contains `x` whose power
of exponent `|G| ^ M` is `c`, where `|G|` is invertible. Let `s` be a map to a field from a ring which contains the integral closure of `R₂` in `Ω`, such
that `s` extends the map `R₂ → R₂/t` and that the values of `s` at the `a i` are in the fraction field of `R₂/t`. Then the normalization `N₂` of `R₂` is étale over `R₂`
near any point of `t = 0`. -/
theorem exists_normalization_etale_away {Q Ω : Type u} [Field Q] [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω]
    {ι : Type*} [Fintype ι] {a b : ι → Ω} {c : Ω} (hc : c ≠ 0) (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then c else 0)
    -- the first level
    {N₁ : Type u} [CommRing N₁] [IsDomain N₁] [IsNoetherianRing N₁] [IsIntegrallyClosed N₁] [MulSemiringAction Gal(Ω/Q) N₁] (j₁ : N₁ →+* Ω)
    (hj₁ : Function.Injective j₁) (hj₁g : ∀ (g : Gal(Ω/Q)) x, j₁ (g • x) = g (j₁ x)) (ha₁ : ∀ i, a i ∈ j₁.range) (hb₁ : ∀ i, b i ∈ j₁.range)
    (hGu : IsUnit (Nat.card Gal(Ω/Q) : N₁)) {γ : N₁} (hγ : j₁ γ = c) {M : ℕ}
    (hM : ∀ (P : Ideal N₁) [P.IsPrime], P.height = 1 →
      algebraMap N₁ (Localization.AtPrime P) γ ∉ maximalIdeal (Localization.AtPrime P) ^ (M + 1))
    -- the second level
    {A₂ R₂ : Type u} [CommRing A₂] [IsDomain A₂] [IsNoetherianRing A₂] [IsIntegrallyClosed A₂] [CommRing R₂] [IsDomain R₂] [Algebra A₂ R₂]
    [Algebra.Smooth A₂ R₂] (Q₂ : Type u) [Field Q₂] [Algebra R₂ Q₂] [IsFractionRing R₂ Q₂] [Algebra Q₂ Q] [Algebra Q₂ Ω] [IsScalarTower Q₂ Q Ω]
    [Algebra R₂ Ω] [IsScalarTower R₂ Q₂ Ω] (c₂ : A₂) (hc₂ : algebraMap R₂ Ω (algebraMap A₂ R₂ c₂) = c) (hn : (Module.finrank Q Ω : Q₂) ≠ 0)
    (ha : ∀ i, IsIntegral R₂ (a i)) (hb : ∀ i, IsIntegral R₂ (b i)) (hta : ∀ i, Algebra.trace Q Ω (a i) ∈ (algebraMap Q₂ Q).range)
    (htb : ∀ i, Algebra.trace Q Ω (b i) ∈ (algebraMap Q₂ Q).range)
    (haa : ∀ i j k, Algebra.trace Q Ω (b i * (a j * a k)) ∈ (algebraMap Q₂ Q).range)
    (hga : ∀ i j (g : Gal(Ω/Q)), Algebra.trace Q Ω (b i * g (a j)) ∈ (algebraMap Q₂ Q).range)
    (hgb : ∀ i j (g : Gal(Ω/Q)), Algebra.trace Q Ω (b i * g (b j)) ∈ (algebraMap Q₂ Q).range)
    (h12 : ∀ y ∈ j₁.range, IsIntegral R₂ y ∧ ∀ i, Algebra.trace Q Ω (b i * y) ∈ (algebraMap Q₂ Q).range)
    (h21 : ∀ r : R₂, j₁.IsIntegralElem (algebraMap R₂ Ω r)) (x : R₂)
    (hx : algebraMap R₂ Ω x ^ (Nat.card Gal(Ω/Q) ^ M) = c)
    -- the hypersurface
    (t : R₂) [ht : (Ideal.span {t}).IsPrime] [Algebra.Smooth A₂ (R₂ ⧸ Ideal.span {t})] (ht0 : t ≠ 0) (hct : ¬ t ∣ algebraMap A₂ R₂ c₂)
    {F' : Type*} [Field F'] (F : Type u) [Field F] [Algebra (R₂ ⧸ Ideal.span {t}) F] [IsFractionRing (R₂ ⧸ Ideal.span {t}) F] [Algebra F F']
    (S : Subring Ω) (hS : ∀ y : Ω, IsIntegral R₂ y → y ∈ S) (s : S →+* F')
    (hs : ∀ r : R₂, s ⟨algebraMap R₂ Ω r, hS _ isIntegral_algebraMap⟩ =
      algebraMap F F' (algebraMap (R₂ ⧸ Ideal.span {t}) F (Ideal.Quotient.mk _ r)))
    (hsa : ∀ i, s ⟨a i, hS _ (ha i)⟩ ∈ (algebraMap F F').range) (𝔮 : Ideal R₂) [𝔮.IsPrime] (ht𝔮 : t ∈ 𝔮) :
    ∃ (N : Type u) (_ : CommRing N) (_ : Algebra R₂ N) (_ : Module.Finite R₂ N) (j : N →+* Ω), Function.Injective j ∧
      (∀ r, j (algebraMap R₂ N r) = algebraMap R₂ Ω r) ∧
      (∀ i, a i ∈ j.range) ∧ (∀ (y : N) i, ∃ r : R₂, algebraMap R₂ Ω r = algebraMap Q Ω (Algebra.trace Q Ω (b i * j y))) ∧
      ∃ f ∉ 𝔮, Algebra.Etale R₂ (Localization.Away (algebraMap R₂ N f)) := by
  let G := Gal(Ω/Q)
  have hR₂noeth : IsNoetherianRing R₂ := Algebra.FiniteType.isNoetherianRing A₂ R₂
  have hR₂ic : IsIntegrallyClosed R₂ := isIntegrallyClosed_of_smooth (A := A₂)
  have hcQ : c ∈ (algebraMap Q₂ Ω).range := ⟨algebraMap R₂ Q₂ (algebraMap A₂ R₂ c₂), by
    rw [← IsScalarTower.algebraMap_apply R₂ Q₂ Ω, hc₂]⟩
  obtain ⟨N, _, _, _, _, _, _, hGN, j, hj, hjR, hjg, hjr⟩ :=
    GaloisDualBasis.exists_normalization hc hab R₂ Q₂ hcQ hn ha hb hta htb haa hga hgb
  have hjrange : ∀ y ∈ j₁.range, y ∈ j.range := fun y hy => (hjr y).2 (h12 y hy)
  have hajr : ∀ i, a i ∈ j.range := fun i => hjrange _ (ha₁ i)
  have hbjr : ∀ i, b i ∈ j.range := fun i => hjrange _ (hb₁ i)
  have hNnoeth : IsNoetherianRing N := IsNoetherianRing.of_finite R₂ N
  have hRN : Function.Injective (algebraMap R₂ N) := by
    have h1 : Function.Injective (algebraMap R₂ Ω) := by
      rw [IsScalarTower.algebraMap_eq R₂ Q₂ Ω]
      exact (algebraMap Q₂ Ω).injective.comp (IsFractionRing.injective R₂ Q₂)
    intro x y hxy
    exact h1 (by rw [← hjR, ← hjR, hxy])
  -- the traces are in `R₂`
  have htr : ∀ (y : N) i, ∃ r : R₂, algebraMap R₂ Ω r = algebraMap Q Ω (Algebra.trace Q Ω (b i * j y)) := by
    intro y i
    obtain ⟨hy1, hy2⟩ := (hjr (j y)).1 ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hy2 i
    have hgR : ∀ (g : Gal(Ω/Q)) (r : R₂), g (algebraMap R₂ Ω r) = algebraMap R₂ Ω r := fun g r => by
      rw [IsScalarTower.algebraMap_apply R₂ Q₂ Ω, IsScalarTower.algebraMap_apply Q₂ Q Ω]
      exact g.commutes _
    have h1 : IsIntegral R₂ (algebraMap Q Ω (Algebra.trace Q Ω (b i * j y))) := by
      rw [trace_eq_sum_automorphisms]
      refine IsIntegral.sum _ fun g _ => ?_
      let gR : Ω →ₐ[R₂] Ω := { (g : Ω →ₐ[Q] Ω).toRingHom with commutes' := hgR g }
      exact ((hb i).mul hy1).map gR
    rw [← hz, ← IsScalarTower.algebraMap_apply Q₂ Q Ω] at h1
    have h2 : IsIntegral R₂ z := (isIntegral_algHom_iff (IsScalarTower.toAlgHom R₂ Q₂ Ω) (algebraMap Q₂ Ω).injective).1 h1
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    refine ⟨r, ?_⟩
    rw [IsScalarTower.algebraMap_apply R₂ Q₂ Ω, hr, ← hz, ← IsScalarTower.algebraMap_apply Q₂ Q Ω]
  refine ⟨N, inferInstance, inferInstance, inferInstance, j, hj, hjR, hajr, htr, ?_⟩
  -- the map `N₁ → N`
  obtain ⟨e', he'⟩ := exists_ringHom_of_forall_mem_range j₁ j hj fun y => hjrange _ ⟨y, rfl⟩
  let : Algebra N₁ N := e'.toAlgebra
  have halg : ∀ y, algebraMap N₁ N y = e' y := fun _ => rfl
  have hinj : FaithfulSMul N₁ N := (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y hxy => hj₁ (by
    rw [← he', ← he', ← halg, ← halg, hxy])
  have hint : Algebra.IsIntegral N₁ N := ⟨fun y => by
    let : Algebra N₁ Ω := j₁.toAlgebra
    let C := integralClosure N₁ Ω
    let iC : R₂ →+* C := (algebraMap R₂ Ω).codRestrict C.toSubring h21
    have h1 : IsIntegral C (j y) := by
      obtain ⟨p, hp, hpy⟩ := ((hjr (j y)).1 ⟨y, rfl⟩).1
      refine ⟨p.map iC, hp.map iC, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpy
    have h2 : IsIntegral N₁ (j y) := isIntegral_trans (R := N₁) (A := C) _ h1
    let j' : N →ₐ[N₁] Ω := { j with commutes' := he' }
    exact (isIntegral_algHom_iff j' hj).1 h2⟩
  have hdistrib : SMulDistribClass Gal(Ω/Q) N₁ N := ⟨fun g x y => hj (by
    rw [hjg, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, hjg, halg, halg, he', he', hj₁g])⟩
  have hfaith : FaithfulSMul Gal(Ω/Q) N₁ := ⟨fun {g h} hgh => by
    have h1 : ∀ i, (h⁻¹ * g) (b i) = b i := fun i => by
      obtain ⟨β, hβ⟩ := hb₁ i
      have h2 : g (b i) = h (b i) := by rw [← hβ, ← hj₁g, ← hj₁g, hgh]
      rw [AlgEquiv.mul_apply, h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have h2 := hab (h⁻¹ * g)
    have h3 := hab 1
    simp only [h1, AlgEquiv.one_apply, ite_true] at h2 h3
    rw [h3] at h2
    by_contra hne
    rw [ite_eq_right (fun h4 => hne (inv_mul_eq_one.1 h4).symm)] at h2
    exact hc h2⟩
  have hjγ : ∀ {γ' : N}, j γ' = c → ∀ (P : Ideal N) [P.IsPrime], γ' ∉ P → ∀ g ∈ P.inertia Gal(Ω/Q), g = 1 :=
    fun hγ' P _ hP g hg => eq_one_of_mem_inertia_of_dual hab hj hjg hajr hbjr hγ' P hP g hg
  have hcodim : ∀ (P : Ideal N) [P.IsPrime], P.height = 1 → ∀ g ∈ P.inertia Gal(Ω/Q), g = 1 := by
    intro P _ hP g hg
    refine Ideal.eq_one_of_mem_inertia_of_root (N := N₁) hGu (c := γ)
      (fun P' _ hP' g' hg' => eq_one_of_mem_inertia_of_dual hab hj₁ hj₁g ha₁ hb₁ hγ P' hP' g' hg') hM (x := algebraMap R₂ N x) ?_ ?_ P hP g hg
    · intro g
      exact hj (by rw [hjg, hjR, IsScalarTower.algebraMap_apply R₂ Q₂ Ω, IsScalarTower.algebraMap_apply Q₂ Q Ω]; exact g.commutes _)
    · exact hj (by rw [map_pow, hjR, hx, halg, he', hγ])
  -- the map to `F`
  let incl : N →+* S := j.codRestrict S fun y => hS _ ((hjr _).1 ⟨y, rfl⟩).1
  let q : R₂ →+* F := (algebraMap (R₂ ⧸ Ideal.span {t}) F).comp (Ideal.Quotient.mk _)
  have hq : ∀ r : R₂, s ⟨algebraMap R₂ Ω r, hS _ isIntegral_algebraMap⟩ = algebraMap F F' (q r) := hs
  have hqc : q (algebraMap A₂ R₂ c₂) ≠ 0 := fun h0 => hct (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 (IsFractionRing.injective (R₂ ⧸ Ideal.span {t}) F (h0.trans (map_zero _).symm))))
  have hsF : ∀ y : N, s (incl y) ∈ (algebraMap F F').range := by
    intro y
    choose r hr using htr y
    have h1 : (⟨algebraMap R₂ Ω (algebraMap A₂ R₂ c₂), hS _ isIntegral_algebraMap⟩ : S) * incl y =
        ∑ i, (⟨a i, hS _ (ha i)⟩ : S) * ⟨algebraMap R₂ Ω (r i), hS _ isIntegral_algebraMap⟩ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      change algebraMap R₂ Ω (algebraMap A₂ R₂ c₂) * j y = ∑ i, a i * algebraMap R₂ Ω (r i)
      simp_rw [hc₂, hr]
      exact GaloisDualBasis.mul_eq_sum_trace hab (j y)
    have h2 := congrArg s h1
    rw [map_mul, map_sum, hq] at h2
    choose z hz using hsa
    have h3 : s (incl y) = algebraMap F F' ((q (algebraMap A₂ R₂ c₂))⁻¹ * ∑ i, z i * q (r i)) := by
      rw [map_mul, map_inv₀, eq_inv_mul_iff_mul_eq₀ (by rwa [Ne, map_eq_zero]), h2, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hq, hz]
    exact ⟨_, h3.symm⟩
  obtain ⟨sF, hsF'⟩ := exists_ringHom_of_forall_mem_range (s.comp incl) (algebraMap F F') (algebraMap F F').injective hsF
  have hsFR : ∀ r, sF (algebraMap R₂ N r) = q r := fun r => (algebraMap F F').injective (by
    rw [hsF', ← hq]
    exact congrArg s (Subtype.ext (hjR r)))
  refine exists_etale_away_of_split (A := A₂) hRN c₂ t ht0 hct (fun P _ hP => hjγ (by rw [hjR, hc₂]) P hP) hcodim F sF hsFR ?_ 𝔮 ht𝔮
  intro g hg
  by_contra hne
  choose α hα using hajr
  choose β hβ using hbjr
  have h0 : ∑ i, α i * g • β i = 0 := hj (by
    rw [map_sum, map_zero]
    simp_rw [map_mul, hjg, hα, hβ]
    rw [hab, ite_eq_right hne])
  have h1 : ∑ i, α i * β i = algebraMap R₂ N (algebraMap A₂ R₂ c₂) := hj (by
    rw [map_sum, hjR, hc₂]
    simp_rw [map_mul, hα, hβ]
    have := hab 1
    simpa using this)
  have h2 := congrArg sF h0
  have h3 := congrArg sF h1
  rw [map_sum, map_zero] at h2
  rw [map_sum, hsFR] at h3
  simp only [map_mul, hg] at h2 h3
  exact hqc (h3.symm.trans h2)

end SGA.SGA1.ExposeXIII
