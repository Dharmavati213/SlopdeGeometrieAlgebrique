/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothPoints

/-!
# SGA 4 XV 2.1: local rings which are unions of smooth algebras

Let `O` be a strictly henselian normal domain with separably closed fraction field, and `C` a local normal domain over `O` which is a union of smooth `O`-algebras, such that
étale neighbourhoods of the closed point of `C` have sections (for instance a strict localization of a smooth scheme over `O`). Then a Galois covering of the generic
fibre of `C`, of degree invertible in `O`, has a section (`exists_section_of_isUnionSmooth`).
-/

universe u

open scoped TensorProduct
open IsLocalRing

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- The local ring `C` is a union of smooth subalgebras, and the étale neighbourhoods of its closed point over these algebras map to `C`. -/
def IsUnionSmooth (O : Type u) [CommRing O] (C : Type u) [CommRing C] [IsLocalRing C] [Algebra O C] : Prop :=
  ∀ W : Finset C, ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra O R) (_ : Algebra.Smooth O R) (m : R →ₐ[O] C),
    Function.Injective m ∧ (∀ w ∈ W, w ∈ Set.range m) ∧
    ∀ (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] (𝔮' : Ideal R') [𝔮'.IsPrime],
      𝔮'.comap (algebraMap R R') = (maximalIdeal C).comap (m : R →+* C) → ∃ ψ : R' →+* C, ∀ r, ψ (algebraMap R R' r) = m r

set_option maxHeartbeats 1600000 in
-- the algebra structures on the finite level
open Classical in
/-- SGA 4 XV 2.1, for a local ring `C` which is a union of smooth `O`-algebras. Let `S` be the localization of `C` at the nonzero elements of `O`, and `Ω` a finite Galois
extension of the fraction field of `C`, of degree invertible in `O`, such that the integral closure of `S` in `Ω` is étale over `S`. Then this integral closure has a
section over `S`. -/
theorem exists_section_of_isUnionSmooth {O : Type u} [CommRing O] [IsDomain O] [IsStrictlyHenselian O] [IsIntegrallyClosed O] (K : Type u) [Field K] [Algebra O K]
    [IsFractionRing O K] [IsSepClosed K] {C : Type u} [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [IsLocalRing C] [Algebra O C]
    (hm : maximalIdeal O ≤ (maximalIdeal C).comap (algebraMap O C)) (hOC : Function.Injective (algebraMap O C)) (hC : IsUnionSmooth O C)
    (S : Type u) [CommRing S] [Algebra C S] [IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors O)) S] {Q Ω : Type u} [Field Q] [Field Ω] [Algebra Q Ω]
    [FiniteDimensional Q Ω] [IsGalois Q Ω] [Algebra S Q] [IsFractionRing S Q] [Algebra S Ω] [IsScalarTower S Q Ω] (hn : IsUnit (Nat.card Gal(Ω/Q) : O))
    [Algebra.Etale S (integralClosure S Ω)] : ∃ φ : integralClosure S Ω →+* S, ∀ r, φ (algebraMap S _ r) = r := by
  let G := Gal(Ω/Q)
  let tr := Algebra.trace Q Ω
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors O)
  have hM : M ≤ nonZeroDivisors C := by
    rintro _ ⟨o, ho, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero ho (hOC (h.trans (map_zero _).symm))
  have hdomS : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have hicS : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization (S := S) M hM
  have hCS : Function.Injective (algebraMap C S) := IsLocalization.injective S hM
  have hSΩ : Function.Injective (algebraMap S Ω) := by
    rw [IsScalarTower.algebraMap_eq S Q Ω]
    exact (algebraMap Q Ω).injective.comp (IsFractionRing.injective S Q)
  -- the integral closure is a principal covering
  let E := integralClosure S Ω
  have hfrE : IsFractionRing E Ω := integralClosure.isFractionRing_of_finite_extension Q Ω
  have hcommS : SMulCommClass G S Ω := ⟨fun g r ω => by
    rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← algebraMap_smul Q r ω, map_smul, algebraMap_smul]⟩
  have hGE : IsGaloisGroup G S E := IsGaloisGroup.of_isFractionRing G S E Q Ω
  have hfaith := hGE.faithful
  have hcommE := hGE.commutes
  have hinvE := hGE.isInvariant
  have hSE : Function.Injective (algebraMap S E) := fun x y h => hSΩ (congrArg Subtype.val h)
  have hEprin : IsPrincipalCovering S E G := IsPrincipalCovering.of_inertia_eq_bot hSE fun P hP g hg =>
    eq_one_of_mem_inertia (B := S) (fun e he => IsIdempotentElem.iff_eq_zero_or_one.1 he)
      (fun g hg => hfaith.eq_of_smul_eq_smul fun a => by rw [hg, one_smul]) P hP.ne_top g hg
  obtain ⟨n, x, y, hxy1, hxy2⟩ := hEprin.exists_dual
  let a : Fin n → Ω := fun i => x i
  let b : Fin n → Ω := fun i => y i
  have hab : ∀ g : G, ∑ i, a i * g (b i) = if g = 1 then 1 else 0 := by
    intro g
    have hcoe : ∀ i, a i * g (b i) = ((x i * g • y i : E) : Ω) := fun i => rfl
    simp_rw [hcoe]
    rw [← AddSubmonoidClass.coe_finsetSum]
    split_ifs with hg
    · subst hg
      simp only [one_smul]
      rw [hxy1]
      rfl
    · rw [hxy2 g hg]
      rfl
  -- the finite data
  have hnum : ∀ z : S, ∃ (c : C) (o : O), o ≠ 0 ∧ z * algebraMap C S (algebraMap O C o) = algebraMap C S c := fun z => by
    obtain ⟨⟨c, _, o, ho, rfl⟩, h⟩ := IsLocalization.surj M z
    exact ⟨c, o, nonZeroDivisors.ne_zero ho, h⟩
  choose num den hden hnd using hnum
  have hfrac : ∀ z : Q, ∃ u v : S, v ≠ 0 ∧ algebraMap S Q v * z = algebraMap S Q u := fun z => by
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    exact ⟨u, v, nonZeroDivisors.ne_zero hv, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv)⟩
  choose u v hv huv using hfrac
  have haint : ∀ i, IsIntegral S (a i) := fun i => (x i).2
  have hbint : ∀ i, IsIntegral S (b i) := fun i => (y i).2
  choose pa hpa hpa' using haint
  choose pb hpb hpb' using hbint
  let Z : Finset Q := (Finset.univ.image fun i => tr (a i)) ∪ (Finset.univ.image fun i => tr (b i)) ∪
    (Finset.univ.image fun p : Fin n × Fin n × Fin n => tr (b p.1 * (a p.2.1 * a p.2.2))) ∪
    (Finset.univ.image fun p : Fin n × Fin n × G => tr (b p.1 * p.2.2 (a p.2.1))) ∪
    (Finset.univ.image fun p : Fin n × Fin n × G => tr (b p.1 * p.2.2 (b p.2.1)))
  let WS : Finset S := Z.image u ∪ Z.image v ∪ (Finset.univ.biUnion fun i => (pa i).coeffs) ∪ (Finset.univ.biUnion fun i => (pb i).coeffs)
  obtain ⟨R, _, _, _, _, m, hmi, hmW, hlift⟩ := hC (WS.image num)
  -- the finite level
  have hOR : ∀ o : O, m (algebraMap O R o) = algebraMap O C o := m.commutes
  have hORi : Function.Injective (algebraMap O R) := fun o o' h => hOC (by rw [← hOR, ← hOR, h])
  let MR := Algebra.algebraMapSubmonoid R (nonZeroDivisors O)
  have hMR : MR ≤ nonZeroDivisors R := by
    rintro _ ⟨o, ho, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero ho (hORi (h.trans (map_zero _).symm))
  obtain ⟨S₁, _, _, _⟩ : ∃ (S₁ : Type u) (_ : CommRing S₁) (_ : Algebra R S₁), IsLocalization MR S₁ := ⟨Localization MR, inferInstance, inferInstance, inferInstance⟩
  have hdom₁ : IsDomain S₁ := IsLocalization.isDomain_of_le_nonZeroDivisors S₁ hMR
  have hicR : IsIntegrallyClosed R := isIntegrallyClosed_of_smooth (A := O)
  have hic₁ : IsIntegrallyClosed S₁ := isIntegrallyClosed_of_isLocalization (S := S₁) MR hMR
  have hnoeth₁ : IsNoetherianRing S₁ := by
    have h1 : IsNoetherianRing (K ⊗[O] R) := Algebra.FiniteType.isNoetherianRing K _
    have h2 : IsNoetherianRing (R ⊗[O] K) := isNoetherianRing_of_ringEquiv (K ⊗[O] R) (Algebra.TensorProduct.comm O K R).toRingEquiv
    exact isNoetherianRing_of_ringEquiv (R ⊗[O] K) (IsLocalization.algEquiv MR (R ⊗[O] K) S₁).toRingEquiv
  have hunit₁ : ∀ z : MR, IsUnit (((algebraMap C S).comp (m : R →+* C)) z) := by
    rintro ⟨_, o, ho, rfl⟩
    have h1 : ((algebraMap C S).comp (m : R →+* C)) (algebraMap O R o) = algebraMap C S (algebraMap O C o) := congrArg (algebraMap C S) (hOR o)
    rw [h1]
    exact IsLocalization.map_units S (⟨algebraMap O C o, o, ho, rfl⟩ : M)
  let m₁ : S₁ →+* S := IsLocalization.lift hunit₁
  have hm₁ : ∀ r : R, m₁ (algebraMap R S₁ r) = algebraMap C S (m r) := fun r => IsLocalization.lift_eq hunit₁ r
  have hm₁i : Function.Injective m₁ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨r, w⟩, hw⟩ := IsLocalization.surj MR z
    have h1 : algebraMap C S (m r) = 0 := by rw [← hm₁, ← hw, map_mul, hz, zero_mul]
    have h2 : r = 0 := hmi ((hCS (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
    simp only [h2, map_zero] at hw
    exact (IsLocalization.map_units S₁ w).mul_left_eq_zero.1 hw
  have hWS : ∀ z ∈ WS, z ∈ m₁.range := by
    intro z hz
    obtain ⟨r, hr⟩ := hmW (num z) (Finset.mem_image_of_mem num hz)
    let w : MR := ⟨algebraMap O R (den z), den z, mem_nonZeroDivisors_of_ne_zero (hden z), rfl⟩
    refine ⟨IsLocalization.mk' S₁ r w, ?_⟩
    have h1 := congrArg m₁ (IsLocalization.mk'_spec S₁ r w)
    rw [map_mul, hm₁, hm₁, hr, ← hnd z] at h1
    have h2 : m (w : R) = algebraMap O C (den z) := hOR _
    rw [h2] at h1
    exact (IsLocalization.map_units S (⟨algebraMap O C (den z), den z, mem_nonZeroDivisors_of_ne_zero (hden z), rfl⟩ : M)).mul_right_cancel h1
  let : Algebra S₁ S := m₁.toAlgebra
  have hSS₁ : ∀ r, algebraMap S₁ S r = m₁ r := fun _ => rfl
  let : Algebra S₁ Ω := ((algebraMap S Ω).comp m₁).toAlgebra
  have hΩ₁ : ∀ r, algebraMap S₁ Ω r = algebraMap S Ω (m₁ r) := fun _ => rfl
  have : IsScalarTower S₁ S Ω := .of_algebraMap_eq fun _ => rfl
  let Q₁ := FractionRing S₁
  have hinj₁ : Function.Injective ((algebraMap S Q).comp m₁) := (IsFractionRing.injective S Q).comp hm₁i
  let : Algebra Q₁ Q := (IsFractionRing.lift hinj₁).toAlgebra
  have hQ₁ : ∀ r, algebraMap Q₁ Q (algebraMap S₁ Q₁ r) = algebraMap S Q (m₁ r) := fun r => IsFractionRing.lift_algebraMap hinj₁ r
  let : Algebra Q₁ Ω := ((algebraMap Q Ω).comp (algebraMap Q₁ Q)).toAlgebra
  have : IsScalarTower Q₁ Q Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S₁ Q₁ Ω := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply Q₁ Q Ω, hQ₁, ← IsScalarTower.algebraMap_apply S Q Ω]
    rfl
  have hZ₁ : ∀ z ∈ Z, z ∈ (algebraMap Q₁ Q).range := by
    intro z hz
    obtain ⟨p, hp⟩ := hWS (u z) (by simp only [WS, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem u hz))))
    obtain ⟨q, hq⟩ := hWS (v z) (by simp only [WS, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem v hz))))
    exact (mem_range_fractionRing_iff m₁ hQ₁ z).2 ⟨p, q, hq ▸ hv z, by rw [hp, hq, huv]⟩
  have ha₁ : ∀ i, IsIntegral S₁ (a i) := fun i => by
    refine isIntegral_of_coeffs_mem_range m₁ hΩ₁ (hpa i) (hpa' i) fun r hr => hWS r ?_
    simp only [WS, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hr⟩))
  have hb₁ : ∀ i, IsIntegral S₁ (b i) := fun i => by
    refine isIntegral_of_coeffs_mem_range m₁ hΩ₁ (hpb i) (hpb' i) fun r hr => hWS r ?_
    simp only [WS, Finset.mem_union]
    exact Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hr⟩)
  have hZa : ∀ i, tr (a i) ∈ Z := fun i => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem (fun i => tr (a i)) (Finset.mem_univ i)))))
  have hZb : ∀ i, tr (b i) ∈ Z := fun i => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem (fun i => tr (b i)) (Finset.mem_univ i)))))
  have hZaa : ∀ i j k, tr (b i * (a j * a k)) ∈ Z := fun i j k => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem (fun p : Fin n × Fin n × Fin n => tr (b p.1 * (a p.2.1 * a p.2.2))) (Finset.mem_univ (i, j, k)))))
  have hZga : ∀ i j (g : G), tr (b i * g (a j)) ∈ Z := fun i j g => by
    simp only [Z, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem (fun p : Fin n × Fin n × G => tr (b p.1 * p.2.2 (a p.2.1))) (Finset.mem_univ (i, j, g))))
  have hZgb : ∀ i j (g : G), tr (b i * g (b j)) ∈ Z := fun i j g => by
    simp only [Z, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem (fun p : Fin n × Fin n × G => tr (b p.1 * p.2.2 (b p.2.1))) (Finset.mem_univ (i, j, g)))
  have hnQ : (Module.finrank Q Ω : Q₁) ≠ 0 := by
    intro h0
    have h1 : IsUnit (Nat.card G : Q) := by
      have := ((hn.map (algebraMap O C)).map (algebraMap C S)).map (algebraMap S Q)
      rwa [map_natCast, map_natCast, map_natCast] at this
    have h2 : (Nat.card G : Q) = algebraMap Q₁ Q (Module.finrank Q Ω : Q₁) := by
      rw [map_natCast, IsGalois.card_aut_eq_finrank]
    rw [h2, h0, map_zero] at h1
    exact not_isUnit_zero h1
  obtain ⟨N, _, _, _, _, _, _, hGN, j, hj, hjR, hjg, hjr⟩ := GaloisDualBasis.exists_normalization one_ne_zero hab S₁ Q₁ (one_mem _) hnQ ha₁ hb₁
    (fun i => hZ₁ _ (hZa i)) (fun i => hZ₁ _ (hZb i)) (fun i j k => hZ₁ _ (hZaa i j k)) (fun i j g => hZ₁ _ (hZga i j g)) (fun i j g => hZ₁ _ (hZgb i j g))
  have haj : ∀ i, a i ∈ j.range := fun i => (hjr _).2 ⟨ha₁ i, fun k => hZ₁ _ (hZga k i 1)⟩
  have hbj : ∀ i, b i ∈ j.range := fun i => (hjr _).2 ⟨hb₁ i, fun k => hZ₁ _ (hZgb k i 1)⟩
  -- the covering of the finite level
  have hcommN := hGN.commutes
  have hinvN := hGN.isInvariant
  have hS₁Ω : Function.Injective (algebraMap S₁ Ω) := hSΩ.comp hm₁i
  have hS₁N : Function.Injective (algebraMap S₁ N) := fun r s h => hS₁Ω (by rw [← hjR, ← hjR, h])
  choose α hα using haj
  choose β hβ using hbj
  have hprinN : IsPrincipalCovering S₁ N G := by
    refine IsPrincipalCovering.of_dual hS₁N (x := α) (y := β) (hj ?_) fun g hg => hj ?_
    · rw [map_sum, map_one]
      simp_rw [map_mul, hα, hβ]
      have h1 := hab 1
      rw [ite_eq_left rfl] at h1
      exact h1
    · rw [map_sum, map_zero]
      simp_rw [map_mul, hjg, hα, hβ]
      rw [hab, ite_eq_right hg]
  obtain ⟨R', _, _, _, 𝔮', _, hc𝔮', hφ⟩ := hasEtaleSection_of_smooth K (O := O) (R := R) ((maximalIdeal C).comap (m : R →+* C))
    (fun o ho => by
      have h1 := hm ho
      rw [Ideal.mem_comap] at h1
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have h2 : (m : R →+* C) (algebraMap O R o) = algebraMap O C o := hOR o
      rwa [h2]) S₁ hprinN hn
  obtain ⟨ψ, hψ⟩ := hlift R' 𝔮' hc𝔮'
  obtain ⟨φ₁, hφ₁⟩ := hφ S ((algebraMap C S).comp ψ) fun o ho => by
    rw [RingHom.comp_apply, hψ, hOR]
    exact IsLocalization.map_units S (⟨algebraMap O C o, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩ : M)
  -- the section
  have hφS : φ₁.comp (algebraMap S₁ N) = algebraMap S₁ S := by
    refine IsLocalization.ringHom_ext MR (RingHom.ext fun r => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hφ₁, hSS₁, hm₁, RingHom.comp_apply, hψ]
  let φ₁' : N →ₐ[S₁] S := { φ₁ with commutes' := fun r => RingHom.congr_fun hφS r }
  let Θ : S ⊗[S₁] N →ₐ[S₁] S := Algebra.TensorProduct.productMap (AlgHom.id S₁ S) φ₁'
  have hΘ : ∀ r : S, Θ (algebraMap S _ r) = r := fun r => by
    have h1 : algebraMap S (S ⊗[S₁] N) r = r ⊗ₜ 1 := rfl
    rw [h1]
    refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
    rw [map_one, mul_one]
    rfl
  have htr : ∀ (z : N) i, ∃ r : S₁, algebraMap S Ω (algebraMap S₁ S r) = algebraMap Q Ω (tr (b i * j z)) := by
    intro z i
    obtain ⟨hz1, hz2⟩ := (hjr (j z)).1 ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hz2 i
    have hgR : ∀ (g : G) (r : S₁), g (algebraMap S₁ Ω r) = algebraMap S₁ Ω r := fun g r => by
      rw [IsScalarTower.algebraMap_apply S₁ Q₁ Ω, IsScalarTower.algebraMap_apply Q₁ Q Ω]
      exact g.commutes _
    have h1 : IsIntegral S₁ (algebraMap Q Ω (tr (b i * j z))) := by
      rw [trace_eq_sum_automorphisms]
      refine IsIntegral.sum _ fun g _ => ?_
      let gR : Ω →ₐ[S₁] Ω := { (g : Ω →ₐ[Q] Ω).toRingHom with commutes' := hgR g }
      exact ((hb₁ i).mul hz1).map gR
    rw [← hw, ← IsScalarTower.algebraMap_apply Q₁ Q Ω] at h1
    have h2 : IsIntegral S₁ w := (isIntegral_algHom_iff (IsScalarTower.toAlgHom S₁ Q₁ Ω) (algebraMap Q₁ Ω).injective).1 h1
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    refine ⟨r, ?_⟩
    rw [← hw, ← IsScalarTower.algebraMap_apply Q₁ Q Ω, ← hr, ← IsScalarTower.algebraMap_apply S₁ Q₁ Ω]
    rfl
  obtain ⟨φ₂, hφ₂⟩ := GaloisDualBasis.exists_ringHom_of_tensor hab (R := S) (R₂ := S₁) j hj hjR (c₂ := 1) (by rw [map_one, map_one]) (fun i => ⟨α i, hα i⟩)
    (fun i => (y i).2) htr S (Θ : S ⊗[S₁] N →+* S) (by
      rw [map_one, map_one]
      exact (map_one Θ).symm ▸ isUnit_one)
  exact ⟨φ₂, fun r => (hφ₂ r).trans (hΘ r)⟩

end SGA.SGA1.ExposeXIII
