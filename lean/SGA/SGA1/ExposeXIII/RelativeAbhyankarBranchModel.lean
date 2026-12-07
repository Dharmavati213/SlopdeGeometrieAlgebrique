/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelExists

/-!
# SGA 1, Exposé XIII, 5.5: one branch of an arbitrary base

`exists_hasSections_quotientSpec`: let `𝔭` be a prime of `O = 𝒪^{sh}_{S,s̄}`, the kernel of a map to a
field `K`. Take a model of `V₁` over a finite type `ℤ`-algebra `R₀`, and suppose that it is tamely
ramified over every normal finite type subring `R` of `K`, integral over `O`, which contains the image
of `R₀` and a given finite set. Then some Kummer covering makes `V₁` trivial over `Spec O/𝔭`.

`modelIsTame_of_charZero`: tameness is automatic when `K` has characteristic `0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

/-- The ring of an étale covering of `D(∏ aᵢ) ⊆ Spec A` is finite étale over `A[1/∏ aᵢ]`. -/
lemma exists_algebra_away_fEt {A : Type u} [CommRing A] {I : Type} [Fintype I] (a : I → A)
    {U₁ : (Spec (.of A)).Opens} (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i))
    (V₁ : FEt (U₁ : Scheme.{u})) :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    ∃ (_ : Algebra (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤)),
      IsScalarTower A (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) ∧
      Module.Finite (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) ∧
      Algebra.Etale (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) := by
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  obtain ⟨e₁, he₁⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) (∏ i, a i) U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  have : IsAffine ((𝟭 Scheme.{u}).obj V₁.left) := this
  let ψ : CommRingCat.of A ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop
  let ψ₀ : CommRingCat.of (Localization.Away (∏ i, a i)) ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away (∏ i, a i)))).inv ≫ (V₁.hom ≫ e₁.hom).appTop
  let _ : Algebra A Γ(V₁.left, ⊤) := ψ.hom.toAlgebra
  let _ : Algebra (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) := ψ₀.hom.toAlgebra
  have hψ : CommRingCat.ofHom (algebraMap A (Localization.Away (∏ i, a i))) ≫ ψ₀ = ψ := by
    simp only [ψ, ψ₀]
    rw [← he₁, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc]
  obtain ⟨h₁, h₂⟩ := finite_and_etale_ΓSpecIso_inv_comp_appTop (V₁.hom ≫ e₁.hom)
  exact ⟨inferInstance, .of_algebraMap_eq fun x ↦ congr($(hψ.symm).hom x),
    RingHom.finite_algebraMap.mp h₁, RingHom.etale_algebraMap.mp h₂⟩

/-- Let `K` be a field over a henselian local ring `O` and `R₀ → O` of finite type over `ℤ`. Every
finite set of elements of `K` integral over `O` lies in a normal finite type subring `R` of `K`, which
contains the image of `R₀` and lies in a finite local `O`-subalgebra `C` of `K`. -/
lemma exists_normal_and_finite {O : Type u} [CommRing O] [HenselianLocalRing O] {R₀ : Type u}
    [CommRing R₀] [Algebra.FiniteType ℤ R₀] (ρ : R₀ →+* O) (K : Type u) [Field K] [Algebra O K]
    (S' : Finset K) (hS' : ∀ x ∈ S', IsIntegral O x) :
    ∃ (R : Subalgebra ℤ K) (C : Subalgebra O K), R.FG ∧ IsIntegrallyClosed R ∧ (↑S' : Set K) ⊆ R ∧
      (∀ x, algebraMap O K (ρ x) ∈ R) ∧ R ≤ C.restrictScalars ℤ ∧ Module.Finite O C ∧
      IsLocalRing C := by
  classical
  let φ : R₀ →+* K := (algebraMap O K).comp ρ
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ R₀).FG)
  let s : Finset K := T.image φ ∪ S'
  obtain ⟨R, hRfg, hsR, hRic, hRint⟩ := exists_subalgebra_isIntegrallyClosed s
  have hφR (x : R₀) : φ x ∈ R := by
    have hx : x ∈ Algebra.adjoin ℤ (↑T : Set R₀) := hT ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact hsR (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem φ hx)))
    | algebraMap n =>
      rw [eq_intCast, map_intCast]
      exact intCast_mem R n
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hsint (x : K) (hx : x ∈ s) : IsIntegral O x := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
      exact isIntegral_algebraMap
    · exact hS' x h
  have hRO (x : K) (hx : x ∈ R) : IsIntegral O x := by
    have h₁ := hRint x hx
    let D := integralClosure O K
    have hle : Algebra.adjoin ℤ (↑s : Set K) ≤ D.restrictScalars ℤ :=
      Algebra.adjoin_le fun y hy ↦ hsint y hy
    let i : Algebra.adjoin ℤ (↑s : Set K) →+* D := (Subalgebra.inclusion hle).toRingHom
    have h₂ : IsIntegral D x := by
      obtain ⟨p, hp, hpx⟩ := h₁
      refine ⟨p.map i, hp.map i, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpx
    exact isIntegral_trans (R := O) (A := D) x h₂
  obtain ⟨g, hg⟩ := hRfg
  let C : Subalgebra O K := Algebra.adjoin O (↑g : Set K)
  have hgR : (↑g : Set K) ⊆ R := hg ▸ Algebra.subset_adjoin
  have hCfin : Module.Finite O C := Algebra.finite_adjoin_of_finite_of_isIntegral g.finite_toSet
    fun x hx ↦ hRO x (hgR hx)
  have hRC : R ≤ C.restrictScalars ℤ := by
    have h₁ : Algebra.adjoin ℤ (↑g : Set K) ≤ C.restrictScalars ℤ :=
      Algebra.adjoin_le fun x hx ↦ (Algebra.subset_adjoin hx : x ∈ C)
    exact hg ▸ h₁
  exact ⟨R, C, ⟨g, hg⟩, hRic, fun x hx ↦ hsR (Finset.mem_coe.mpr (Finset.mem_union_right _ hx)),
    hφR, hRC, hCfin, HenselianLocalRing.isLocalRing_of_finite_of_isDomain O C⟩

section

variable {O A : Type u} [CommRing O] [IsStrictlyHenselian O] [CommRing A] [IsStrictlyHenselian A]
  [Algebra O A] [IsLocalHom (algebraMap O A)] {I κ : Type} [Fintype I] (a : I → A)
  {R₀ : Type u} [CommRing R₀] {B₀ : Type u} [CommRing B₀]
  [Algebra (MvPolynomial (I ⊕ κ) R₀) B₀] [Algebra.Etale (MvPolynomial (I ⊕ κ) R₀) B₀]
  (ρ : R₀ →+* O) (β : B₀ →+* A)

omit [IsStrictlyHenselian O] [IsStrictlyHenselian A] [IsLocalHom (algebraMap O A)]
  [Algebra.Etale (MvPolynomial (I ⊕ κ) R₀) B₀] in
/-- Over a normal base ring of characteristic `0`, models are tame. -/
theorem modelIsTame_of_charZero (C : Type u) [CommRing C] [Algebra O C] (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R] (r : R →+* C)
    {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R₀ B₀ i))
    (V₀ : FEt (U₀ : Scheme.{u})) :
    ModelIsTame (O := O) (A := A) (I := I) (κ := κ) (R₀ := R₀) β C R r V₀ := by
  intro Λ _ _ _ _ h g l hFE hmem _ _
  have hU : Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀ = PrimeSpectrum.basicOpen
      (∏ i : I, g (modelCoord (κ := κ) R₀ B₀ i)) := by
    rw [← map_prod, hU₀]
    rfl
  let V : FEt ((Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀ : Scheme.Opens _) : Scheme.{u}) :=
    (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U₀)).obj V₀
  let _ : Algebra Λ Γ(V.left, ⊤) := ((Scheme.ΓSpecIso (.of Λ)).inv ≫
    (V.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀).ι).appTop).hom.toAlgebra
  obtain ⟨_, _, _, _⟩ := exists_algebra_away_fEt
    (fun i : I ↦ g (modelCoord (κ := κ) R₀ B₀ i)) hU V
  exact isTamelyRamifiedAlong_of_formallyEtale_aeval_of_charZero (O := R) _ h hFE hmem
    (Localization.Away (∏ i : I, g (modelCoord (κ := κ) R₀ B₀ i))) Γ(V.left, ⊤)

/-- **One branch.** Let `K` be a field over `O` and `𝔭` the kernel of `O → K`. Take a model of `V₁`
over `R₀`, of finite type over `ℤ`, and a finite set `S' ⊆ K` of elements integral over `O`. If the
model is tame over every normal finite type subring `R ⊇ S'` of `K` (seen in a finite local subring
`C` of `K`), then `V₁` becomes trivial, over some finite local `O`-algebra `C` with kernel `𝔭`, after
adjoining roots of orders `nᵢ > 0` invertible in `A`. -/
theorem exists_finite_hasSections [Algebra.FiniteType ℤ R₀] [Finite κ]
    (ha : ∀ i, a i ∈ maximalIdeal A) {U₁ : (Spec (.of A)).Opens} (V₁ : FEt (U₁ : Scheme.{u}))
    (hβρ : ∀ x, β (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.C x)) =
      algebraMap O A (ρ x))
    (hβ : ∀ i, β (modelCoord (κ := κ) R₀ B₀ i) = a i) {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R₀ B₀ i))
    (V₀ : FEt (U₀ : Scheme.{u})) (u : (U₁ : Scheme.{u}) ⟶ U₀)
    (hu : u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β)) (eV : V₁ ≅ (FEt.pullback u).obj V₀)
    (K : Type u) [Field K] [Algebra O K] (S' : Finset K) (hS' : ∀ x ∈ S', IsIntegral O x)
    (ht : ∀ (C : Subalgebra O K) (R : Subalgebra ℤ K) (r : R →+* C), R.FG → IsIntegrallyClosed R →
      (↑S' : Set K) ⊆ R → (∀ x, (r x : K) = x) →
      ModelIsTame (O := O) (A := A) (I := I) (κ := κ) (R₀ := R₀) β C R r V₀) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsLocalRing C) (_ : Algebra O C) (_ : Module.Finite O C),
      RingHom.ker (algebraMap O C) = RingHom.ker (algebraMap O K) ∧
      ∃ n : I → ℕ, (∀ i, 0 < n i) ∧ (∀ i, IsUnit (n i : A)) ∧
        HasSections (pullback.snd V₁.hom
          (pullback.fst (kummerSpecToBase a U₁ n) (finiteSpec (O := O) C) ≫
            kummerSpec a n ∣_ U₁)) := by
  obtain ⟨R, C, hRfg, hRic, hS'R, hφR, hRC, hCfin, hClocal⟩ := exists_normal_and_finite ρ K S' hS'
  let r : R →+* C := (Subalgebra.inclusion hRC).toRingHom
  have hRnoeth : IsNoetherianRing R := by
    have : Algebra.FiniteType ℤ R := (Subalgebra.fg_iff_finiteType R).mp hRfg
    exact Algebra.FiniteType.isNoetherianRing ℤ R
  let ρR : R₀ →+* R := ((algebraMap O K).comp ρ).codRestrict R hφR
  have hρR (x : R₀) : r (ρR x) = algebraMap O C (ρ x) := Subtype.ext rfl
  obtain ⟨n, hn0, hn, hsec⟩ := exists_hasSections_of_model a ρ β ha V₁ hβρ hβ hU₀ V₀ u hu eV C R r ρR
    hρR (ht C R r hRfg hRic hS'R fun x ↦ rfl)
  refine ⟨C, inferInstance, hClocal, inferInstance, hCfin, ?_, n, hn0, hn, hsec⟩
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

omit [IsStrictlyHenselian A] [IsLocalHom (algebraMap O A)] in
/-- From a finite local algebra `C` with kernel `𝔭` down to `O/𝔭`, for the Kummer coverings. -/
theorem hasSections_kummerSpec_quotientSpec {U₁ : (Spec (.of A)).Opens}
    (V₁ : FEt (U₁ : Scheme.{u})) (n : I → ℕ)
    (h₁ : GeometricallyConnected (kummerSpecToBase (O := O) a U₁ n))
    (h₂ : UniversallySubmersive (kummerSpecToBase (O := O) a U₁ n)) (𝔭 : Ideal O) [𝔭.IsPrime]
    (C : Type u) [CommRing C] [IsLocalRing C] [Algebra O C] [Module.Finite O C]
    (hC : RingHom.ker (algebraMap O C) = 𝔭)
    (hsec : HasSections (pullback.snd V₁.hom
      (pullback.fst (kummerSpecToBase a U₁ n) (finiteSpec (O := O) C) ≫ kummerSpec a n ∣_ U₁))) :
    HasSections (pullback.snd V₁.hom (pullback.fst (kummerSpecToBase a U₁ n)
      (quotientSpec (O := .of O) 𝔭) ≫ kummerSpec a n ∣_ U₁)) := by
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  exact (hasSections_pullback_snd_iff _ _ _).mp (hasSections_quotientSpec_of_finite C
    (kummerSpecToBase a U₁ n) (pullback.snd V₁.hom (kummerSpec a n ∣_ U₁)) 𝔭 hC
    ((hasSections_pullback_snd_iff _ _ _).mpr hsec))

end

end SGA.SGA1.ExposeXIII
