/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.NormalFiniteType
import SGA.SGA1.ExposeXIII.RelativeAbhyankarBranch
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZeroPoint

/-!
# SGA 1, Exposé XIII, 5.5: from a model over a normal finite type ring to one branch

Let `O → A` be a local homomorphism of strictly henselian local rings, `aᵢ ∈ 𝔪_A` and `V₁` an étale
covering of `U₁ = D(∏ aᵢ) ⊆ Spec A`. A *model* of `V₁` is an étale algebra `B₀` over a polynomial
ring `R₀[tᵢ, u_k]`, maps `R₀ → O` and `B₀ → A` with `tᵢ ↦ aᵢ`, and an étale covering `V₀` of
`D(∏ tᵢ) ⊆ Spec B₀` whose inverse image is `V₁`.

`exists_hasSections_of_model`: let `𝔭` be a prime of `O`, the kernel of a map to a field `K`, and
`R ⊆ K` a normal subring of finite type over `ℤ`, integral over `O`, containing the image of `R₀`. If
`V₀` is tamely ramified along the `tᵢ` after base change to `R`, then some Kummer covering makes `V₁`
trivial over `Spec O/𝔭`. This is XIII 5.5 over the noetherian normal base `Spec R`
(`exists_fEt_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed`), transported to the branch.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

/-- "Sections through every point" depends on an étale covering only up to isomorphism. -/
lemma hasSections_pullback_snd_of_iso {S W : Scheme.{u}} {Y Y' : FEt S} (e : Y ≅ Y') (c : W ⟶ S)
    (h : HasSections (pullback.snd Y.hom c)) : HasSections (pullback.snd Y'.hom c) := by
  let E := (FEt.pullback c).mapIso e
  let m : pullback Y'.hom c ≅ pullback Y.hom c :=
    { hom := E.inv.left
      inv := E.hom.left
      hom_inv_id := congrArg (fun f ↦ f.left) E.inv_hom_id
      inv_hom_id := congrArg (fun f ↦ f.left) E.hom_inv_id }
  exact h.of_iso m (MorphismProperty.Over.w E.inv)

variable {O A : Type u} [CommRing O] [IsStrictlyHenselian O] [CommRing A] [IsStrictlyHenselian A]
  [Algebra O A] [IsLocalHom (algebraMap O A)] {I κ : Type} [Fintype I] (a : I → A)

/-- `X'₁ = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ) ⟶ X₁ = Spec A`. -/
noncomputable abbrev kummerSpec (n : I → ℕ) : Spec (.of (KummerAlgebra n a)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))

/-- `U'₁ ⟶ Spec O`. -/
noncomputable abbrev kummerSpecToBase (U₁ : (Spec (.of A)).Opens) (n : I → ℕ) :
    ((kummerSpec a n ⁻¹ᵁ U₁ : Scheme.Opens _) : Scheme.{u}) ⟶ Spec (.of O) :=
  (kummerSpec a n ⁻¹ᵁ U₁).ι ≫ kummerSpec a n ≫ Spec.map (CommRingCat.ofHom (algebraMap O A))

variable {R₀ : Type u} [CommRing R₀] {B₀ : Type u} [CommRing B₀]
  [Algebra (MvPolynomial (I ⊕ κ) R₀) B₀] [Algebra.Etale (MvPolynomial (I ⊕ κ) R₀) B₀]
  (ρ : R₀ →+* O) (β : B₀ →+* A)

variable (R₀ B₀) in
/-- The coordinate `tᵢ` of the model. -/
noncomputable abbrev modelCoord (i : I) : B₀ :=
  algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.X (Sum.inl i))

/-- The tameness needed of the model over `R`: for every noetherian local ring `Λ` with étale
coordinates over `R` which receives `B₀` and maps to `A ⊗_O C`, the covering `V₀` is tamely ramified
along the coordinates over `Λ`. -/
def ModelIsTame (C : Type u) [CommRing C] [Algebra O C] (R : Type u) [CommRing R] (r : R →+* C)
    {U₀ : (Spec (.of B₀)).Opens} (V₀ : FEt (U₀ : Scheme.{u})) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra R Λ]
    (h : κ → Λ) (g : B₀ →+* Λ) (l : Λ →+* A ⊗[O] C),
    (MvPolynomial.aeval (R := R) (Sum.elim (fun i : I ↦ g (modelCoord (κ := κ) R₀ B₀ i))
      h)).toRingHom.FormallyEtale →
    (∀ i : I, g (modelCoord (κ := κ) R₀ B₀ i) ∈ maximalIdeal Λ) →
    (∀ x, l (g x) = algebraMap A (A ⊗[O] C) (β x)) →
    (∀ x, l (algebraMap R Λ x) = 1 ⊗ₜ r x) →
    letI V := (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U₀)).obj V₀
    letI : Algebra Λ Γ(V.left, ⊤) := ((Scheme.ΓSpecIso (.of Λ)).inv ≫
      (V.hom ≫ (Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀).ι).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong (fun i : I ↦ g (modelCoord (κ := κ) R₀ B₀ i)) Γ(V.left, ⊤)

/-- The localization of a ring at the prime below a local ring maps to the local ring by a local
homomorphism. -/
lemma exists_isLocalHom_localization {B L : Type*} [CommRing B] [CommRing L] [IsLocalRing L]
    (ψ : B →+* L) : ∃ l : Localization.AtPrime ((maximalIdeal L).comap ψ) →+* L,
      IsLocalHom l ∧ ∀ x, l (algebraMap B _ x) = ψ x := by
  let q := (maximalIdeal L).comap ψ
  have hu (y : q.primeCompl) : IsUnit (ψ y) := by
    by_contra h
    exact y.2 h
  let l : Localization.AtPrime q →+* L := IsLocalization.lift (M := q.primeCompl) hu
  have hl (x : B) : l (algebraMap B _ x) = ψ x := IsLocalization.lift_eq _ _
  refine ⟨l, ⟨fun z hz ↦ ?_⟩, hl⟩
  obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
  have hx : x ∉ q := by
    intro hx
    have h₁ : l (IsLocalization.mk' _ x y) * ψ y = ψ x := by
      rw [← hl, ← hl, ← map_mul, IsLocalization.mk'_spec]
    have h₂ : IsUnit (ψ x) := h₁ ▸ hz.mul (hu y)
    exact hx h₂
  exact (IsLocalization.AtPrime.isUnit_mk'_iff _ q x y).mpr hx

/-- **XIII 5.5 on one branch.** A model of `V₁` over a noetherian normal domain `R` (with maps to a
finite local `O`-algebra `C`), tamely ramified along the coordinates, gives integers `nᵢ > 0`
invertible in `A` such that `V₁` becomes trivial over `C` after adjoining the roots `Tᵢ^{nᵢ} = aᵢ`. -/
theorem exists_hasSections_of_model (ha : ∀ i, a i ∈ maximalIdeal A) {U₁ : (Spec (.of A)).Opens}
    (V₁ : FEt (U₁ : Scheme.{u})) [Finite κ]
    (hβρ : ∀ x, β (algebraMap (MvPolynomial (I ⊕ κ) R₀) B₀ (MvPolynomial.C x)) =
      algebraMap O A (ρ x))
    (hβ : ∀ i, β (modelCoord (κ := κ) R₀ B₀ i) = a i) {U₀ : (Spec (.of B₀)).Opens}
    (hU₀ : U₀ = PrimeSpectrum.basicOpen (∏ i : I, modelCoord (κ := κ) R₀ B₀ i))
    (V₀ : FEt (U₀ : Scheme.{u})) (u : (U₁ : Scheme.{u}) ⟶ U₀)
    (hu : u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β)) (eV : V₁ ≅ (FEt.pullback u).obj V₀)
    (C : Type u) [CommRing C] [IsLocalRing C] [Algebra O C] [Module.Finite O C] (R : Type u)
    [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (r : R →+* C)
    (ρR : R₀ →+* R) (hρR : ∀ x, r (ρR x) = algebraMap O C (ρ x))
    (ht : ModelIsTame (O := O) (A := A) (I := I) (κ := κ) (R₀ := R₀) β C R r V₀) :
    ∃ n : I → ℕ, (∀ i, 0 < n i) ∧ (∀ i, IsUnit (n i : A)) ∧
      HasSections (pullback.snd V₁.hom
        (pullback.fst (kummerSpecToBase a U₁ n) (finiteSpec (O := O) C) ≫ kummerSpec a n ∣_ U₁)) := by
  classical
  let σ := I ⊕ κ
  let P₀ := MvPolynomial σ R₀
  let P := MvPolynomial σ R
  let _ : Algebra P₀ P := (MvPolynomial.map ρR).toAlgebra
  let BR := P ⊗[P₀] B₀
  let AC := A ⊗[O] C
  have hAC : IsLocalRing AC := tensorProduct_of_finite
  -- `B_R → A ⊗_O C`
  let ψP : P →+* AC := MvPolynomial.eval₂Hom
    ((Algebra.TensorProduct.includeRight : C →ₐ[O] AC).toRingHom.comp r)
    (fun v ↦ algebraMap A AC (β (algebraMap P₀ B₀ (MvPolynomial.X v))))
  let ψB : B₀ →+* AC := (algebraMap A AC).comp β
  have hψ : ψP.comp (algebraMap P₀ P) = ψB.comp (algebraMap P₀ B₀) := by
    refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
    · change ψP (MvPolynomial.map ρR (MvPolynomial.C x)) = algebraMap A AC (β _)
      rw [MvPolynomial.map_C, hβρ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      change (1 : A) ⊗ₜ[O] r (ρR x) = algebraMap O A (ρ x) ⊗ₜ[O] (1 : C)
      rw [hρR, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    · change ψP (MvPolynomial.map ρR (MvPolynomial.X v)) = algebraMap A AC (β _)
      rw [MvPolynomial.map_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  let _ : Algebra P₀ AC := (ψB.comp (algebraMap P₀ B₀)).toAlgebra
  let ψP' : P →ₐ[P₀] AC := { ψP with commutes' := fun x ↦ congr($hψ x) }
  let ψB' : B₀ →ₐ[P₀] AC := { ψB with commutes' := fun x ↦ rfl }
  let ψ : BR →ₐ[P₀] AC := Algebra.TensorProduct.lift ψP' ψB' fun _ _ ↦ Commute.all _ _
  -- the local ring `Λ`
  let q := (maximalIdeal AC).comap ψ.toRingHom
  let Λ := Localization.AtPrime q
  obtain ⟨l, hlloc, hl⟩ := exists_isLocalHom_localization ψ.toRingHom
  let _ : Algebra R Λ := ((algebraMap BR Λ).comp ((algebraMap P BR).comp MvPolynomial.C)).toAlgebra
  have hnoeth : IsNoetherianRing Λ := by
    have : IsNoetherianRing BR := Algebra.FiniteType.isNoetherianRing P BR
    exact IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  let h (k : κ) : Λ := algebraMap BR Λ (algebraMap P BR (MvPolynomial.X (Sum.inr k)))
  let g : B₀ →+* Λ :=
    (algebraMap BR Λ).comp (Algebra.TensorProduct.includeRight : B₀ →ₐ[P₀] BR).toRingHom
  let b (i : I) : Λ := g (modelCoord (κ := κ) R₀ B₀ i)
  have hbX (v : σ) : (1 : P) ⊗ₜ[P₀] algebraMap P₀ B₀ (MvPolynomial.X v) =
      algebraMap P BR (MvPolynomial.X v) := by
    have : algebraMap P₀ P (MvPolynomial.X v) = MvPolynomial.X v := MvPolynomial.map_X _ _
    change _ = (MvPolynomial.X v : P) ⊗ₜ[P₀] (1 : B₀)
    rw [← this, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hFE : (MvPolynomial.aeval (R := R) (Sum.elim b h)).toRingHom.FormallyEtale := by
    have h₁ : (MvPolynomial.aeval (R := R) (Sum.elim b h)).toRingHom =
        (algebraMap BR Λ).comp (algebraMap P BR) := by
      refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
      · exact (MvPolynomial.aeval (R := R) (Sum.elim b h)).commutes x
      · change MvPolynomial.aeval _ (MvPolynomial.X v) = _
        rw [MvPolynomial.aeval_X]
        rcases v with i | k
        · exact congrArg (algebraMap BR Λ) (hbX (Sum.inl i))
        · rfl
    rw [h₁]
    have h₂ : Algebra.FormallyEtale P BR := inferInstance
    have h₃ : Algebra.FormallyEtale BR Λ := .of_isLocalization q.primeCompl
    exact (RingHom.formallyEtale_algebraMap.mpr h₂).comp (RingHom.formallyEtale_algebraMap.mpr h₃)
  have hlg (x : B₀) : l (g x) = algebraMap A AC (β x) := by
    refine (hl _).trans ?_
    change ψ ((1 : P) ⊗ₜ[P₀] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hlR (x : R) : l (algebraMap R Λ x) = (1 : A) ⊗ₜ[O] r x := by
    refine (hl _).trans ?_
    change ψ ((MvPolynomial.C x : P) ⊗ₜ[P₀] (1 : B₀)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact MvPolynomial.eval₂_C _ _ _
  have hmem (i : I) : b i ∈ maximalIdeal Λ := by
    have h₁ : algebraMap A AC (a i) ∈ maximalIdeal AC := by
      have := (comap_maximal_tensorProduct (R := O) (D := A) (C := C) (maximalIdeal AC)).1
      have h₂ := ha i
      rw [← this] at h₂
      exact h₂
    rw [← hβ, ← hlg] at h₁
    exact (map_mem_nonunits_iff l _).mp h₁
  -- 5.5 over the normal base `R`
  let UΛ : (Spec (.of Λ)).Opens := Spec.map (CommRingCat.ofHom g) ⁻¹ᵁ U₀
  have hUΛ : UΛ = PrimeSpectrum.basicOpen (∏ i, b i) := by
    have : ∏ i, b i = g (∏ i : I, modelCoord (κ := κ) R₀ B₀ i) := (map_prod g _ _).symm
    rw [this]
    simp only [UΛ, hU₀]
    rfl
  let VΛ : FEt (UΛ : Scheme.{u}) := (FEt.pullback (Spec.map (CommRingCat.ofHom g) ∣_ U₀)).obj V₀
  obtain ⟨n, hn, E, ⟨eE⟩⟩ :=
    exists_fEt_kummerAlgebra_of_formallyEtale_aeval_of_isIntegrallyClosed (O := R) Λ b h hFE hmem UΛ
      hUΛ VΛ (ht Λ h g l hFE hmem hlg hlR)
  have hn0 (i : I) : 0 < n i := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hn i ?_
    rw [h0, Nat.cast_zero]
    exact zero_mem _
  have hnA (i : I) : IsUnit (n i : A) := by
    by_contra hni
    have h₁ : (n i : A) ∈ maximalIdeal A := hni
    rw [← (comap_maximal_tensorProduct (R := O) (D := A) (C := C) (maximalIdeal AC)).1,
      Ideal.mem_comap, map_natCast, ← map_natCast l] at h₁
    exact hn i ((map_mem_nonunits_iff l _).mp h₁)
  refine ⟨n, hn0, hnA, ?_⟩
  -- the strictly local ring `T = A' ⊗_O C`
  let A' := KummerAlgebra n a
  have : IsLocalRing A' := KummerAlgebra.isLocalRing hn0 ha
  have : Algebra.IsIntegral A A' := KummerAlgebra.isIntegral _ hn0
  have : Algebra.FiniteType A A' := inferInstance
  have : Module.Finite A A' := Algebra.IsIntegral.finite
  have : IsStrictlyHenselian A' := IsStrictlyHenselian.of_finite (A := A) A'
  have hAA' : IsLocalHom (algebraMap A A') := isLocalHom_of_finite (A := A) A'
  have : IsLocalHom (algebraMap O A') := by
    rw [IsScalarTower.algebraMap_eq O A A']
    infer_instance
  let T := A' ⊗[O] C
  let γ : AC →ₐ[O] T :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom O A A') (AlgHom.id O C)
  let _ : Algebra Λ T := (γ.toRingHom.comp l).toAlgebra
  have hγ (x : A) : γ (algebraMap A AC x) = algebraMap A A' x ⊗ₜ[O] (1 : C) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  let θ : KummerAlgebra n b →ₐ[Λ] T := KummerAlgebra.lift
    (fun i ↦ KummerAlgebra.T n a i ⊗ₜ[O] (1 : C)) fun i ↦ by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, KummerAlgebra.T_pow]
      change _ = γ (l (g _))
      rw [hlg, hβ, hγ]
  let W' := pullback (kummerSpecToBase a U₁ n) (finiteSpec (O := O) C)
  let res := kummerSpec a n ∣_ U₁
  let jT : W' ⟶ Spec (.of T) :=
    pullback.lift (pullback.fst _ _ ≫ (kummerSpec a n ⁻¹ᵁ U₁).ι) (pullback.snd _ _) (by
      have h₁ : Spec.map (CommRingCat.ofHom (algebraMap O A')) =
          kummerSpec a n ≫ Spec.map (CommRingCat.ofHom (algebraMap O A)) := by
        rw [IsScalarTower.algebraMap_eq O A A', CommRingCat.ofHom_comp, Spec.map_comp]
      rw [h₁, Category.assoc]
      exact pullback.condition) ≫ (pullbackSpecIso O A' C).hom
  have hjT : jT ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A' →+* T)) =
      pullback.fst _ _ ≫ (kummerSpec a n ⁻¹ᵁ U₁).ι := by
    rw [Category.assoc, pullbackSpecIso_hom_fst, pullback.lift_fst]
  let sθ : Spec (.of T) ⟶ Spec (.of (KummerAlgebra n b)) :=
    Spec.map (CommRingCat.ofHom θ.toRingHom)
  -- the two maps from `W'` to `Spec B₀` agree
  have key : (jT ≫ sθ) ≫ kummerSpec b n ≫ Spec.map (CommRingCat.ofHom g) =
      ((pullback.fst _ _ ≫ res) ≫ u) ≫ U₀.ι := by
    have h₁ : sθ ≫ kummerSpec b n ≫ Spec.map (CommRingCat.ofHom g) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A' →+* T)) ≫
          kummerSpec a n ≫ Spec.map (CommRingCat.ofHom β) := by
      simp only [sθ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      refine congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext fun x ↦ ?_))
      change θ (algebraMap Λ _ (g x)) = algebraMap A A' (β x) ⊗ₜ[O] (1 : C)
      rw [θ.commutes]
      change γ (l (g x)) = _
      rw [hlg, hγ]
    rw [Category.assoc, h₁, reassoc_of% hjT, Category.assoc, Category.assoc, hu,
      ← morphismRestrict_ι_assoc]
  let resΛ := kummerSpec b n ∣_ UΛ
  have sq := (isPullback_morphismRestrict (kummerSpec b n) UΛ).paste_horiz
    (isPullback_morphismRestrict (Spec.map (CommRingCat.ofHom g)) U₀)
  let gW : W' ⟶ ((kummerSpec b n ⁻¹ᵁ UΛ : Scheme.Opens _) : Scheme.{u}) :=
    sq.lift ((pullback.fst _ _ ≫ res) ≫ u) (jT ≫ sθ) key.symm
  have hgW₁ : gW ≫ resΛ ≫ (Spec.map (CommRingCat.ofHom g) ∣_ U₀) =
      (pullback.fst _ _ ≫ res) ≫ u := sq.lift_fst _ _ _
  have hgW₂ : gW ≫ (kummerSpec b n ⁻¹ᵁ UΛ).ι = jT ≫ sθ := sq.lift_snd _ _ _
  -- the chain of base changes
  have h₁ : HasSections (pullback.snd E.hom (jT ≫ sθ)) :=
    (hasSections_pullback_snd_iff E.hom sθ jT).mp
      (hasSections_of_fEt_tensorProduct C (A' := A') ((FEt.pullback sθ).obj E) jT)
  rw [← hgW₂, ← hasSections_pullback_snd_iff] at h₁
  have h₂ : HasSections (pullback.snd ((FEt.pullback resΛ).obj VΛ).hom gW) :=
    hasSections_pullback_snd_of_iso eE gW h₁
  have h₃ : HasSections (pullback.snd VΛ.hom (gW ≫ resΛ)) :=
    (hasSections_pullback_snd_iff VΛ.hom resΛ gW).mp h₂
  have h₄ : HasSections (pullback.snd V₀.hom
      ((gW ≫ resΛ) ≫ (Spec.map (CommRingCat.ofHom g) ∣_ U₀))) :=
    (hasSections_pullback_snd_iff V₀.hom _ _).mp h₃
  rw [Category.assoc, hgW₁] at h₄
  have h₅ : HasSections (pullback.snd ((FEt.pullback u).obj V₀).hom (pullback.fst _ _ ≫ res)) :=
    (hasSections_pullback_snd_iff V₀.hom u _).mpr h₄
  exact hasSections_pullback_snd_of_iso eV.symm _ h₅

end SGA.SGA1.ExposeXIII
