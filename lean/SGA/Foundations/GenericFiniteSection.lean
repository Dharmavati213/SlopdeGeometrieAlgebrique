/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.Rank
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus

/-!
# Sections over a finite flat covering of an open subset

Let `f : X ⟶ S` be locally of finite type, where `S` is integral and locally noetherian, and suppose that the generic point
of `S` is in the image of `f`. Then `f` has a section over a finite flat covering `T ⟶ V` of some nonempty affine open subset
`V` of `S` (`AlgebraicGeometry.exists_finite_flat_section`).

The proof: take a maximal ideal of the ring of the generic fibre. Its residue field is finite over the function field of `S`
(Hilbert's Nullstellensatz). Finitely many denominators suffice to make things finite over an open subset. By generic
flatness the result is flat over a smaller open subset.
-/

universe u

open CategoryTheory Limits TopologicalSpace

/-- Let `R` be a domain and `B` an `R`-algebra of finite type, not killed by any nonzero element of `R`. After inverting some
nonzero element `r` of `R`, there is a map from `B` to a nonzero algebra which is finite over `R[1/r]` and torsion-free. -/
lemma Algebra.FiniteType.exists_finite_torsionFree {R B : Type u} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] (P : Ideal B) [P.IsPrime] (hP : P.comap (algebraMap R B) = ⊥) :
    ∃ (r : R) (C : Type u) (_ : CommRing C) (_ : Algebra (Localization.Away r) C) (φ : B →+* C), r ≠ 0 ∧
      Module.Finite (Localization.Away r) C ∧ Function.Injective (algebraMap (Localization.Away r) C) ∧
      φ.comp (algebraMap R B) = (algebraMap (Localization.Away r) C).comp (algebraMap R (Localization.Away r)) := by
  classical
  let K := FractionRing R
  let D := TensorProduct R K B
  have hD : Nontrivial D := by
    let κ := P.ResidueField
    let b : B →ₐ[R] κ := IsScalarTower.toAlgHom R B κ
    have hinj : Function.Injective (Algebra.ofId R κ) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
      have h1 : algebraMap B κ (algebraMap R B a) = 0 := by
        rw [← IsScalarTower.algebraMap_apply]
        exact ha
      have h2 : a ∈ P.comap (algebraMap R B) := (Ideal.algebraMap_residueField_eq_zero (I := P)).1 h1
      rwa [hP] at h2
    let a : K →ₐ[R] κ := IsFractionRing.liftAlgHom (g := Algebra.ofId R κ) hinj
    exact (Algebra.TensorProduct.lift a b fun _ _ ↦ Commute.all _ _).toRingHom.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  let L := D ⧸ m
  let _ : Field L :=Ideal.Quotient.field m
  have hft : Algebra.FiniteType K D := inferInstance
  have hftL : Algebra.FiniteType K L := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have hfin : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  let ψ : B →ₐ[R] L :=
    ((Ideal.Quotient.mkₐ K m).restrictScalars R).comp (Algebra.TensorProduct.includeRight : B →ₐ[R] D)
  have halg : Algebra.IsAlgebraic R L := by
    have : IsScalarTower R K L := inferInstance
    have h1 : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    exact (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := L)).2 h1
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  obtain ⟨r, hr, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R (A := L) (s.image ψ)
  have hinjL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L, RingHom.coe_comp]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hunit : IsUnit (algebraMap R L r) := by
    rw [isUnit_iff_ne_zero, Ne, ← map_zero (algebraMap R L)]
    exact fun h ↦ hr (hinjL h)
  let Rr := Localization.Away r
  let ℓ : Rr →+* L := IsLocalization.Away.lift r hunit
  have hℓ : ℓ.comp (algebraMap R Rr) = algebraMap R L := IsLocalization.Away.lift_comp r hunit
  let _ : Algebra Rr L := ℓ.toAlgebra
  have : IsScalarTower R Rr L := IsScalarTower.of_algebraMap_eq fun a ↦ (DFunLike.congr_fun hℓ a).symm
  let C : Subalgebra Rr L := Algebra.adjoin Rr (ψ '' s)
  have hCfin : Module.Finite Rr C := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image ψ) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : IsIntegral Rr (r • ψ x) := (hint (ψ x) (Finset.mem_image_of_mem ψ hx)).tower_top
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Rr) r
    have h2 : ψ x = algebraMap Rr L (↑u⁻¹ : Rr) * (r • ψ x) := by
      rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply R Rr L, ← hu, ← map_mul, Units.inv_mul, map_one,
        one_mul]
    rw [h2]
    exact isIntegral_algebraMap.mul h1
  have hψ (b : B) : ψ b ∈ C := by
    have hb : b ∈ Algebra.adjoin R (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R Rr L]
      exact C.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact C.mul_mem hx hy
  refine ⟨r, C, inferInstance, inferInstance, ψ.toRingHom.codRestrict C hψ, hr, hCfin, ?_, ?_⟩
  · have hinj : Function.Injective ℓ := by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      obtain ⟨⟨a, y⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers r) x
      have h1 : algebraMap R L a = 0 := by
        have := congrArg ℓ hxy
        rw [map_mul, hx, zero_mul] at this
        rw [← hℓ]
        exact this.symm
      have h2 : a = 0 := hinjL (by rw [h1, map_zero])
      have h3 : x * algebraMap R Rr y = 0 := by rw [hxy, h2, map_zero]
      exact ((IsLocalization.map_units Rr y).mul_left_eq_zero).1 h3
    intro x y hxy
    exact hinj (congrArg Subtype.val hxy)
  · refine RingHom.ext fun a ↦ Subtype.ext ?_
    change ψ (algebraMap R B a) = ℓ (algebraMap R Rr a)
    rw [AlgHom.commutes]
    exact (DFunLike.congr_fun hℓ a).symm

namespace AlgebraicGeometry

/-- A finite morphism to an integral scheme whose image contains the generic point is surjective. -/
lemma surjective_of_isFinite_of_mem_range {T S : Scheme.{u}} (π : T ⟶ S) [IsFinite π] [IsIntegral S]
    (h : genericPoint S ∈ Set.range π) : Surjective π := by
  refine ⟨Set.range_eq_univ.1 (top_le_iff.1 ?_)⟩
  have hcl : IsClosed (Set.range π) := π.isClosedMap.isClosed_range
  intro x _
  exact hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 h) ((genericPoint_spec S).symm ▸ trivial : x ∈ _)

/-- Let `S` be an integral locally noetherian scheme, and let `f : X ⟶ S` be locally of finite type. If the generic point of
`S` is in the image of `f`, then `f` has a section over a finite flat covering of a nonempty affine open subset of `S`. -/
theorem exists_finite_flat_section {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsIntegral S]
    [IsLocallyNoetherian S] (x : X) (hx : f x = genericPoint S) :
    ∃ (V : S.Opens) (T : Scheme.{u}) (π : T ⟶ V) (σ : T ⟶ X), IsAffineOpen V ∧ (V : Set S).Nonempty ∧ IsFinite π ∧ Flat π ∧
      LocallyOfFinitePresentation π ∧ Surjective π ∧ σ ≫ f = π ≫ V.ι := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (f ⁻¹ᵁ V : Set X) from hxV) (f ⁻¹ᵁ V).2
  have hWV' : W ≤ f ⁻¹ᵁ V := hWV
  replace hV : IsAffineOpen V := hV
  replace hW : IsAffineOpen W := hW
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  let R : CommRingCat.{u} := Γ(S, V)
  let B : CommRingCat.{u} := Γ(X, W)
  have : IsDomain R := IsIntegral.component_integral V
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let φ : R ⟶ B := f.appLE V W hWV'
  have hφ : φ.hom.FiniteType := f.finiteType_appLE hV hW hWV'
  let _ : Algebra R B :=φ.hom.toAlgebra
  have : Algebra.FiniteType R B := hφ
  -- the prime ideal of `x`
  let P : Ideal B := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have hP : P.IsPrime := (hW.primeIdealOf ⟨x, hxW⟩).2
  have hcomap : P.comap (algebraMap R B) = ⊥ := by
    have h1 : Spec.map φ (hW.primeIdealOf ⟨x, hxW⟩) = hV.primeIdealOf ⟨f x, hxV⟩ := by
      apply (hV.isOpenImmersion_fromSpec).base_open.injective
      have e := hV.SpecMap_appLE_fromSpec f hW hWV'
      have e₁ := congr($e (hW.primeIdealOf ⟨x, hxW⟩ : Spec Γ(X, W)))
      refine e₁.trans ((congrArg f (hW.fromSpec_primeIdealOf ⟨x, hxW⟩)).trans ?_)
      exact (hV.fromSpec_primeIdealOf ⟨f x, hxV⟩).symm
    have h2 : hV.primeIdealOf ⟨f x, hxV⟩ = genericPoint (Spec R) := by
      rw [← hV.primeIdealOf_genericPoint]
      exact congrArg hV.primeIdealOf (Subtype.ext hx)
    have h3 := congrArg PrimeSpectrum.asIdeal (h1.trans h2)
    rw [genericPoint_eq_bot_of_affine] at h3
    exact h3
  obtain ⟨r, C, _, _, ψ, hr, hfin, hinj, hcomp⟩ := Algebra.FiniteType.exists_finite_torsionFree (R := R) (B := B) P hcomap
  let Rr := Localization.Away r
  have : IsDomain Rr := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  let j : Spec (.of Rr) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R Rr)) ≫ hV.fromSpec
  have hj : IsOpenImmersion j := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R Rr))) :=
      IsOpenImmersion.of_isLocalization (R := R) r
    have := hV.isOpenImmersion_fromSpec
    exact IsOpenImmersion.comp _ _
  let π₀ : Spec (.of C) ⟶ Spec (.of Rr) := Spec.map (CommRingCat.ofHom (algebraMap Rr C))
  let σ₀ : Spec (.of C) ⟶ X := Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec
  have hπ₀ : IsFinite π₀ := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfin)
  have hσ₀ : σ₀ ≫ f = π₀ ≫ j := by
    have e : φ ≫ CommRingCat.ofHom ψ = CommRingCat.ofHom (algebraMap R Rr) ≫ CommRingCat.ofHom (algebraMap Rr C) :=
      CommRingCat.hom_ext hcomp
    change (Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec) ≫ f = _
    rw [Category.assoc, ← hV.SpecMap_appLE_fromSpec f hW hWV', ← Category.assoc, ← Spec.map_comp]
    change Spec.map (φ ≫ _) ≫ _ = _
    rw [e, Spec.map_comp, Category.assoc]
  have hgen : genericPoint (Spec (.of Rr)) ∈ Set.range π₀ := by
    have : Algebra.IsIntegral Rr C := Algebra.IsIntegral.of_finite Rr C
    have : FaithfulSMul Rr C := (faithfulSMul_iff_algebraMap_injective Rr C).mpr hinj
    obtain ⟨Q, hQ⟩ := Algebra.IsIntegral.comap_surjective Rr C ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨Q, ?_⟩
    rw [genericPoint_eq_bot_of_affine]
    exact hQ
  -- generic flatness
  obtain ⟨U, hU, hflat, -⟩ := exists_dense_open_flat_finitePresentation_structureSheaf π₀
  obtain ⟨y, hy⟩ := hU.nonempty
  obtain ⟨_, ⟨(U' : (Spec (.of Rr)).Opens), hU', rfl⟩, hyU', hle⟩ :=
    (Spec (.of Rr)).isBasis_affineOpens.exists_subset_of_mem_open hy U.2
  replace hU' : IsAffineOpen U' := hU'
  have hgenU : genericPoint (Spec (.of Rr)) ∈ U' :=
    ((genericPoint_spec (Spec (.of Rr))).mem_open_set_iff U'.2).2 ⟨y, trivial, hyU'⟩
  have : Nonempty U' := ⟨⟨_, hgenU⟩⟩
  have hflat' : Flat (π₀ ∣_ U') := by
    have hle' : U' ≤ U := hle
    rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
    let a : (π₀ ⁻¹ᵁ U').toScheme ⟶ (π₀ ⁻¹ᵁ U).toScheme :=
      (Spec (.of C)).homOfLE ((Opens.map π₀.base).monotone hle')
    let b : U'.toScheme ⟶ U.toScheme := (Spec (.of Rr)).homOfLE hle'
    have hab : a ≫ (π₀ ∣_ U) = (π₀ ∣_ U') ≫ b := by
      rw [← cancel_mono U.ι]
      simp [a, b]
    have h1 : IsPullback (a ≫ (π₀ ⁻¹ᵁ U).ι) (π₀ ∣_ U') π₀ (b ≫ U.ι) := by
      have := (isPullback_morphismRestrict π₀ U').flip
      simpa [a, b] using this
    have h2 : IsPullback a (π₀ ∣_ U') (π₀ ∣_ U) b := IsPullback.of_right h1 hab (isPullback_morphismRestrict π₀ U).flip
    exact MorphismProperty.of_isPullback (P := @Flat) h2 hflat
  have hfin' : IsFinite (π₀ ∣_ U') :=
    MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_morphismRestrict π₀ U').flip hπ₀
  let V' : S.Opens := j ''ᵁ U'
  let e : U'.toScheme ≅ V'.toScheme := j.isoImage U'
  have he : e.hom ≫ V'.ι = U'.ι ≫ j := j.isoImage_hom_ι U'
  have hV' : IsAffineOpen V' := hU'.image_of_isOpenImmersion j
  have hsurj : Surjective (π₀ ∣_ U') := by
    have : IsIntegral U'.toScheme := inferInstance
    refine surjective_of_isFinite_of_mem_range _ ?_
    obtain ⟨z, hz⟩ := hgen
    refine ⟨⟨z, by change π₀ z ∈ U'; rw [hz]; exact hgenU⟩, ?_⟩
    apply U'.ι.isOpenEmbedding.injective
    have e₁ := congr($(morphismRestrict_ι π₀ U') (⟨z, by change π₀ z ∈ U'; rw [hz]; exact hgenU⟩ : ↥(π₀ ⁻¹ᵁ U')))
    exact e₁.trans (hz.trans (genericPoint_eq_of_isOpenImmersion U'.ι).symm)
  have hlfp : LocallyOfFinitePresentation (π₀ ∣_ U') := by
    have : IsLocallyNoetherian (Spec (.of Rr)) := inferInstance
    infer_instance
  refine ⟨V', _, (π₀ ∣_ U') ≫ e.hom, (π₀ ⁻¹ᵁ U').ι ≫ σ₀, hV', ?_, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · exact ⟨j y, y, hyU', rfl⟩
  · have h1 : ((π₀ ∣_ U') ≫ e.hom) ≫ V'.ι = (π₀ ⁻¹ᵁ U').ι ≫ π₀ ≫ j := by
      rw [Category.assoc, he, ← Category.assoc, morphismRestrict_ι, Category.assoc]
    rw [h1, ← hσ₀, Category.assoc]

end AlgebraicGeometry
