/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.IdempotentAway
import SGA.Foundations.Fields.GeometricallyReduced
import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus

/-!
# Boundary models over a nonempty open part of the base

Let `B` be a noetherian domain, `A` a ring of finite type over `B`, and `K` an algebraically closed field which contains `B`.

* `exists_lTensor_injective`: let `f` be a map between finite modules over `A`. If `f` is injective over `K`, there is `b ≠ 0` in `B` such that `f` is injective over
  every ring `D` over `B` in which `b` is invertible.
* `exists_isReduced_tensorProduct`: if `K ⊗ A` is reduced, there is `b ≠ 0` such that `D ⊗ A` is reduced for every reduced ring `D` in which `b` is invertible.
* `exists_isBoundaryModel`: so, if the conditions of `IsBoundaryModel` hold over `K`, they hold over the open set where some `b ≠ 0` is invertible.
-/

universe u

open TensorProduct

section Injective

variable {B : Type u} [CommRing B] [IsDomain B] (K : Type u) [Field K] [Algebra B K] [FaithfulSMul B K]

/-- If `1 ⊗ m = 0` over a field which contains the domain `B`, then `m` is a torsion element. -/
lemma exists_smul_eq_zero_of_tmul_eq_zero {M : Type*} [AddCommGroup M] [Module B M] (m : M) (hm : (1 : K) ⊗ₜ[B] m = 0) : ∃ b : B, b ≠ 0 ∧ b • m = 0 := by
  let F := FractionRing B
  let _ : Algebra F K := FractionRing.liftAlgebra B K
  have _ : IsScalarTower B F K := FractionRing.isScalarTower_liftAlgebra B K
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange B F F K M
  have h₁ : (1 : K) ⊗ₜ[F] ((1 : F) ⊗ₜ[B] m) = 0 := by
    apply e.injective
    rw [map_zero, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul, hm]
  have h₂ : (1 : F) ⊗ₜ[B] m = 0 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff F (F ⊗[B] M) (A := K) _).1 h₁
  have h₃ : IsLocalizedModule (nonZeroDivisors B) (TensorProduct.mk B F M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors B) F _).2 (TensorProduct.isBaseChange B M F)
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors B) (TensorProduct.mk B F M 1)).1 h₂
  exact ⟨c, nonZeroDivisors.ne_zero c.2, hc⟩

variable {A : Type u} [CommRing A] [Algebra B A]

/-- If a map of modules is injective over a field which contains `B`, its kernel is killed by a nonzero element of `B`. -/
lemma exists_smul_ker_eq_zero {M N : Type*} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower B A M] [AddCommGroup N] [Module B N] [Module A N]
    [IsScalarTower B A N] (f : M →ₗ[A] N) (hker : (LinearMap.ker f).FG) (hf : Function.Injective ((f.restrictScalars B).lTensor K)) :
    ∃ b : B, b ≠ 0 ∧ ∀ m, f m = 0 → b • m = 0 := by
  have htors (m : M) (hm : f m = 0) : ∃ b : B, b ≠ 0 ∧ b • m = 0 := by
    refine exists_smul_eq_zero_of_tmul_eq_zero K m (hf ?_)
    rw [map_zero, LinearMap.lTensor_tmul]
    change (1 : K) ⊗ₜ[B] f m = 0
    rw [hm, TensorProduct.tmul_zero]
  have h (P : Submodule A M) (hP : P.FG) : P ≤ LinearMap.ker f → ∃ b : B, b ≠ 0 ∧ ∀ m ∈ P, b • m = 0 := by
    induction P, hP using Submodule.fg_induction with
    | singleton x =>
      intro hx
      obtain ⟨b, hb, hbx⟩ := htors x (hx (Submodule.mem_span_singleton_self x))
      refine ⟨b, hb, fun m hm ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
      rw [smul_comm, hbx, smul_zero]
    | sup P Q hP hQ ihP ihQ =>
      intro h
      obtain ⟨b, hb, hbP⟩ := ihP (le_sup_left.trans h)
      obtain ⟨c, hc, hcQ⟩ := ihQ (le_sup_right.trans h)
      refine ⟨b * c, mul_ne_zero hb hc, fun m hm ↦ ?_⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hm
      rw [smul_add, mul_comm, mul_smul, hbP p hp, mul_comm, mul_smul, hcQ q hq, smul_zero, smul_zero, add_zero]
  obtain ⟨b, hb, hbm⟩ := h _ hker le_rfl
  exact ⟨b, hb, fun m hm ↦ hbm m hm⟩

omit [IsDomain B] in
/-- An injective map with a cokernel which is flat after inverting `b` stays injective over every ring in which `b` is invertible. -/
lemma lTensor_injective_of_flat_away {b : B} {M N Q : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] [AddCommGroup Q] [Module B Q]
    (i : M →ₗ[B] N) (hi : Function.Injective i) (q : N →ₗ[B] Q) (hq : Function.Surjective q) (hiq : Function.Exact i q)
    (hQ : Module.Flat (Localization.Away b) (Localization.Away b ⊗[B] Q)) (D : Type*) [CommRing D] [Algebra B D] (hb : IsUnit (algebraMap B D b)) :
    Function.Injective (i.lTensor D) := by
  let B' := Localization.Away b
  let _ : Algebra B' D := (IsLocalization.Away.lift b hb : B' →+* D).toAlgebra
  have _ : IsScalarTower B B' D := IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp b hb).symm
  have h₁ : Function.Injective (i.baseChange B') := Module.Flat.lTensor_preserves_injective_linearMap i hi
  have h₂ : Function.Surjective (q.baseChange B') := LinearMap.lTensor_surjective B' hq
  have h₃ : Function.Exact (i.baseChange B') (q.baseChange B') := lTensor_exact B' hiq hq
  have h₄ := LinearMap.lTensor_injective_of_exact_of_flat (q.baseChange B') h₂ (i.baseChange B') h₁ h₃ D
  let eM := TensorProduct.AlgebraTensorModule.cancelBaseChange B B' B' D M
  let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange B B' B' D N
  have h₅ (z : D ⊗[B'] (B' ⊗[B] M)) : i.lTensor D (eM z) = eN ((i.baseChange B').lTensor D z) := by
    induction z with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    | tmul d z =>
      induction z with
      | zero => simp
      | add y z hy hz => rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hy, hz]
      | tmul c m => rfl
  intro y z hyz
  obtain ⟨y, rfl⟩ := eM.surjective y
  obtain ⟨z, rfl⟩ := eM.surjective z
  rw [h₅, h₅] at hyz
  exact congrArg eM (h₄ (eN.injective hyz))

/-- Let `f` be a map between finite modules over a ring of finite type over the noetherian domain `B`. If `f` is injective over a field which contains `B`, then for
some `b ≠ 0` in `B` it is injective over every ring in which `b` is invertible. -/
theorem exists_lTensor_injective [IsNoetherianRing B] [Algebra.FiniteType B A] {M N : Type u} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower B A M]
    [Module.Finite A M] [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower B A N] [Module.Finite A N] (f : M →ₗ[A] N)
    (hf : Function.Injective ((f.restrictScalars B).lTensor K)) :
    ∃ b : B, b ≠ 0 ∧ ∀ (D : Type u) [CommRing D] [Algebra B D], IsUnit (algebraMap B D b) → Function.Injective ((f.restrictScalars B).lTensor D) := by
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  obtain ⟨b₁, hb₁, hbker⟩ := exists_smul_ker_eq_zero K f (IsNoetherian.noetherian _) hf
  let R := LinearMap.range f
  obtain ⟨b₂, hb₂, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away (R := B) (S := A) (M := N ⧸ R)
  have hflat : Module.Flat (Localization.Away b₂) (Localization.Away b₂ ⊗[B] (N ⧸ R)) := by
    have h₁ : IsLocalizedModule (Submonoid.powers b₂) (TensorProduct.mk B (Localization.Away b₂) (N ⧸ R) 1) :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers b₂) (Localization.Away b₂) _).2 (TensorProduct.isBaseChange B (N ⧸ R) (Localization.Away b₂))
    have h₂ : Module.Free (Localization.Away b₂) (Localization.Away b₂ ⊗[B] (N ⧸ R)) :=
      hfree (Localization.Away b₂) (Localization.Away b₂ ⊗[B] (N ⧸ R)) (TensorProduct.mk B (Localization.Away b₂) (N ⧸ R) 1)
    infer_instance
  refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, fun D _ _ hb ↦ ?_⟩
  rw [map_mul] at hb
  have hu₁ : IsUnit (algebraMap B D b₁) := isUnit_of_mul_isUnit_left hb
  have hu₂ : IsUnit (algebraMap B D b₂) := isUnit_of_mul_isUnit_right hb
  -- the inclusion of the image
  let i : R →ₗ[B] N := R.subtype.restrictScalars B
  let q : N →ₗ[B] N ⧸ R := R.mkQ.restrictScalars B
  have hiq : Function.Exact i q := by
    intro n
    have h₁ : R.mkQ n = 0 ↔ ∃ r : R, (r : N) = n := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨fun h ↦ ⟨⟨n, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
    exact h₁
  have hi := lTensor_injective_of_flat_away i Subtype.val_injective q R.mkQ_surjective hiq hflat D hu₂
  -- the map to the image
  let g : M →ₗ[B] R := f.rangeRestrict.restrictScalars B
  have hg : Function.Surjective g := f.surjective_rangeRestrict
  let k : LinearMap.ker f →ₗ[B] M := (LinearMap.ker f).subtype.restrictScalars B
  have hkg : Function.Exact k g := by
    intro m
    have h₁ : g m = 0 ↔ f m = 0 := by
      rw [← Subtype.val_inj]
      rfl
    rw [h₁]
    exact ⟨fun h ↦ ⟨⟨m, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩
  have hgD : Function.Injective (g.lTensor D) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := (lTensor_exact D hkg hg y).1 hy
    clear hy
    induction z with
    | zero => rw [map_zero]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
    | tmul d m =>
      obtain ⟨v, hv⟩ := hu₁
      rw [LinearMap.lTensor_tmul]
      have h₁ : d = b₁ • (↑v⁻¹ * d) := by rw [Algebra.smul_def, ← hv, Units.mul_inv_cancel_left]
      have h₂ : b₁ • k m = 0 := hbker _ m.2
      rw [h₁, TensorProduct.smul_tmul, h₂, TensorProduct.tmul_zero]
  have hfig : f.restrictScalars B = i ∘ₗ g := rfl
  rw [hfig, LinearMap.lTensor_comp]
  exact hi.comp hgD

end Injective

section Reduced

open CategoryTheory Limits AlgebraicGeometry

variable {B : Type u} [CommRing B] [IsDomain B] (K : Type u) [Field K] [IsAlgClosed K] [Algebra B K] [FaithfulSMul B K]
  {R : Type u} [CommRing R] [Algebra B R]

/-- The square of spectra given by a tensor product. -/
lemma isPullback_specMap_tensorProduct {B : Type u} [CommRing B] (D R : Type u) [CommRing D] [Algebra B D] [CommRing R] [Algebra B R] :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[B] D ⊗[B] R).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap D (D ⊗[B] R)))) (Spec.map (CommRingCat.ofHom (algebraMap B R)))
      (Spec.map (CommRingCat.ofHom (algebraMap B D))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B D R)).flip

include K in
/-- If `K ⊗ R` is reduced for an algebraically closed field `K` which contains the domain `B`, then `L ⊗ R` is reduced for every field `L` which contains `B`. -/
lemma isReduced_tensorProduct_of_isAlgClosed (hR : IsReduced (K ⊗[B] R)) (L : Type u) [Field L] [Algebra B L] [FaithfulSMul B L] : IsReduced (L ⊗[B] R) := by
  let F := FractionRing B
  let _ : Algebra F K := FractionRing.liftAlgebra B K
  have _ : IsScalarTower B F K := FractionRing.isScalarTower_liftAlgebra B K
  let _ : Algebra F L := FractionRing.liftAlgebra B L
  have _ : IsScalarTower B F L := FractionRing.isScalarTower_liftAlgebra B L
  let eK := Algebra.TensorProduct.cancelBaseChange B F F K R
  let eL := Algebra.TensorProduct.cancelBaseChange B F F L R
  have h₁ : IsReduced (K ⊗[F] (F ⊗[B] R)) := isReduced_of_injective eK eK.injective
  have h₂ : Algebra.IsGeometricallyReduced F (F ⊗[B] R) :=
    (Algebra.isGeometricallyReduced_iff_isReduced_tensorProduct_of_perfectField K).2 h₁
  have h₃ : IsReduced (L ⊗[F] (F ⊗[B] R)) := Algebra.IsGeometricallyReduced.isReduced_tensorProduct' L
  exact isReduced_of_injective eL.symm eL.symm.injective

include K in
/-- If `K ⊗ R` is reduced for an algebraically closed field `K` which contains the domain `B`, the generic fibre of `Spec R ⟶ Spec B` is geometrically reduced. -/
lemma geometricallyReduced_generic_fibre (hR : IsReduced (K ⊗[B] R)) :
    GeometricallyReduced ((Spec.map (CommRingCat.ofHom (algebraMap B R))).fiberToSpecResidueField (genericPoint (Spec (.of B)))) := by
  let S := Spec (.of B)
  let f : Spec (.of R) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap B R))
  let η : S := genericPoint S
  refine ⟨fun L _ y W p q h ↦ ?_⟩
  let z : Spec (.of L) ⟶ S := y ≫ S.fromSpecResidueField η
  have hz : IsPullback (p ≫ f.fiberι η) q f z := h.paste_horiz (IsPullback.of_hasPullback f (S.fromSpecResidueField η))
  obtain ⟨κ, hκ⟩ := Spec.map_surjective z
  let _ : Algebra B L := κ.hom.toAlgebra
  have hinj : Function.Injective (algebraMap B L) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hne
    have h₁ : z (IsLocalRing.closedPoint L) = η := by
      have h₂ : z (IsLocalRing.closedPoint L) ∈ Set.range (S.fromSpecResidueField η) :=
        ⟨y (IsLocalRing.closedPoint L), (Scheme.Hom.comp_apply y (S.fromSpecResidueField η) _).symm⟩
      rw [Scheme.range_fromSpecResidueField] at h₂
      exact h₂
    have h₂ : (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)).Nonempty := ⟨⟨⊥, Ideal.isPrime_bot⟩, fun hb' ↦ hne hb'⟩
    have h₃ : genericPoint (Spec (.of B)) ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) :=
      ((genericPoint_spec (Spec (.of B))).mem_open_set_iff (PrimeSpectrum.basicOpen b).isOpen).2 ⟨_, trivial, h₂.some_mem⟩
    have h₄ : genericPoint (Spec (.of B)) = Spec.map κ (IsLocalRing.closedPoint L) := by rw [hκ]; exact h₁.symm
    rw [h₄] at h₃
    refine h₃ ?_
    change κ.hom b ∈ IsLocalRing.maximalIdeal L
    rw [show κ.hom b = 0 from hb]
    exact zero_mem _
  have _ : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).2 hinj
  have h₁ : IsReduced (L ⊗[B] R) := isReduced_tensorProduct_of_isAlgClosed K hR L
  have h₂ : IsPullback _ _ f z := hκ ▸ isPullback_specMap_tensorProduct (B := B) L R
  have h₃ : AlgebraicGeometry.IsReduced (Spec (.of (L ⊗[B] R))) := inferInstance
  let e := hz.isoIsPullback _ _ h₂
  exact isReduced_of_isOpenImmersion e.hom

include K in
/-- Let `R` be of finite type over a noetherian domain `B`. If `K ⊗ R` is reduced for an algebraically closed field `K` which contains `B`, then for some `b ≠ 0` the
ring `D ⊗ R` is reduced, for every reduced ring `D` over `B` in which `b` is invertible. -/
theorem exists_isReduced_tensorProduct [IsNoetherianRing B] [Algebra.FiniteType B R] (hR : IsReduced (K ⊗[B] R)) :
    ∃ b : B, b ≠ 0 ∧ ∀ (D : Type u) [CommRing D] [Algebra B D], IsUnit (algebraMap B D b) → IsReduced D → IsReduced (D ⊗[B] R) := by
  let S := Spec (.of B)
  let f : Spec (.of R) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap B R))
  let η : S := genericPoint S
  have hf₁ : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hη : GeometricallyReduced (f.fiberToSpecResidueField η) := geometricallyReduced_generic_fibre K hR
  obtain ⟨V, hV, hVr⟩ := exists_opens_nonempty_geometricallyReduced_morphismRestrict_of_finiteType f η (genericPoint_spec S)
  obtain ⟨⟨v, hv⟩⟩ := hV
  obtain ⟨_, ⟨b₁, rfl⟩, hvb, hbV⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hv V.isOpen
  have hb₁ : b₁ ≠ 0 := by
    rintro rfl
    exact hvb (zero_mem _)
  obtain ⟨b₂, hb₂, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away (R := B) (S := R) (M := R)
  refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, fun D _ _ hb hD ↦ ?_⟩
  rw [map_mul] at hb
  have hu₁ : IsUnit (algebraMap B D b₁) := isUnit_of_mul_isUnit_left hb
  have hu₂ : IsUnit (algebraMap B D b₂) := isUnit_of_mul_isUnit_right hb
  -- work over `B' = B[1/b]`
  let b := b₁ * b₂
  let B' := Localization.Away b
  let R' := B' ⊗[B] R
  let B₂ := Localization.Away b₂
  have hflat₂ : Module.Flat B₂ (B₂ ⊗[B] R) := by
    have h₁ : IsLocalizedModule (Submonoid.powers b₂) (TensorProduct.mk B B₂ R 1) :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers b₂) B₂ _).2 (TensorProduct.isBaseChange B R B₂)
    have h₂ : Module.Free B₂ (B₂ ⊗[B] R) := hfree B₂ (B₂ ⊗[B] R) (TensorProduct.mk B B₂ R 1)
    infer_instance
  have hb₂' : IsUnit (algebraMap B B' b₂) :=
    isUnit_of_mul_isUnit_right (x := algebraMap B B' b₁) (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit b)
  let _ : Algebra B₂ B' := (IsLocalization.Away.lift b₂ hb₂' : B₂ →+* B').toAlgebra
  have _ : IsScalarTower B B₂ B' := IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp b₂ hb₂').symm
  have hflat : Module.Flat B' R' := Module.Flat.of_linearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange B B₂ B' B' R).symm
  have hbD : IsUnit (algebraMap B D b) := by rw [map_mul]; exact hb
  let _ : Algebra B' D := (IsLocalization.Away.lift b hbD : B' →+* D).toAlgebra
  have _ : IsScalarTower B B' D := IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp b hbD).symm
  have hB' : IsNoetherianRing B' := IsLocalization.isNoetherianRing (Submonoid.powers b) B' inferInstance
  -- the case of a ring of finite type
  have hfg (D₀ : Subalgebra B' D) (hD₀ : D₀.FG) : IsReduced (R' ⊗[B'] D₀) := by
    have hft : Algebra.FiniteType B' D₀ := (Subalgebra.fg_iff_finiteType _).1 hD₀
    have hn : IsNoetherianRing D₀ := Algebra.FiniteType.isNoetherianRing B' D₀
    have hr : IsReduced D₀ := isReduced_of_injective D₀.val Subtype.val_injective
    let g : Spec (.of D₀) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap B D₀))
    have hgV : Set.range g ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]
      refine Set.Subset.trans ?_ hbV
      rintro _ ⟨t, rfl⟩
      have hu : IsUnit (algebraMap B D₀ b₁) := by
        have h₁ : IsUnit (algebraMap B B' b₁) :=
          isUnit_of_mul_isUnit_left (y := algebraMap B B' b₂) (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit b)
        rw [IsScalarTower.algebraMap_apply B B' D₀]
        exact h₁.map _
      have h₂ : algebraMap B D₀ b₁ ∉ t.asIdeal := fun h ↦ t.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
      exact h₂
    let g' : Spec (.of D₀) ⟶ V := IsOpenImmersion.lift V.ι g hgV
    have hg' : g' ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
    have hsq : IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[B] D₀ ⊗[B] R).toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap D₀ (D₀ ⊗[B] R)))) f (g' ≫ V.ι) := hg'.symm ▸ isPullback_specMap_tensorProduct (B := B) D₀ R
    have hgr : GeometricallyReduced (pullback.snd (f ∣_ V) g') := inferInstance
    have hsq' : IsPullback (pullback.fst (f ∣_ V) g' ≫ (f ⁻¹ᵁ V).ι) (pullback.snd (f ∣_ V) g') f (g' ≫ V.ι) :=
      (IsPullback.of_hasPullback (f ∣_ V) g').paste_horiz (isPullback_morphismRestrict f V).flip
    let e := hsq.isoIsPullback _ _ hsq'
    have he : e.hom ≫ pullback.snd (f ∣_ V) g' = Spec.map (CommRingCat.ofHom (algebraMap D₀ (D₀ ⊗[B] R))) := hsq.isoIsPullback_hom_snd _ _ hsq'
    have hriso : MorphismProperty.RespectsIso (@GeometricallyReduced : MorphismProperty Scheme.{u}) := by
      rw [GeometricallyReduced.eq_geometrically]
      infer_instance
    have hgr' : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap D₀ (D₀ ⊗[B] R)))) := by
      rw [← he]
      exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyReduced _ _).2 hgr
    have hfl : Module.Flat D₀ (D₀ ⊗[B] R) :=
      Module.Flat.of_linearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' D₀ D₀ R).symm
    have hfl' : Flat (Spec.map (CommRingCat.ofHom (algebraMap D₀ (D₀ ⊗[B] R)))) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 hfl)
    have hn' : IsLocallyNoetherian (Spec (.of D₀)) := inferInstance
    have hr' : AlgebraicGeometry.IsReduced (Spec (.of D₀)) := inferInstance
    have h₁ := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (Spec.map (CommRingCat.ofHom (algebraMap D₀ (D₀ ⊗[B] R))))
    have h₂ : IsReduced (D₀ ⊗[B] R) := (affine_isReduced_iff (.of (D₀ ⊗[B] R))).1 h₁
    let E := (Algebra.TensorProduct.comm B' R' D₀).toRingEquiv.trans (Algebra.TensorProduct.cancelBaseChange B B' B' D₀ R).toRingEquiv
    exact isReduced_of_injective E E.injective
  have h₁ : IsReduced (R' ⊗[B'] D) := IsReduced.tensorProduct_of_flat_of_forall_fg hfg
  let E := (Algebra.TensorProduct.comm B' R' D).toRingEquiv.trans (Algebra.TensorProduct.cancelBaseChange B B' B' D R).toRingEquiv
  exact isReduced_of_injective E.symm E.symm.injective

end Reduced

section Main

variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] (K : Type u) [Field K] [IsAlgClosed K] [Algebra B K] [FaithfulSMul B K]
  {A : Type u} [CommRing A] [Algebra B A] [Algebra.FiniteType B A] {ι : Type} [Finite ι]

omit [IsNoetherianRing B] [IsAlgClosed K] [Algebra.FiniteType B A] in
include K in
/-- If an element lies in an ideal over a field which contains `B`, a multiple of it by a nonzero element of `B` lies in the ideal. -/
lemma exists_mul_mem_of_tmul_mem {a : A} {I : Ideal A} (ha : (1 : K) ⊗ₜ[B] a ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[B] K ⊗[B] A)) :
    ∃ b : B, b ≠ 0 ∧ algebraMap B A b * a ∈ I := by
  let q : K ⊗[B] A →ₐ[B] K ⊗[B] (A ⧸ I) := Algebra.TensorProduct.map (AlgHom.id B K) (Ideal.Quotient.mkₐ B I)
  have hq : RingHom.ker q = I.map (Algebra.TensorProduct.includeRight : A →ₐ[B] K ⊗[B] A) := by
    refine (Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective B I)).trans ?_
    refine congrArg _ (Ideal.Quotient.mkₐ_ker B I)
  have h₁ : (1 : K) ⊗ₜ[B] (Ideal.Quotient.mk I a) = 0 := by
    rw [← hq] at ha
    exact ha
  obtain ⟨b, hb, hba⟩ := exists_smul_eq_zero_of_tmul_eq_zero K _ h₁
  refine ⟨b, hb, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_mul, ← hba, Algebra.smul_def]
  rfl

omit [IsDomain B] [IsNoetherianRing B] [Algebra.FiniteType B A] in
/-- The other direction, over a ring in which `b` is invertible. -/
lemma tmul_mem_of_mul_mem {a : A} {I : Ideal A} {b : B} (h : algebraMap B A b * a ∈ I) (D : Type u) [CommRing D] [Algebra B D] (hb : IsUnit (algebraMap B D b)) :
    (1 : D) ⊗ₜ[B] a ∈ I.map (Algebra.TensorProduct.includeRight : A →ₐ[B] D ⊗[B] A) := by
  have h₁ := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : A →ₐ[B] D ⊗[B] A) h
  have h₂ : (Algebra.TensorProduct.includeRight : A →ₐ[B] D ⊗[B] A) (algebraMap B A b * a) = algebraMap D (D ⊗[B] A) (algebraMap B D b) * (1 : D) ⊗ₜ[B] a := by
    rw [map_mul, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [h₂] at h₁
  exact (Ideal.unit_mul_mem_iff_mem _ (hb.map (algebraMap D (D ⊗[B] A)))).1 h₁

include K in
/-- Let `A` be of finite type over a noetherian domain `B`, let `h ∈ A`, and let `J` be the ideal generated by the `x i`. Suppose that, over an algebraically closed field
`K` which contains `B`: the element `h` lies in `J` and is not a zero divisor, `J` is contained in the radical of `(h)`, the ring `(K ⊗ A)/J` is reduced, and `c J ⊆ h J`
implies `c ∈ (h)`. Then the same is true over every (reduced) ring in which a certain element `b ≠ 0` of `B` is invertible. -/
theorem exists_isBoundaryModel {h : A} {x : ι → A} (hh : (1 : K) ⊗ₜ[B] h ∈ Ideal.span (Set.range fun i ↦ (1 : K) ⊗ₜ[B] x i))
    (hx : ∀ i, (1 : K) ⊗ₜ[B] x i ∈ (Ideal.span {(1 : K) ⊗ₜ[B] h}).radical) (h₁ : (1 : K) ⊗ₜ[B] h ∈ nonZeroDivisors (K ⊗[B] A))
    (h₂ : IsColonAlong ((1 : K) ⊗ₜ[B] h) (fun i ↦ (1 : K) ⊗ₜ[B] x i)) (h₃ : IsReduced (K ⊗[B] (A ⧸ Ideal.span (Set.range x)))) :
    ∃ b : B, b ≠ 0 ∧ IsBoundaryModel B b h x := by
  classical
  have := Fintype.ofFinite ι
  have hJ (D : Type u) [CommRing D] [Algebra B D] : (Ideal.span (Set.range x)).map (Algebra.TensorProduct.includeRight : A →ₐ[B] D ⊗[B] A) =
      Ideal.span (Set.range fun i ↦ (1 : D) ⊗ₜ[B] x i) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hI (D : Type u) [CommRing D] [Algebra B D] : (Ideal.span {h}).map (Algebra.TensorProduct.includeRight : A →ₐ[B] D ⊗[B] A) =
      Ideal.span {(1 : D) ⊗ₜ[B] h} := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hpow (D : Type u) [CommRing D] [Algebra B D] (a : A) (n : ℕ) : ((1 : D) ⊗ₜ[B] a) ^ n = (1 : D) ⊗ₜ[B] (a ^ n) := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
  obtain ⟨b₁, hb₁, H₁⟩ := exists_lTensor_injective K (LinearMap.mulLeft A h) ((mem_nonZeroDivisors_tensorProduct_iff h K).1 h₁)
  obtain ⟨b₂, hb₂, H₂⟩ := exists_lTensor_injective K (boundaryMap h x) ((isColonAlong_tensorProduct_iff K).1 h₂)
  obtain ⟨b₃, hb₃, H₃⟩ := exists_isReduced_tensorProduct K h₃
  obtain ⟨b₄, hb₄, H₄⟩ := exists_mul_mem_of_tmul_mem K (a := h) (I := Ideal.span (Set.range x)) (by rw [hJ]; exact hh)
  choose n hn using hx
  have H₅ (i : ι) : ∃ b : B, b ≠ 0 ∧ algebraMap B A b * x i ^ n i ∈ Ideal.span {h} :=
    exists_mul_mem_of_tmul_mem K (by rw [hI, ← hpow]; exact hn i)
  choose c hc H₅ using H₅
  let b := b₁ * (b₂ * (b₃ * (b₄ * ∏ i, c i)))
  have hd₁ : b₁ ∣ b := Dvd.intro _ rfl
  have hd₂ : b₂ ∣ b := (Dvd.intro _ rfl : b₂ ∣ b₂ * _).mul_left _
  have hd₃ : b₃ ∣ b := ((Dvd.intro _ rfl : b₃ ∣ b₃ * _).mul_left _).mul_left _
  have hd₄ : b₄ ∣ b := (((Dvd.intro _ rfl : b₄ ∣ b₄ * _).mul_left _).mul_left _).mul_left _
  have hd₅ (i : ι) : c i ∣ b := (((((Finset.dvd_prod_of_mem c (Finset.mem_univ i)).mul_left _).mul_left _).mul_left _).mul_left _)
  have hu (D : Type u) [CommRing D] [Algebra B D] (hD : IsUnit (algebraMap B D b)) {a : B} (ha : a ∣ b) : IsUnit (algebraMap B D a) :=
    isUnit_of_dvd_unit (map_dvd _ ha) hD
  refine ⟨b, mul_ne_zero hb₁ (mul_ne_zero hb₂ (mul_ne_zero hb₃ (mul_ne_zero hb₄ (Finset.prod_ne_zero_iff.2 fun i _ ↦ hc i)))),
    fun D _ _ hb ↦ ?_, fun D _ _ hb i ↦ ?_, fun D _ _ hb ↦ ?_, fun D _ _ hb ↦ ?_, fun D _ _ hb hD ↦ ?_⟩
  · rw [← hJ]
    exact tmul_mem_of_mul_mem H₄ D (hu D hb hd₄)
  · refine ⟨n i, ?_⟩
    rw [hpow, ← hI]
    exact tmul_mem_of_mul_mem (H₅ i) D (hu D hb (hd₅ i))
  · exact (mem_nonZeroDivisors_tensorProduct_iff h D).2 (H₁ D (hu D hb hd₁))
  · exact (isColonAlong_tensorProduct_iff D).2 (H₂ D (hu D hb hd₂))
  · exact H₃ D (hu D hb hd₃) hD

end Main
