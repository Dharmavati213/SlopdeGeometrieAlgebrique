/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAcyclicityField
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothTensor

/-!
# Strictly henselian rings which are unions of smooth algebras: the fibres are connected

Let `O₀ → C₀` be a flat local map of strictly henselian local rings, such that every finite subset of `C₀` lies in the image of a smooth `O₀`-algebra over which `C₀` is flat.
Let `K` be a separably closed field, algebraic over a residue field of `O₀`. Then `Spec (C₀ ⊗ K)` is connected (`connectedSpace_spec_tensorProduct`). It is even the
spectrum of a normal domain. So it is `1`-aspherical for the primes which are invertible in `O₀` (`isOneAspherical_spec_tensorProduct_of_smooth`).

Together with the theorem of `LocalAsphericitySmoothTensor`, this is SGA 4 XV 2.1 for rings, in degrees zero and one. It is used for maps which are limits of smooth maps.
-/

universe u

open scoped TensorProduct
open IsLocalRing CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.CohomologyAux
open SGA.SGA1.ExposeXIII

namespace SGA.SGA4.ExposeXVI

/-- Let `κ₀` be the residue field of `O₀`, separably closed. The tensor product over `O₀` of two fields over `κ₀` has a connected spectrum. -/
theorem connectedSpace_tensorProduct_residueField {O₀ : Type u} [CommRing O₀] [IsLocalRing O₀] [IsSepClosed (ResidueField O₀)] (κ₁ κ₂ : Type u) [Field κ₁]
    [Field κ₂] [Algebra O₀ κ₁] [Algebra O₀ κ₂] [Algebra (ResidueField O₀) κ₁] [Algebra (ResidueField O₀) κ₂] [IsScalarTower O₀ (ResidueField O₀) κ₁]
    [IsScalarTower O₀ (ResidueField O₀) κ₂] : ConnectedSpace (PrimeSpectrum (κ₁ ⊗[O₀] κ₂)) := by
  let κ₀ := ResidueField O₀
  let i : Spec (.of κ₀) ⟶ Spec (.of O₀) := Spec.map (CommRingCat.ofHom (algebraMap O₀ κ₀))
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  let a₁ : Spec (.of κ₁) ⟶ Spec (.of κ₀) := Spec.map (CommRingCat.ofHom (algebraMap κ₀ κ₁))
  let a₂ : Spec (.of κ₂) ⟶ Spec (.of κ₀) := Spec.map (CommRingCat.ofHom (algebraMap κ₀ κ₂))
  have h₁ : a₁ ≫ i = Spec.map (CommRingCat.ofHom (algebraMap O₀ κ₁)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h₂ : a₂ ≫ i = Spec.map (CommRingCat.ofHom (algebraMap O₀ κ₂)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hgc : GeometricallyConnected a₂ := geometricallyConnected_specMap_algebraMap (k := κ₀) κ₂
  have hconn : ConnectedSpace ↥(pullback a₁ a₂ : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace (f := a₂) a₁ _ _ (IsPullback.of_hasPullback a₁ a₂).flip
  have hpb : IsPullback (pullback.fst a₁ a₂) (pullback.snd a₁ a₂) (Spec.map (CommRingCat.ofHom (algebraMap O₀ κ₁)))
      (Spec.map (CommRingCat.ofHom (algebraMap O₀ κ₂))) := by
    rw [← h₁, ← h₂]
    exact ⟨⟨by rw [pullback.condition_assoc]⟩, ⟨pullbackIsPullbackOfCompMono a₁ a₂ i⟩⟩
  let e : pullback a₁ a₂ ≅ Spec (.of (κ₁ ⊗[O₀] κ₂)) := hpb.isoPullback ≪≫ pullbackSpecIso O₀ κ₁ κ₂
  exact ObjectProperty.prop_of_iso (fun Z : Scheme.{u} ↦ ConnectedSpace Z) e hconn

/-- Let `O₀` be strictly henselian, `C₀` a henselian local algebra over `O₀` (by a local map) and `O` a local integral algebra over `O₀`. Then `C₀ ⊗ O` is a local ring. -/
theorem isLocalRing_tensorProduct_of_isIntegral {O₀ C₀ O : Type u} [CommRing O₀] [CommRing C₀] [CommRing O] [IsStrictlyHenselian O₀] [HenselianLocalRing C₀]
    [IsLocalRing O] [Algebra O₀ C₀] [Algebra O₀ O] [IsLocalHom (algebraMap O₀ C₀)] [Algebra.IsIntegral O₀ O] : IsLocalRing (C₀ ⊗[O₀] O) := by
  have hOl : IsLocalHom (algebraMap O₀ O) :=
    ((local_hom_TFAE (algebraMap O₀ O)).out 1 5).mpr (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal O)))
  let f : C₀ →ₐ[O₀] ResidueField C₀ := IsScalarTower.toAlgHom O₀ C₀ (ResidueField C₀)
  let g : O →ₐ[O₀] ResidueField O := IsScalarTower.toAlgHom O₀ O (ResidueField O)
  have hf : Function.Surjective f := residue_surjective
  have hg : Function.Surjective g := residue_surjective
  have hkf : RingHom.ker f = maximalIdeal C₀ := ker_residue
  have hkg : RingHom.ker g = maximalIdeal O := ker_residue
  let π : C₀ ⊗[O₀] O →ₐ[O₀] ResidueField C₀ ⊗[O₀] ResidueField O := Algebra.TensorProduct.map f g
  have hT : ConnectedSpace (PrimeSpectrum (ResidueField C₀ ⊗[O₀] ResidueField O)) := connectedSpace_tensorProduct_residueField _ _
  have hker : RingHom.ker π = (maximalIdeal C₀).map (Algebra.TensorProduct.includeLeft : C₀ →ₐ[O₀] C₀ ⊗[O₀] O) ⊔
      (maximalIdeal O).map (Algebra.TensorProduct.includeRight : O →ₐ[O₀] C₀ ⊗[O₀] O) := by
    rw [← hkf, ← hkg]
    exact Algebra.TensorProduct.map_ker f g hf hg
  have hnt : Nontrivial (C₀ ⊗[O₀] O) := by
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum (ResidueField C₀ ⊗[O₀] ResidueField O)) := inferInstance
    have := p.nontrivial
    exact π.toRingHom.domain_nontrivial
  have hint : Algebra.IsIntegral C₀ (C₀ ⊗[O₀] O) := inferInstance
  -- the kernel lies in all maximal ideals
  have hle : ∀ M : Ideal (C₀ ⊗[O₀] O), M.IsMaximal → RingHom.ker π ≤ M := by
    intro M hM
    have h₁ : M.comap (algebraMap C₀ (C₀ ⊗[O₀] O)) = maximalIdeal C₀ :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := C₀) M)
    have h₂ : M.comap (Algebra.TensorProduct.includeRight : O →ₐ[O₀] C₀ ⊗[O₀] O).toRingHom = maximalIdeal O := by
      let P : Ideal O := M.comap (Algebra.TensorProduct.includeRight : O →ₐ[O₀] C₀ ⊗[O₀] O).toRingHom
      have hP : P.IsPrime := Ideal.comap_isPrime _ _
      have h3 : P.comap (algebraMap O₀ O) = maximalIdeal O₀ := by
        have h4 : (Algebra.TensorProduct.includeRight : O →ₐ[O₀] C₀ ⊗[O₀] O).toRingHom.comp (algebraMap O₀ O) =
            (algebraMap C₀ (C₀ ⊗[O₀] O)).comp (algebraMap O₀ C₀) := by
          ext x
          exact ((Algebra.TensorProduct.includeRight : O →ₐ[O₀] C₀ ⊗[O₀] O).commutes x).trans
            (IsScalarTower.algebraMap_apply O₀ C₀ (C₀ ⊗[O₀] O) x)
        rw [Ideal.comap_comap, h4, ← Ideal.comap_comap, h₁]
        exact ((local_hom_TFAE (algebraMap O₀ C₀)).out 1 5).1 ‹_›
      exact eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P (by rw [h3]; infer_instance))
    rw [hker, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    exact ⟨h₁.ge, h₂.ge⟩
  have key : ∀ e : C₀ ⊗[O₀] O, IsIdempotentElem e → π e = 0 → e = 0 := by
    intro e he h0
    have h₁ : IsUnit (1 - e) := by
      by_contra hno
      obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hno)
      have h₂ : e ∈ M := hle M hM h0
      exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (by simpa using M.add_mem hm h₂))
    refine h₁.mul_left_cancel ?_
    rw [sub_mul, one_mul, he.eq, sub_self, mul_zero]
  refine HenselianLocalRing.isLocalRing_of_isIntegral C₀ fun e he ↦ ?_
  rcases (trivialIdempotents_of_connectedSpace_primeSpectrum : TrivialIdempotents _) _ (he.map π) with h1 | h1
  · exact Or.inl (key e he h1)
  · right
    have h2 := key (1 - e) he.one_sub (by rw [map_sub, map_one, h1, sub_self])
    exact (sub_eq_zero.1 h2).symm

set_option maxHeartbeats 1600000 in
-- many tensor products
/-- SGA 4 XV 2.1 for rings, degree zero: the fibres of a union of smooth algebras are connected. -/
theorem connectedSpace_spec_tensorProduct {O₀ C₀ : Type u} [CommRing O₀] [CommRing C₀] [IsStrictlyHenselian O₀] [IsStrictlyHenselian C₀] [Algebra O₀ C₀]
    [IsLocalHom (algebraMap O₀ C₀)] [Module.Flat O₀ C₀]
    (hU : ∀ W : Finset C₀, ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra O₀ Y) (_ : Algebra.Smooth O₀ Y) (m : Y →ₐ[O₀] C₀),
      (m : Y →+* C₀).Flat ∧ ∀ w ∈ W, w ∈ Set.range m)
    {K : Type u} [Field K] [IsSepClosed K] [Algebra O₀ K] (halg : ∀ z : K, ∃ p : Polynomial O₀, p.map (algebraMap O₀ K) ≠ 0 ∧ Polynomial.aeval z p = 0) :
    ConnectedSpace (PrimeSpectrum (C₀ ⊗[O₀] K)) := by
  -- the base
  let A := O₀ ⧸ RingHom.ker (algebraMap O₀ K)
  let : Algebra A K := (Ideal.Quotient.lift _ (algebraMap O₀ K) fun _ h => h).toAlgebra
  have : IsScalarTower O₀ A K := .of_algebraMap_eq fun _ => rfl
  have hAK : Function.Injective (algebraMap A K) := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hdomA : IsDomain A := hAK.isDomain (algebraMap A K)
  have hlocA : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hshA : IsStrictlyHenselian A := IsStrictlyHenselian.of_finite (A := O₀) A
  have hAKalg : Algebra.IsAlgebraic A K := ⟨fun z => by
    obtain ⟨p, hp, hpz⟩ := halg z
    refine ⟨p.map (algebraMap O₀ A), fun h0 => hp ?_, ?_⟩
    · rw [IsScalarTower.algebraMap_eq O₀ A K, ← Polynomial.map_map, h0, Polynomial.map_zero]
    · rw [Polynomial.aeval_map_algebraMap, hpz]⟩
  let O := integralClosure A K
  have hfrO : IsFractionRing O K := integralClosure.isFractionRing_of_algebraic fun x hx => hAK (hx.trans (map_zero _).symm)
  have hicO : IsIntegrallyClosed O := (isIntegrallyClosed_iff K).2 fun {w} hw => ⟨⟨w, isIntegral_trans (R := A) (A := O) w hw⟩, rfl⟩
  have hlocO : IsLocalRing O := HenselianLocalRing.isLocalRing_of_isIntegral A fun e he => IsIdempotentElem.iff_eq_zero_or_one.1 he
  have hshO : IsStrictlyHenselian O := isStrictlyHenselian_of_isIntegral A O
  have hO₀O : Algebra.IsIntegral O₀ O := ⟨fun o => by
    have h1 : IsIntegral A o := Algebra.IsIntegral.isIntegral o
    exact isIntegral_trans (R := O₀) (A := A) o h1⟩
  -- the local algebra
  let C := C₀ ⊗[O₀] O
  let S := C₀ ⊗[O₀] K
  let : Algebra O C := (Algebra.TensorProduct.includeRight : O →ₐ[O₀] C).toRingHom.toAlgebra
  have : IsScalarTower O₀ O C := .of_algebraMap_eq fun x => ((Algebra.TensorProduct.includeRight : O →ₐ[O₀] C).commutes x).symm
  let j : C →ₐ[C₀] S := Algebra.TensorProduct.map (AlgHom.id C₀ C₀) (IsScalarTower.toAlgHom O₀ O K)
  let : Algebra C S := j.toRingHom.toAlgebra
  have : IsScalarTower C₀ C S := .of_algebraMap_eq fun x => (j.commutes x).symm
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors O)) S :=
    IsLocalization.tensorProduct_tensorProduct_right O₀ C₀ (nonZeroDivisors O) K (by
      ext o
      change j ((1 : C₀) ⊗ₜ[O₀] o) = (1 : C₀) ⊗ₜ[O₀] algebraMap O K o
      rfl)
  have hintC : Algebra.IsIntegral C₀ C := inferInstance
  have hlocC : IsLocalRing C := isLocalRing_tensorProduct_of_isIntegral
  have hshC : IsStrictlyHenselian C := isStrictlyHenselian_of_isIntegral C₀ C
  -- the union of smooth algebras
  have hUC : IsUnionSmooth O C := by
    refine isUnionSmooth_of_flat fun W => ?_
    classical
    choose T hT using fun w : C => TensorProduct.exists_finset w
    obtain ⟨Y, _, _, _, m, hmf, hmW⟩ := hU (W.biUnion fun w => (T w).image Prod.fst)
    let R := Y ⊗[O₀] O
    let : Algebra O R := (Algebra.TensorProduct.includeRight : O →ₐ[O₀] R).toRingHom.toAlgebra
    have hsm : Algebra.Smooth O R := by
      have h1 : Algebra.Smooth O (O ⊗[O₀] Y) := inferInstance
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm O₀ O Y).toRingEquiv) fun o => rfl)
    let mR : R →ₐ[O] C := { (Algebra.TensorProduct.map m (AlgHom.id O₀ O) : R →ₐ[O₀] C).toRingHom with
      commutes' := fun o => by
        change Algebra.TensorProduct.map m (AlgHom.id O₀ O) ((1 : Y) ⊗ₜ[O₀] o) = (1 : C₀) ⊗ₜ o
        rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] }
    refine ⟨R, inferInstance, inferInstance, hsm, mR, flat_tensorProduct_map m hmf, fun w hw => ?_⟩
    have h1 : ∀ p ∈ T w, ∃ y : Y, m y = p.1 := fun p hp =>
      hmW _ (Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_image_of_mem _ hp⟩)
    choose! y hy using h1
    refine ⟨∑ p ∈ T w, y p ⊗ₜ p.2, ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (hT w).symm
    change Algebra.TensorProduct.map m (AlgHom.id O₀ O) (y p ⊗ₜ[O₀] p.2) = p.1 ⊗ₜ p.2
    rw [Algebra.TensorProduct.map_tmul, hy p hp, AlgHom.id_apply]
  have hdomC : IsDomain C := hUC.isDomain
  have hOC : Function.Injective (algebraMap O C) := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    by_contra ho0
    have hfl : Module.Flat O (O ⊗[O₀] C₀) := inferInstance
    have h1 : algebraMap O (O ⊗[O₀] C₀) o = 0 := (Algebra.TensorProduct.comm O₀ O C₀).injective (by
      rw [map_zero]
      exact ho)
    have hnt : Nontrivial (O ⊗[O₀] C₀) := (Algebra.TensorProduct.comm O₀ O C₀).toRingEquiv.surjective.nontrivial
    have h2 := (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := O ⊗[O₀] C₀) (mem_nonZeroDivisors_of_ne_zero ho0)).right_eq_zero_of_smul (x := 1)
      (by rw [Algebra.smul_def, mul_one, h1])
    exact one_ne_zero h2
  -- the generic fibre
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors O)
  have hM : M ≤ nonZeroDivisors C := by
    rintro _ ⟨o, ho, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero ho (hOC (h.trans (map_zero _).symm))
  have hdomS : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  exact inferInstanceAs (ConnectedSpace (PrimeSpectrum S))

/-- SGA 4 XV 2.1 for rings, in degrees zero and one: the fibres of a union of smooth algebras are `1`-aspherical for the primes which are invertible on the base. -/
theorem isOneAspherical_spec_tensorProduct_of_smooth {O₀ C₀ : Type u} [CommRing O₀] [CommRing C₀] [IsStrictlyHenselian O₀] [IsStrictlyHenselian C₀] [Algebra O₀ C₀]
    [IsLocalHom (algebraMap O₀ C₀)] [Module.Flat O₀ C₀]
    (hU : ∀ W : Finset C₀, ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra O₀ Y) (_ : Algebra.Smooth O₀ Y) (m : Y →ₐ[O₀] C₀),
      (m : Y →+* C₀).Flat ∧ ∀ w ∈ W, w ∈ Set.range m)
    {K : Type u} [Field K] [IsSepClosed K] [Algebra O₀ K] (halg : ∀ z : K, ∃ p : Polynomial O₀, p.map (algebraMap O₀ K) ≠ 0 ∧ Polynomial.aeval z p = 0)
    (L : Set ℕ) (hL : ∀ ℓ ∈ L, IsUnit (ℓ : O₀)) : IsOneAspherical L (Spec (.of (C₀ ⊗[O₀] K))) :=
  isOneAspherical_spec_tensorProduct hU halg (connectedSpace_spec_tensorProduct hU halg) L hL

end SGA.SGA4.ExposeXVI
