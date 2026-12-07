/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import SGA.Foundations.Etale.LocalAcyclicity
import SGA.Foundations.Etale.LocalAcyclicityHenselian
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.Foundations.HenselianFinite
import StacksFrontier.RingTheory.Henselian.StrictHenselization.BaseChange

/-!
# Strict localizations under integral changes of base

Let `f : X ⟶ S` and `g : S' ⟶ S` be morphisms, and `f' : X' ⟶ S'` the base change of `f`.

* `Scheme.Hom.IsLocallyIntegral g`: the maps between strict localizations given by `g` are integral. This is so for `g` integral
  (`isLocallyIntegral_of_isIntegralHom`) and for `g` weakly étale (`isLocallyIntegral_of_weaklyEtale`), and for composites.
* `Scheme.Hom.isPullback_strictLocalizationMap`: then the strict localizations of `X'`, `X`, `S'`, `S` at a geometric point of `X'` form a cartesian
  square.

So `f` and `f'` have the same Milnor fibres. See `SGA.SGA1.ExposeXIII.LocalAcyclicityIntegral` for the consequence: if `f` is locally acyclic, `f'` is
locally acyclic (SGA 4 XV 1.10).

## References

* [SGA 4, Exposé XV, 1.9 and 1.10][sga4]
* [EGA IV, 18.8.10][ega4]
-/

universe u v w

open CategoryTheory Limits IsLocalRing TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace IsLocalRing

section Tensor

variable (R : Type*) [CommRing R] [IsLocalRing R] (A : Type*) [CommRing A] [IsLocalRing A] [Algebra R A] (B : Type*) [CommRing B] [IsLocalRing B]
  [Algebra R B] [Algebra.IsIntegral R B] [IsLocalHom (algebraMap R A)] [IsLocalHom (algebraMap R B)]

/-- The residue field of a local ring which is integral over a local ring `R` is algebraic over the residue field of `R`. -/
lemma isIntegral_residueField : Algebra.IsIntegral (ResidueField R) (ResidueField B) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := residue_surjective x
  have hb : IsIntegral R (residue B b) := (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom R B (ResidueField B))
  exact hb.tower_top

omit [IsLocalRing R] [IsLocalRing A] [Algebra R A] [IsLocalRing B] [Algebra R B] [Algebra.IsIntegral R B] [IsLocalHom (algebraMap R A)]
  [IsLocalHom (algebraMap R B)] in
variable {A B} in
lemma isLocalHom_quotient_comp [IsLocalRing A] {M : Ideal B} [M.IsMaximal] (j : A →+* B) (hj : M.comap j = maximalIdeal A) :
    IsLocalHom ((Ideal.Quotient.mk M).comp j) := by
  refine ⟨fun t ht ↦ ?_⟩
  by_contra hn
  have h₁ : t ∈ M.comap j := hj ▸ (mem_maximalIdeal t).2 hn
  have h₂ : (Ideal.Quotient.mk M).comp j t = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h₁
  rw [h₂] at ht
  exact not_isUnit_zero ht

/-- Let `R → A` and `R → B` be local homomorphisms of local rings, with `R → B` integral, and suppose that the residue field of `R` is separably
closed. Then `A ⊗_R B` is local. -/
theorem isLocalRing_tensorProduct [IsSepClosed (ResidueField R)] : IsLocalRing (A ⊗[R] B) := by
  have hint := isIntegral_residueField R B
  have hpi : IsPurelyInseparable (ResidueField R) (ResidueField B) := inferInstance
  let D := ResidueField A ⊗[ResidueField R] ResidueField B
  have hD : Nontrivial D := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left (ResidueField R) (ResidueField A)
    (ResidueField B) (algebraMap (ResidueField R) (ResidueField B)).injective
  -- the map to the tensor product of the residue fields
  let i₁ : A →ₐ[R] D := ((Algebra.TensorProduct.includeLeft : ResidueField A →ₐ[ResidueField R] D).restrictScalars R).comp
    (IsScalarTower.toAlgHom R A (ResidueField A))
  let i₂ : B →ₐ[R] D := ((Algebra.TensorProduct.includeRight : ResidueField B →ₐ[ResidueField R] D).restrictScalars R).comp
    (IsScalarTower.toAlgHom R B (ResidueField B))
  let π : A ⊗[R] B →ₐ[R] D := Algebra.TensorProduct.lift i₁ i₂ fun _ _ ↦ Commute.all _ _
  have hne : Nontrivial (A ⊗[R] B) := π.toRingHom.domain_nontrivial
  have : Algebra.IsIntegral A (A ⊗[R] B) := inferInstance
  -- every maximal ideal comes from a prime of `D`
  have key (M : Ideal (A ⊗[R] B)) (hM : M.IsMaximal) : ∃ q : PrimeSpectrum D, M = q.asIdeal.comap π.toRingHom := by
    let _ : Field ((A ⊗[R] B) ⧸ M) := Ideal.Quotient.field M
    let L := (A ⊗[R] B) ⧸ M
    let ρ : A ⊗[R] B →ₐ[R] L := Ideal.Quotient.mkₐ R M
    have hA : M.comap (algebraMap A (A ⊗[R] B)) = maximalIdeal A := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    have hR : M.comap (algebraMap R (A ⊗[R] B)) = maximalIdeal R := by
      rw [IsScalarTower.algebraMap_eq R A, ← Ideal.comap_comap, hA]
      exact ((local_hom_TFAE (algebraMap R A)).out 1 5).mp ‹_›
    have hB : M.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom = maximalIdeal B := by
      have hp : (M.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom).IsPrime := Ideal.comap_isPrime _ _
      refine eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R) _ ?_)
      rw [Ideal.comap_comap]
      have e : (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.comp (algebraMap R B) = algebraMap R (A ⊗[R] B) :=
        RingHom.ext fun r ↦ AlgHom.commutes (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) r
      rw [e, hR]
      exact maximalIdeal.isMaximal R
    have := isLocalHom_quotient_comp (M := M) (algebraMap A (A ⊗[R] B)) hA
    have := isLocalHom_quotient_comp (M := M) _ hB
    let a₀ : ResidueField A →+* L := ResidueField.lift ((Ideal.Quotient.mk M).comp (algebraMap A (A ⊗[R] B)))
    let b₀ : ResidueField B →+* L :=
      ResidueField.lift ((Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom)
    let _ : Algebra (ResidueField R) L := (a₀.comp (algebraMap (ResidueField R) (ResidueField A))).toAlgebra
    let a : ResidueField A →ₐ[ResidueField R] L := { a₀ with commutes' := fun _ ↦ rfl }
    let b : ResidueField B →ₐ[ResidueField R] L := { b₀ with
      commutes' := fun r ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective r
        change ρ (Algebra.TensorProduct.includeRight (algebraMap R B r)) = ρ (algebraMap A (A ⊗[R] B) (algebraMap R A r))
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
    let θ : D →ₐ[ResidueField R] L := Algebra.TensorProduct.lift a b fun _ _ ↦ Commute.all _ _
    have hθ (z : A ⊗[R] B) : θ (π z) = ρ z := by
      induction z with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | tmul x y =>
        have e₁ : π (x ⊗ₜ y) = (residue A x) ⊗ₜ[ResidueField R] (residue B y) := by
          change Algebra.TensorProduct.lift i₁ i₂ _ (x ⊗ₜ y) = _
          rw [Algebra.TensorProduct.lift_tmul]
          change (residue A x ⊗ₜ[ResidueField R] (1 : ResidueField B)) * ((1 : ResidueField A) ⊗ₜ[ResidueField R] residue B y) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [e₁]
        change Algebra.TensorProduct.lift a b _ (residue A x ⊗ₜ residue B y) = _
        rw [Algebra.TensorProduct.lift_tmul]
        change ρ (x ⊗ₜ 1) * ρ (1 ⊗ₜ y) = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    refine ⟨⟨RingHom.ker θ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
    ext z
    rw [Ideal.mem_comap]
    change z ∈ M ↔ θ (π z) = 0
    rw [hθ]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hsub : Subsingleton (PrimeSpectrum D) :=
    (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable (k := ResidueField R) (K := ResidueField B)
      (R := ResidueField A)).injective.subsingleton
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (A ⊗[R] B)
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' ↦ ?_⟩
  obtain ⟨q, hq⟩ := key M hM
  obtain ⟨q', hq'⟩ := key M' hM'
  rw [hq, hq', Subsingleton.elim q q']

end Tensor

section Localization

variable (R : Type*) [CommRing R] [HenselianLocalRing R] {B : Type*} [CommRing B] [Algebra R B] [Algebra.IsIntegral R B]

include R in
/-- Let `B` be an integral algebra over a henselian local ring. The map from `B` to its localization at a maximal ideal is surjective. -/
theorem surjective_algebraMap_localization_of_isIntegral (M : Ideal B) [hM : M.IsMaximal] :
    Function.Surjective (algebraMap B (Localization.AtPrime M)) := by
  intro z
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq M.primeCompl z
  -- an inverse of `s` near `M`
  let C := Algebra.adjoin R ({(s : B)} : Set B)
  have : Module.Finite R C := Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral (s : B))
  let t : C := ⟨s, Algebra.self_mem_adjoin_singleton R (s : B)⟩
  let q : PrimeSpectrum C := ⟨M.comap C.val.toRingHom, Ideal.comap_isPrime _ _⟩
  have hq : q.asIdeal.comap (algebraMap R C) = maximalIdeal R := by
    have h₁ : q.asIdeal.comap (algebraMap R C) = M.comap (algebraMap R B) := by
      change (M.comap C.val.toRingHom).comap (algebraMap R C) = _
      rw [Ideal.comap_comap]
      congr 1
    rw [h₁]
    exact eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  obtain ⟨e, he, hsep⟩ := HenselianLocalRing.exists_isIdempotentElem_notMem_iff (A := R) q hq
  have hu : IsUnit (t * e + (1 - e)) := by
    by_contra hn
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    have hm' : (⟨m, hm.isPrime⟩ : PrimeSpectrum C).asIdeal.comap (algebraMap R C) = maximalIdeal R :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m)
    have h₂ : (t * e + (1 - e)) * e = t * e := by
      have h₃ : e * e = e := he
      linear_combination (t - 1) * h₃
    have h₄ : t * e ∈ m := h₂ ▸ m.mul_mem_right e hmem
    have h₅ : 1 - e ∈ m := by
      have := m.sub_mem hmem h₄
      rwa [add_sub_cancel_left] at this
    by_cases hem : e ∈ m
    · exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using m.add_mem h₅ hem))
    · have h₆ : (⟨m, hm.isPrime⟩ : PrimeSpectrum C) = q := (hsep _ hm').1 hem
      have h₇ : t ∈ m := (hm.isPrime.mem_or_mem h₄).resolve_right hem
      have h₈ : t ∈ q.asIdeal := h₆ ▸ h₇
      exact s.2 h₈
  obtain ⟨v, hv⟩ := hu
  have heM : (e : B) ∉ M := (hsep q hq).2 rfl
  have heu : algebraMap B (Localization.AtPrime M) (e : B) = 1 := by
    have h₁ : IsUnit (algebraMap B (Localization.AtPrime M) (e : B)) := IsLocalization.map_units (Localization.AtPrime M) (⟨e, heM⟩ : M.primeCompl)
    have h₂ : algebraMap B (Localization.AtPrime M) (e : B) * algebraMap B (Localization.AtPrime M) (e : B) =
        algebraMap B (Localization.AtPrime M) (e : B) * 1 := by
      rw [← map_mul, mul_one]
      exact congrArg _ (congrArg Subtype.val (he : e * e = e))
    exact h₁.mul_left_cancel h₂
  let t' : C := e * (v⁻¹ : Cˣ)
  have ht' : t * t' = e := by
    have h₁ : t * e = (v : C) * e := by
      have h₃ : e * e = e := he
      rw [hv]
      linear_combination (1 - t) * h₃
    calc t * (e * (v⁻¹ : Cˣ)) = t * e * (v⁻¹ : Cˣ) := (mul_assoc _ _ _).symm
      _ = (v : C) * e * (v⁻¹ : Cˣ) := by rw [h₁]
      _ = e := by rw [mul_comm (v : C) e, mul_assoc, Units.mul_inv, mul_one]
  have hst : algebraMap B (Localization.AtPrime M) s * algebraMap B (Localization.AtPrime M) (t' : B) = 1 := by
    rw [← map_mul, ← heu]
    exact congrArg _ (congrArg Subtype.val ht')
  refine ⟨b * (t' : B), ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, map_mul, mul_assoc, mul_comm (algebraMap B (Localization.AtPrime M) (t' : B)), hst, mul_one]

/-- The localization at a maximal ideal of an integral algebra over a henselian local ring is integral. -/
theorem isIntegral_localization_of_isIntegral (M : Ideal B) [M.IsMaximal] : Algebra.IsIntegral R (Localization.AtPrime M) :=
  ⟨fun z ↦ by
    obtain ⟨b, rfl⟩ := surjective_algebraMap_localization_of_isIntegral R M z
    exact (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom R B (Localization.AtPrime M))⟩

end Localization

end IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

section Lift

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {C : CommRingCat.{u}} (α : C ⟶ .of Ω) (g₀ : Spec C ⟶ X)
  (hg₀ : Spec.map α ≫ g₀ = ξ)

attribute [local instance] residueFieldAlgebra stalkAlgebra isScalarTower_stalkAlgebra

include hg₀ in
/-- The values of the strict localization at a geometric point lie in every local ring with separably closed residue field and with a local map to `X`
through this geometric point. -/
lemma strictLocalizationToField_mem_range_of_isSepClosed [IsLocalRing C] [IsSepClosed (ResidueField C)] [IsLocalHom α.hom]
    (z : ξ.strictLocalization) : ξ.strictLocalizationToField z ∈ Set.range α := by
  have hgx : g₀ (closedPoint C) = ξ.imagePoint := by
    rw [← ξ.apply_eq_imagePoint (closedPoint Ω), ← hg₀, Scheme.Hom.comp_apply, Spec_closedPoint]
  obtain ⟨β, hβl, hβ⟩ := Scheme.exists_SpecMap_fromSpecStalk_eq g₀ hgx
  have hαβ : β ≫ α = CommRingCat.ofHom (algebraMap (X.presheaf.stalk ξ.imagePoint) Ω) := by
    apply Scheme.SpecMap_comp_fromSpecStalk_injective
    rw [SpecMap_algebraMap_fromSpecStalk, Spec.map_comp, Category.assoc, hβ, hg₀]
  let _ : Algebra (ResidueField (X.presheaf.stalk ξ.imagePoint)) (ResidueField C) := (ResidueField.map β.hom).toAlgebra
  let _ : Algebra (ResidueField C) Ω := (ResidueField.lift α.hom).toAlgebra
  have : IsScalarTower (ResidueField (X.presheaf.stalk ξ.imagePoint)) (ResidueField C) Ω := by
    refine .of_algebraMap_eq fun r ↦ ?_
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    exact (congrArg (fun φ : X.presheaf.stalk ξ.imagePoint ⟶ .of Ω ↦ φ.hom r) hαβ).symm
  have h₁ := StrictHenselization.pointHom_mem_separableClosure (X.presheaf.stalk ξ.imagePoint) Ω z
  have h₂ : IsSeparable (ResidueField C) (StrictHenselization.pointHom z : Ω) := (mem_separableClosure_iff.1 h₁).tower_top _
  have h₃ : separableClosure (ResidueField C) Ω = ⊥ := IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _
  have h₄ : (StrictHenselization.pointHom z : Ω) ∈ separableClosure (ResidueField C) Ω := mem_separableClosure_iff.2 h₂
  rw [h₃] at h₄
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h₄
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨c, hc⟩

include hg₀ in
/-- A henselian local ring with separably closed residue field, through a geometric point of `X`, is the strict localization of `X` if it maps to it
and has no endomorphisms over `X`. -/
theorem isIso_of_strictLocalization [HenselianLocalRing C] [IsSepClosed (ResidueField C)] [IsLocalHom α.hom]
    (c : Spec ξ.strictLocalization ⟶ Spec C) (hc₁ : c ≫ g₀ = ξ.fromSpecStrictLocalization) (hc₂ : ξ.toSpecStrictLocalization ≫ c = Spec.map α)
    (huniq : ∀ θ : Spec C ⟶ Spec C, θ ≫ g₀ = g₀ → Spec.map α ≫ θ = Spec.map α → θ = 𝟙 _) : IsIso c := by
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := ξ.existsUnique_lift_strictLocalization α g₀ hg₀
    (ξ.strictLocalizationToField_mem_range_of_isSepClosed α g₀ hg₀)
  refine ⟨ψ, ?_, ?_⟩
  · exact ξ.eq_id_of_strictLocalization (by rw [Category.assoc, hψ₁, hc₁]) (by rw [reassoc_of% hc₂, hψ₂])
  · exact huniq _ (by rw [Category.assoc, hc₁, hψ₁]) (by rw [reassoc_of% hψ₂, hc₂])

end Lift

/-- The residue field of a local ring which is integral over a strictly henselian ring is separably closed, and the ring is henselian. -/
lemma isStrictlyHenselian_of_isIntegral {A C : CommRingCat.{u}} [IsStrictlyHenselian A] [IsLocalRing C] (i : A ⟶ C) (hi : i.hom.IsIntegral) :
    IsStrictlyHenselian C := by
  let _ : Algebra A C := i.hom.toAlgebra
  have : Algebra.IsIntegral A C := ⟨hi⟩
  have h₁ : HenselianLocalRing C := HenselianLocalRing.of_isIntegral (A := A)
  have : IsLocalHom (algebraMap A C) :=
    ((local_hom_TFAE (algebraMap A C)).out 1 5).mpr (HenselianLocalRing.comap_eq_maximalIdeal_of_isMaximal inferInstance)
  have := isIntegral_residueField A C
  have h₂ : IsSepClosed (ResidueField C) := Algebra.IsAlgebraic.isSepClosed (F := ResidueField A)
  exact (isStrictlyHenselian_iff C).2 ⟨h₁, h₂⟩

/-- A point of a local ring `C` with values in a field is local, if it is so on a ring over which `C` is integral. -/
lemma isLocalHom_of_isIntegral {A C : CommRingCat.{u}} [IsLocalRing A] [IsLocalRing C] (i : A ⟶ C) (hi : i.hom.IsIntegral) {Ω : Type u} [Field Ω]
    (α : C ⟶ .of Ω) [IsLocalHom (i ≫ α).hom] : IsLocalHom α.hom := by
  let _ : Algebra A C := i.hom.toAlgebra
  have : Algebra.IsIntegral A C := ⟨hi⟩
  have hp : (RingHom.ker α.hom).IsPrime := RingHom.ker_isPrime _
  have hA : (RingHom.ker α.hom).comap (algebraMap A C) = maximalIdeal A := by
    have h₁ : (maximalIdeal (CommRingCat.of Ω)).comap (i ≫ α).hom = maximalIdeal A := ((local_hom_TFAE (i ≫ α).hom).out 1 5).mp ‹_›
    rw [← h₁]
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, mem_maximalIdeal, mem_nonunits_iff]
    change α.hom (i.hom a) = 0 ↔ ¬ IsUnit (α.hom (i.hom a))
    rw [isUnit_iff_ne_zero (G₀ := Ω), not_not]
  have hM : RingHom.ker α.hom = maximalIdeal C := by
    refine eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ ?_)
    rw [hA]
    exact maximalIdeal.isMaximal A
  refine ⟨fun c hc ↦ ?_⟩
  by_contra hn
  have h₁ : c ∈ RingHom.ker α.hom := hM ▸ (mem_maximalIdeal c).2 hn
  rw [RingHom.mem_ker] at h₁
  rw [h₁] at hc
  exact not_isUnit_zero hc

section Pullback

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'}

/-- The maps between the strict localizations given by `g` are integral. -/
def IsLocallyIntegral (g : S' ⟶ S) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S'), IsIntegralHom (g.strictLocalizationMap s)

lemma IsLocallyIntegral.comp {S'' : Scheme.{u}} {h : S'' ⟶ S'} (hh : h.IsLocallyIntegral) (hg : g.IsLocallyIntegral) :
    (h ≫ g).IsLocallyIntegral := by
  intro Ω _ _ s
  rw [strictLocalizationMap_comp]
  have := hh Ω s
  have := hg Ω (s ≫ h)
  infer_instance

/-- A weakly étale morphism gives isomorphisms between strict localizations. -/
lemma isLocallyIntegral_of_weaklyEtale (g : S' ⟶ S) [WeaklyEtale g] : g.IsLocallyIntegral := by
  intro Ω _ _ s
  have := g.isIso_strictLocalizationMap_of_weaklyEtale s
  infer_instance

/-- The map of rings given by the map between strict localizations is local. -/
lemma isLocalHom_preimage_of_toSpec {Ω : Type u} [Field Ω] {ξ : Spec (.of Ω) ⟶ X} {σ : Spec (.of Ω) ⟶ S}
    {a : Spec ξ.strictLocalization ⟶ Spec σ.strictLocalization} (ha : ξ.toSpecStrictLocalization ≫ a = σ.toSpecStrictLocalization) :
    IsLocalHom (Spec.preimage a).hom := by
  have h₁ : Spec.preimage a ≫ ξ.strictLocalizationToField = σ.strictLocalizationToField := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact ha
  refine ⟨fun r hr ↦ ?_⟩
  have h₂ : IsUnit (σ.strictLocalizationToField.hom r) := by
    rw [← h₁]
    exact hr.map ξ.strictLocalizationToField.hom
  have h₃ : IsLocalHom σ.strictLocalizationToField.hom := inferInstance
  exact h₃.map_nonunit r h₂

/-- Let `ξ'` be a geometric point of the fibre product `X' = X ×_S S'`. If the map between the strict localizations of `S'` and `S` is integral, the
strict localizations form a cartesian square. (Statement for maps `a`, `b` between the strict localizations.) -/
theorem isPullback_strictLocalization_aux (hsq : IsPullback g' f' f g) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ' : Spec (.of Ω) ⟶ X')
    {ξ : Spec (.of Ω) ⟶ X} {σ' : Spec (.of Ω) ⟶ S'} {σ : Spec (.of Ω) ⟶ S}
    {a : Spec ξ.strictLocalization ⟶ Spec σ.strictLocalization} (ha₁ : a ≫ σ.fromSpecStrictLocalization = ξ.fromSpecStrictLocalization ≫ f)
    (ha₂ : ξ.toSpecStrictLocalization ≫ a = σ.toSpecStrictLocalization)
    {b : Spec σ'.strictLocalization ⟶ Spec σ.strictLocalization} (hb₁ : b ≫ σ.fromSpecStrictLocalization = σ'.fromSpecStrictLocalization ≫ g)
    (hb₂ : σ'.toSpecStrictLocalization ≫ b = σ.toSpecStrictLocalization) [IsIntegralHom b]
    {c : Spec ξ'.strictLocalization ⟶ Spec ξ.strictLocalization} (hc₁ : c ≫ ξ.fromSpecStrictLocalization = ξ'.fromSpecStrictLocalization ≫ g')
    (hc₂ : ξ'.toSpecStrictLocalization ≫ c = ξ.toSpecStrictLocalization)
    {d : Spec ξ'.strictLocalization ⟶ Spec σ'.strictLocalization} (hd₁ : d ≫ σ'.fromSpecStrictLocalization = ξ'.fromSpecStrictLocalization ≫ f')
    (hd₂ : ξ'.toSpecStrictLocalization ≫ d = σ'.toSpecStrictLocalization) (hcd : c ≫ a = d ≫ b) : IsPullback c d a b := by
  let R := σ.strictLocalization
  let A := ξ.strictLocalization
  let B := σ'.strictLocalization
  let φ : R ⟶ A := Spec.preimage a
  let ψ : R ⟶ B := Spec.preimage b
  have hφ : Spec.map φ = a := Spec.map_preimage a
  have hψ : Spec.map ψ = b := Spec.map_preimage b
  have hφl : IsLocalHom φ.hom := isLocalHom_preimage_of_toSpec ha₂
  have hψl : IsLocalHom ψ.hom := isLocalHom_preimage_of_toSpec hb₂
  let _ : Algebra R A := φ.hom.toAlgebra
  let _ : Algebra R B := ψ.hom.toAlgebra
  have : IsLocalHom (algebraMap R A) := hφl
  have : IsLocalHom (algebraMap R B) := hψl
  have hψi : ψ.hom.IsIntegral := by
    have : IsIntegralHom (Spec.map ψ) := by rw [hψ]; infer_instance
    exact (IsIntegralHom.SpecMap_iff).mp this
  have : Algebra.IsIntegral R B := ⟨hψi⟩
  -- the fibre product of the strict localizations
  let C : CommRingCat.{u} := .of (A ⊗[R] B)
  have hCl : IsLocalRing C := isLocalRing_tensorProduct R A B
  let i₁ : A ⟶ C := CommRingCat.ofHom (algebraMap A (A ⊗[R] B))
  let i₂ : B ⟶ C := CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom
  have hi₁ : i₁.hom.IsIntegral := fun x ↦ Algebra.IsIntegral.isIntegral (R := A) (A := A ⊗[R] B) x
  have hC := isStrictlyHenselian_of_isIntegral i₁ hi₁
  have hT : IsPullback (Spec.map i₁) (Spec.map i₂) a b := by
    rw [← hφ, ← hψ]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A B)
  -- its geometric point
  let ζ : Spec (.of Ω) ⟶ Spec C := hT.lift ξ.toSpecStrictLocalization σ'.toSpecStrictLocalization (ha₂.trans hb₂.symm)
  have hζ₁ : ζ ≫ Spec.map i₁ = ξ.toSpecStrictLocalization := hT.lift_fst _ _ _
  have hζ₂ : ζ ≫ Spec.map i₂ = σ'.toSpecStrictLocalization := hT.lift_snd _ _ _
  let α : C ⟶ .of Ω := Spec.preimage ζ
  have hα : Spec.map α = ζ := Spec.map_preimage ζ
  have hiα : i₁ ≫ α = ξ.strictLocalizationToField := by
    apply Spec.map_injective
    rw [Spec.map_comp, hα, hζ₁]
    rfl
  have : IsLocalHom (i₁ ≫ α).hom := by rw [hiα]; infer_instance
  have hαl := isLocalHom_of_isIntegral i₁ hi₁ α
  -- its map to `X'`
  let g₀ : Spec C ⟶ X' := hsq.lift (Spec.map i₁ ≫ ξ.fromSpecStrictLocalization) (Spec.map i₂ ≫ σ'.fromSpecStrictLocalization) (by
    rw [Category.assoc, ← ha₁, reassoc_of% hT.w, hb₁, Category.assoc])
  have hg₁ : g₀ ≫ g' = Spec.map i₁ ≫ ξ.fromSpecStrictLocalization := hsq.lift_fst _ _ _
  have hg₂ : g₀ ≫ f' = Spec.map i₂ ≫ σ'.fromSpecStrictLocalization := hsq.lift_snd _ _ _
  have hξ : ξ' ≫ g' = ξ := by
    rw [← ξ'.toSpecStrictLocalization_fromSpecStrictLocalization, Category.assoc, ← hc₁, reassoc_of% hc₂,
      toSpecStrictLocalization_fromSpecStrictLocalization]
  have hσ : ξ' ≫ f' = σ' := by
    rw [← ξ'.toSpecStrictLocalization_fromSpecStrictLocalization, Category.assoc, ← hd₁, reassoc_of% hd₂,
      toSpecStrictLocalization_fromSpecStrictLocalization]
  have hg₀ : Spec.map α ≫ g₀ = ξ' := by
    apply hsq.hom_ext
    · rw [Category.assoc, hg₁, hα, reassoc_of% hζ₁, toSpecStrictLocalization_fromSpecStrictLocalization, hξ]
    · rw [Category.assoc, hg₂, hα, reassoc_of% hζ₂, toSpecStrictLocalization_fromSpecStrictLocalization, hσ]
  -- the comparison
  let γ : Spec ξ'.strictLocalization ⟶ Spec C := hT.lift c d hcd
  have hγ₁ : γ ≫ Spec.map i₁ = c := hT.lift_fst _ _ _
  have hγ₂ : γ ≫ Spec.map i₂ = d := hT.lift_snd _ _ _
  have hγ : IsIso γ := by
    refine ξ'.isIso_of_strictLocalization α g₀ hg₀ γ ?_ ?_ fun θ hθ₁ hθ₂ ↦ ?_
    · apply hsq.hom_ext
      · rw [Category.assoc, hg₁, reassoc_of% hγ₁, hc₁]
      · rw [Category.assoc, hg₂, reassoc_of% hγ₂, hd₁]
    · rw [hα]
      apply hT.hom_ext
      · rw [Category.assoc, hγ₁, hc₂, hζ₁]
      · rw [Category.assoc, hγ₂, hd₂, hζ₂]
    · rw [hα] at hθ₂
      have e₁ : Spec.map α ≫ Spec.map i₁ ≫ ξ.fromSpecStrictLocalization = ξ := by
        rw [hα, reassoc_of% hζ₁, toSpecStrictLocalization_fromSpecStrictLocalization]
      have e₂ : Spec.map α ≫ Spec.map i₂ ≫ σ'.fromSpecStrictLocalization = σ' := by
        rw [hα, reassoc_of% hζ₂, toSpecStrictLocalization_fromSpecStrictLocalization]
      apply hT.hom_ext
      · refine (ξ.existsUnique_lift_strictLocalization α (Spec.map i₁ ≫ ξ.fromSpecStrictLocalization) e₁
          (ξ.strictLocalizationToField_mem_range_of_isSepClosed α _ e₁)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · rw [Category.assoc, ← hg₁, reassoc_of% hθ₁]
        · rw [hα, reassoc_of% hθ₂, hζ₁]
        · rw [Category.id_comp]
        · rw [Category.id_comp, hα, hζ₁]
      · refine (σ'.existsUnique_lift_strictLocalization α (Spec.map i₂ ≫ σ'.fromSpecStrictLocalization) e₂
          (σ'.strictLocalizationToField_mem_range_of_isSepClosed α _ e₂)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · rw [Category.assoc, ← hg₂, reassoc_of% hθ₁]
        · rw [hα, reassoc_of% hθ₂, hζ₂]
        · rw [Category.id_comp]
        · rw [Category.id_comp, hα, hζ₂]
  exact IsPullback.of_iso hT (asIso γ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← hγ₁]) (by simp [← hγ₂]) (by simp) (by simp)

/-- Let `ξ'` be a geometric point of the fibre product `X' = X ×_S S'`. If the maps between the strict localizations of `S'` and `S` are integral, the
strict localizations of `X'`, `X`, `S'`, `S` form a cartesian square. -/
theorem isPullback_strictLocalizationMap (hsq : IsPullback g' f' f g) (hg : g.IsLocallyIntegral) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ' : Spec (.of Ω) ⟶ X') (h : (ξ' ≫ f') ≫ g = (ξ' ≫ g') ≫ f) : IsPullback (g'.strictLocalizationMap ξ') (f'.strictLocalizationMap ξ')
      (f.strictLocalizationMap (ξ' ≫ g')) (g.strictLocalizationMap (ξ' ≫ f') ≫ (strictLocalizationIsoOfEq h).hom) := by
  have := hg Ω (ξ' ≫ f')
  have e₁ : (g'.strictLocalizationMap ξ' ≫ f.strictLocalizationMap (ξ' ≫ g')) =
      f'.strictLocalizationMap ξ' ≫ g.strictLocalizationMap (ξ' ≫ f') ≫ (strictLocalizationIsoOfEq h).hom := by
    refine (((ξ' ≫ g') ≫ f).existsUnique_lift_strictLocalization ξ'.strictLocalizationToField
      (ξ'.fromSpecStrictLocalization ≫ g' ≫ f) ?_ ?_).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have := ξ'.toSpecStrictLocalization_fromSpecStrictLocalization
      change ξ'.toSpecStrictLocalization ≫ _ = _
      rw [reassoc_of% this, Category.assoc]
    · intro z
      obtain ⟨z', hz'⟩ := (ξ' ≫ g').strictLocalizationToField_mem_range f z
      obtain ⟨z'', hz''⟩ := ξ'.strictLocalizationToField_mem_range g' z'
      exact ⟨z'', hz''.trans hz'⟩
    · rw [Category.assoc, strictLocalizationMap_fromSpecStrictLocalization, strictLocalizationMap_fromSpecStrictLocalization_assoc]
    · change ξ'.toSpecStrictLocalization ≫ _ = _
      rw [toSpecStrictLocalization_strictLocalizationMap_assoc, toSpecStrictLocalization_strictLocalizationMap]
    · rw [Category.assoc, Category.assoc, strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization, strictLocalizationMap_fromSpecStrictLocalization,
        strictLocalizationMap_fromSpecStrictLocalization_assoc, hsq.w]
    · change ξ'.toSpecStrictLocalization ≫ _ = _
      rw [toSpecStrictLocalization_strictLocalizationMap_assoc, toSpecStrictLocalization_strictLocalizationMap_assoc,
        toSpecStrictLocalization_strictLocalizationIsoOfEq_hom]
  refine isPullback_strictLocalization_aux hsq ξ' (strictLocalizationMap_fromSpecStrictLocalization _ _)
    (toSpecStrictLocalization_strictLocalizationMap _ _) ?_ ?_ (strictLocalizationMap_fromSpecStrictLocalization _ _)
    (toSpecStrictLocalization_strictLocalizationMap _ _) (strictLocalizationMap_fromSpecStrictLocalization _ _)
    (toSpecStrictLocalization_strictLocalizationMap _ _) e₁
  · rw [Category.assoc, strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization, strictLocalizationMap_fromSpecStrictLocalization]
  · rw [toSpecStrictLocalization_strictLocalizationMap_assoc, toSpecStrictLocalization_strictLocalizationIsoOfEq_hom]

end Pullback

section Integral

variable {S S' : Scheme.{u}}

/-- Let `B` be an integral algebra over a strictly henselian ring `A`, and `ε` a point of `B` with values in a field, over the closed point of `A`. The
local ring `C` of `B` at this point is integral over `A`, and strictly henselian. -/
theorem exists_localRing_of_isIntegral {A B : CommRingCat.{u}} [IsStrictlyHenselian A] (ψ : A ⟶ B) (hψ : ψ.hom.IsIntegral) {Ω : Type u} [Field Ω]
    (ε : B ⟶ .of Ω) [hε : IsLocalHom (ψ ≫ ε).hom] : ∃ (C : CommRingCat.{u}) (l : B ⟶ C) (α : C ⟶ .of Ω), IsStrictlyHenselian C ∧
      (ψ ≫ l).hom.IsIntegral ∧ IsLocalHom α.hom ∧ l ≫ α = ε ∧ Mono (Spec.map l) ∧
      ∀ (D : CommRingCat.{u}) (γ : B ⟶ D) (η : D ⟶ .of Ω) [IsLocalHom η.hom], γ ≫ η = ε → ∃ δ : C ⟶ D, l ≫ δ = γ := by
  let _ : Algebra A B := ψ.hom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hψ⟩
  let M : Ideal B := RingHom.ker ε.hom
  have hMp : M.IsPrime := RingHom.ker_isPrime _
  have hMA : M.comap (algebraMap A B) = maximalIdeal A := by
    have h₁ : (maximalIdeal (CommRingCat.of Ω)).comap (ψ ≫ ε).hom = maximalIdeal A := ((local_hom_TFAE (ψ ≫ ε).hom).out 1 5).mp hε
    rw [← h₁]
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.mem_ker, mem_maximalIdeal, mem_nonunits_iff]
    change ε.hom (ψ.hom a) = 0 ↔ ¬ IsUnit (ε.hom (ψ.hom a))
    rw [isUnit_iff_ne_zero (G₀ := Ω), not_not]
  have hM : M.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ (by rw [hMA]; exact maximalIdeal.isMaximal A)
  let C : CommRingCat.{u} := .of (Localization.AtPrime M)
  let l : B ⟶ C := CommRingCat.ofHom (algebraMap B (Localization.AtPrime M))
  have hCl : IsLocalRing C := inferInstanceAs (IsLocalRing (Localization.AtPrime M))
  have hi : (ψ ≫ l).hom.IsIntegral := by
    intro x
    obtain ⟨b, rfl⟩ := surjective_algebraMap_localization_of_isIntegral A M x
    exact (hψ b).map l.hom
  have hlmono : Mono (Spec.map l) := by
    have : IsClosedImmersion (Spec.map l) :=
      IsClosedImmersion.spec_of_surjective l (surjective_algebraMap_localization_of_isIntegral A M)
    infer_instance
  let α : C ⟶ .of Ω := CommRingCat.ofHom (IsLocalization.lift (M := M.primeCompl) (S := Localization.AtPrime M) (g := ε.hom) fun y ↦
    isUnit_iff_ne_zero.2 fun h ↦ y.2 h)
  have hlα : l ≫ α = ε := CommRingCat.hom_ext (RingHom.ext fun b ↦ IsLocalization.lift_eq _ b)
  have : IsLocalHom ((ψ ≫ l) ≫ α).hom := by
    rw [Category.assoc, hlα]
    exact hε
  refine ⟨C, l, α, isStrictlyHenselian_of_isIntegral (ψ ≫ l) hi, hi, isLocalHom_of_isIntegral (ψ ≫ l) hi α, hlα, hlmono, fun D γ η hη h ↦ ?_⟩
  refine ⟨CommRingCat.ofHom (IsLocalization.lift (M := M.primeCompl) (S := Localization.AtPrime M) (g := γ.hom) fun y ↦ hη.map_nonunit _ ?_),
    CommRingCat.hom_ext (RingHom.ext fun b ↦ IsLocalization.lift_eq _ b)⟩
  have h₁ : η.hom (γ.hom y) = ε.hom y := congrArg (fun φ : B ⟶ .of Ω ↦ φ.hom y) h
  exact (congrArg IsUnit h₁).mpr (isUnit_iff_ne_zero.2 fun h ↦ y.2 h)

/-- The strict localization of `S'` at a geometric point `s` is a localization of `S' ×_S Spec 𝒪^{sh}_{S,g(s)}`, if the last scheme is the spectrum of
an integral algebra. -/
theorem isIntegralHom_strictLocalizationMap_aux {g : S' ⟶ S} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S') {B : CommRingCat.{u}}
    {p : Spec B ⟶ S'} {ψ : (s ≫ g).strictLocalization ⟶ B} (hψ : ψ.hom.IsIntegral)
    (hT : IsPullback p (Spec.map ψ) g (s ≫ g).fromSpecStrictLocalization) : IsIntegralHom (g.strictLocalizationMap s) := by
  -- the geometric point
  let ζ : Spec (.of Ω) ⟶ Spec B := hT.lift s (s ≫ g).toSpecStrictLocalization (toSpecStrictLocalization_fromSpecStrictLocalization _).symm
  have hζ₁ : ζ ≫ p = s := hT.lift_fst _ _ _
  have hζ₂ : ζ ≫ Spec.map ψ = (s ≫ g).toSpecStrictLocalization := hT.lift_snd _ _ _
  let ε : B ⟶ .of Ω := Spec.preimage ζ
  have hε : Spec.map ε = ζ := Spec.map_preimage ζ
  have hψε : ψ ≫ ε = (s ≫ g).strictLocalizationToField := by
    apply Spec.map_injective
    rw [Spec.map_comp, hε, hζ₂]
    rfl
  have : IsLocalHom (ψ ≫ ε).hom := by rw [hψε]; infer_instance
  obtain ⟨C, l, α, hC, hi, hαl, hlα, hlmono, hlift⟩ := exists_localRing_of_isIntegral ψ hψ ε
  have hαζ : Spec.map α ≫ Spec.map l = ζ := by rw [← Spec.map_comp, hlα, hε]
  let g₀ : Spec C ⟶ S' := Spec.map l ≫ p
  have hg₀ : Spec.map α ≫ g₀ = s := by rw [reassoc_of% hαζ, hζ₁]
  -- the map from the strict localization
  let c' : Spec s.strictLocalization ⟶ Spec B := hT.lift s.fromSpecStrictLocalization (g.strictLocalizationMap s)
    (strictLocalizationMap_fromSpecStrictLocalization s g).symm
  have hc'₁ : c' ≫ p = s.fromSpecStrictLocalization := hT.lift_fst _ _ _
  have hc'₂ : c' ≫ Spec.map ψ = g.strictLocalizationMap s := hT.lift_snd _ _ _
  have hc'ζ : s.toSpecStrictLocalization ≫ c' = ζ := by
    apply hT.hom_ext
    · rw [Category.assoc, hc'₁, toSpecStrictLocalization_fromSpecStrictLocalization, hζ₁]
    · rw [Category.assoc, hc'₂, toSpecStrictLocalization_strictLocalizationMap, hζ₂]
  obtain ⟨δ, hlδ⟩ := hlift s.strictLocalization (Spec.preimage c') s.strictLocalizationToField (by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hε]
    exact hc'ζ)
  have hδc : Spec.map δ ≫ Spec.map l = c' := by rw [← Spec.map_comp, hlδ, Spec.map_preimage]
  have hδ : IsIso (Spec.map δ) := by
    refine s.isIso_of_strictLocalization α g₀ hg₀ (Spec.map δ) ?_ ?_ fun θ hθ₁ hθ₂ ↦ ?_
    · rw [reassoc_of% hδc, hc'₁]
    · rw [← cancel_mono (Spec.map l), Category.assoc, hδc, hc'ζ, hαζ]
    · rw [← cancel_mono (Spec.map l)]
      apply hT.hom_ext
      · rw [Category.assoc, Category.assoc, Category.id_comp]
        exact hθ₁
      · have e₁ : Spec.map α ≫ Spec.map l ≫ Spec.map ψ ≫ (s ≫ g).fromSpecStrictLocalization = s ≫ g := by
          rw [reassoc_of% hαζ, reassoc_of% hζ₂, toSpecStrictLocalization_fromSpecStrictLocalization]
        refine ((s ≫ g).existsUnique_lift_strictLocalization α (Spec.map l ≫ Spec.map ψ ≫ (s ≫ g).fromSpecStrictLocalization) e₁
          ((s ≫ g).strictLocalizationToField_mem_range_of_isSepClosed α _ e₁)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
        · have hθ' : θ ≫ Spec.map l ≫ p = Spec.map l ≫ p := hθ₁
          simp only [Category.assoc]
          rw [← hT.w, reassoc_of% hθ']
        · rw [Category.assoc, reassoc_of% hθ₂, reassoc_of% hαζ, hζ₂]
        · rw [Category.id_comp, Category.assoc]
        · rw [Category.id_comp, reassoc_of% hαζ, hζ₂]
  have hfin : g.strictLocalizationMap s = Spec.map δ ≫ Spec.map (ψ ≫ l) := by
    rw [Spec.map_comp, reassoc_of% hδc, hc'₂]
  have : IsIntegralHom (Spec.map (ψ ≫ l)) := (IsIntegralHom.SpecMap_iff).mpr hi
  rw [hfin]
  infer_instance

/-- For an integral morphism `g : S' ⟶ S`, the maps between strict localizations are integral (EGA IV 18.8.10). -/
theorem isLocallyIntegral_of_isIntegralHom (g : S' ⟶ S) [IsIntegralHom g] : g.IsLocallyIntegral := by
  intro Ω _ _ s
  let Z := pullback g (s ≫ g).fromSpecStrictLocalization
  have : IsAffine Z := isAffine_of_isAffineHom (pullback.snd g (s ≫ g).fromSpecStrictLocalization)
  let e : Spec Γ(Z, ⊤) ≅ Z := Z.isoSpec.symm
  have hT : IsPullback (e.hom ≫ pullback.fst g (s ≫ g).fromSpecStrictLocalization) (e.hom ≫ pullback.snd g (s ≫ g).fromSpecStrictLocalization) g
      (s ≫ g).fromSpecStrictLocalization :=
    IsPullback.of_iso (IsPullback.of_hasPullback g (s ≫ g).fromSpecStrictLocalization) e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  let q : Spec Γ(Z, ⊤) ⟶ Spec (s ≫ g).strictLocalization := e.hom ≫ pullback.snd g (s ≫ g).fromSpecStrictLocalization
  have hq : Spec.map (Spec.preimage q) = q := Spec.map_preimage q
  have hi : IsIntegralHom (Spec.map (Spec.preimage q)) := by
    rw [hq]
    infer_instance
  exact isIntegralHom_strictLocalizationMap_aux s ((IsIntegralHom.SpecMap_iff).mp hi) (by rw [hq]; exact hT)

end Integral

end AlgebraicGeometry.Scheme.Hom
