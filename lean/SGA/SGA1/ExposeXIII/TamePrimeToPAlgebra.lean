/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.GroupTheory.PGroup
import SGA.SGA1.ExposeV.FiniteEtaleAlgebra
import SGA.SGA1.ExposeXIII.TameRamification

/-!
# SGA 1, Exposé XIII, 2.3 b): the algebra

Let `R` be a discrete valuation ring with fraction field `K` and residue characteristic `p`.

* `IsTameAlgebra.comp_eq_of_mem_wildInertia`, `isTameAlgebra_of_forall_wildInertia`: let `E/K` be a finite
  Galois extension. An étale `K`-algebra which splits over `E` is tamely ramified if and only if the wild
  inertia groups of `E` fix its `E`-valued points.
* `isTameAlgebra_of_transitive`: let `L` and `M` be étale `K`-algebras. Suppose that the points of `L` act
  transitively on the points of `M`, that `L` is tamely ramified and that the number of points of `M` is
  prime to `p`. Then `M` is tamely ramified. Indeed a wild inertia group is a `p`-group, so it has a fixed
  point among those of `M`. It fixes the points of `L`, hence all points of `M`.
* `exists_isGalois_splitting`: a finite Galois extension over which finitely many étale algebras split.
-/

universe u

open IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section WildInertia

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {E : Type u} [Field E] [Algebra K E] [Algebra R E]
  [IsScalarTower R K E] [FiniteDimensional K E] [IsGalois K E]

/-- The wild inertia groups of `E` fix the `E`-valued points of a tamely ramified algebra. -/
theorem IsTameAlgebra.comp_eq_of_mem_wildInertia {L : Type u} [CommRing L] [Algebra K L]
    [Algebra.Etale K L] [Algebra R L] [IsScalarTower R K L] (hL : IsTameAlgebra R (K := K) L)
    (P : Ideal (integralClosure R E)) [P.IsPrime] [P.LiesOver (maximalIdeal R)] {w : Gal(E/K)}
    (hw : w ∈ Ideal.wildInertia Gal(E/K) P) (t : L →ₐ[K] E) : (w : E →ₐ[K] E).comp t = t := by
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have hm := isMaximal_ker_of_finite K t
  let := Ideal.Quotient.field (RingHom.ker t)
  let j : L ⧸ RingHom.ker t →ₐ[K] E := Ideal.kerLiftAlg t
  let _ : Algebra (L ⧸ RingHom.ker t) E := j.toRingHom.toAlgebra
  have : IsScalarTower K (L ⧸ RingHom.ker t) E := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have : IsScalarTower R (L ⧸ RingHom.ker t) E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R K E, IsScalarTower.algebraMap_apply R K (L ⧸ RingHom.ker t)]
    exact (j.commutes _).symm
  have : Algebra.FormallyUnramified K (L ⧸ RingHom.ker t) := Algebra.FormallyUnramified.comp K L _
  have : Algebra.IsSeparable K (L ⧸ RingHom.ker t) := Algebra.FormallyUnramified.isSeparable K _
  have h := (isTameExtension_iff_forall_wildInertia_le_of_isGalois R (K := K) (L ⧸ RingHom.ker t) E).mp
    (hL _ hm) P inferInstance inferInstance hw
  ext x
  exact (mem_fixingSubgroup_iff _).mp h (t x) ⟨Ideal.Quotient.mk _ x, Ideal.kerLiftAlg_mk t x⟩

/-- An étale `K`-algebra whose factors embed in `E` is tamely ramified if the wild inertia groups of `E`
fix its `E`-valued points. -/
theorem isTameAlgebra_of_forall_wildInertia {M : Type u} [CommRing M] [Algebra K M]
    [Algebra.Etale K M] [Algebra R M] [IsScalarTower R K M]
    (hM : ∀ m : Ideal M, m.IsMaximal → ∃ t : M →ₐ[K] E, RingHom.ker t = m)
    (h : ∀ (P : Ideal (integralClosure R E)) [P.IsPrime] [P.LiesOver (maximalIdeal R)],
      ∀ w ∈ Ideal.wildInertia Gal(E/K) P, ∀ t : M →ₐ[K] E, (w : E →ₐ[K] E).comp t = t) :
    IsTameAlgebra R (K := K) M := by
  intro m hm
  have hfin : Module.Finite K M := Algebra.FormallyUnramified.finite_of_free K M
  obtain ⟨t, rfl⟩ := hM m hm
  have : Module.Finite K (M ⧸ RingHom.ker t) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (RingHom.ker t)).toLinearMap
      Ideal.Quotient.mk_surjective
  let := Ideal.Quotient.field (RingHom.ker t)
  let j : M ⧸ RingHom.ker t →ₐ[K] E := Ideal.kerLiftAlg t
  let _ : Algebra (M ⧸ RingHom.ker t) E := j.toRingHom.toAlgebra
  have : IsScalarTower K (M ⧸ RingHom.ker t) E := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have : IsScalarTower R (M ⧸ RingHom.ker t) E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R K E, IsScalarTower.algebraMap_apply R K (M ⧸ RingHom.ker t)]
    exact (j.commutes _).symm
  have : Algebra.FormallyUnramified K (M ⧸ RingHom.ker t) := Algebra.FormallyUnramified.comp K M _
  have : Algebra.IsSeparable K (M ⧸ RingHom.ker t) := Algebra.FormallyUnramified.isSeparable K _
  refine (isTameExtension_iff_forall_wildInertia_le_of_isGalois R (K := K) (M ⧸ RingHom.ker t) E).mpr
    fun P _ _ w hw ↦ (mem_fixingSubgroup_iff _).mpr ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h₁ : algebraMap (M ⧸ RingHom.ker t) E (Ideal.Quotient.mk _ x) = t x := Ideal.kerLiftAlg_mk t x
  rw [h₁]
  exact DFunLike.congr_fun (h P w hw t) x

/-- If the `E`-valued points of the tamely ramified algebra `L` act transitively on those of `M`,
compatibly with `Gal(E/K)`, and the number of points of `M` is prime to the residue characteristic, then
`M` is tamely ramified. -/
theorem isTameAlgebra_of_transitive {L M : Type u} [CommRing L] [Algebra K L] [Algebra.Etale K L]
    [Algebra R L] [IsScalarTower R K L] [CommRing M] [Algebra K M] [Algebra.Etale K M] [Algebra R M]
    [IsScalarTower R K M] (hL : IsTameAlgebra R (K := K) L)
    (hM : ∀ m : Ideal M, m.IsMaximal → ∃ t : M →ₐ[K] E, RingHom.ker t = m)
    (hcard : ¬ ringChar (ResidueField R) ∣ Nat.card (M →ₐ[K] E))
    (act : (L →ₐ[K] E) → (M →ₐ[K] E) → (M →ₐ[K] E))
    (hact : ∀ (w : Gal(E/K)) t x, (w : E →ₐ[K] E).comp (act t x) =
      act ((w : E →ₐ[K] E).comp t) ((w : E →ₐ[K] E).comp x))
    (htr : ∀ x y, ∃ t, act t x = y) : IsTameAlgebra R (K := K) M := by
  have : Module.Finite K M := Algebra.FormallyUnramified.finite_of_free K M
  by_cases h0 : ringChar (ResidueField R) = 0
  · exact isTameAlgebra_of_ringChar_eq_zero R h0 M
  refine isTameAlgebra_of_forall_wildInertia hM fun P _ _ w hw t ↦ ?_
  have := integralClosure.isDedekindDomain' R K E
  have := integralClosure.isGaloisGroup R K E
  have : FaithfulSMul Gal(E/K) (integralClosure R E) := IsGaloisGroup.faithful R
  obtain ⟨_, hπ⟩ :=
    Ideal.exists_isLocalUniformizer_of_ne_bot P (ne_bot_of_liesOver_maximalIdeal R (K := K) E P)
  have hchar (n : ℕ) : (n : integralClosure R E ⧸ P) = 0 ↔ (n : ResidueField R) = 0 := by
    rw [natCast_residueField_eq_zero_iff, ← not_ne_iff, ← not_ne_iff (b := (0 : _)),
      Ideal.natCast_residueField_ne_zero_iff (maximalIdeal R) P]
  have hp : (ringChar (ResidueField R)).Prime :=
    (CharP.char_is_prime_or_zero (ResidueField R) _).resolve_right h0
  have hexp : ringExpChar (integralClosure R E ⧸ P) = ringChar (ResidueField R) := by
    have : CharP (integralClosure R E ⧸ P) (ringChar (ResidueField R)) :=
      ⟨fun n ↦ (hchar n).trans (CharP.cast_eq_zero_iff _ _ n)⟩
    rw [ringExpChar, ringChar.eq (integralClosure R E ⧸ P) (ringChar _)]
    exact max_eq_left hp.one_le
  have hW : IsPGroup (ringChar (ResidueField R)) (Ideal.wildInertia Gal(E/K) P) :=
    hexp ▸ Ideal.isPGroup_wildInertia hπ
  -- the action on the points of `M`
  let _ : MulAction (Ideal.wildInertia Gal(E/K) P) (M →ₐ[K] E) :=
    { smul := fun w t ↦ ((w : Gal(E/K)) : E →ₐ[K] E).comp t
      one_smul := fun t ↦ AlgHom.ext fun x ↦ rfl
      mul_smul := fun v w t ↦ AlgHom.ext fun x ↦ rfl }
  have : Fact (ringChar (ResidueField R)).Prime := ⟨hp⟩
  have : Finite (M →ₐ[K] E) := Nat.finite_of_card_ne_zero fun h ↦ hcard (h ▸ dvd_zero _)
  obtain ⟨x, hx⟩ := hW.nonempty_fixed_point_of_prime_not_dvd_card (M →ₐ[K] E) hcard
  obtain ⟨g, rfl⟩ := htr x t
  have hxw : (w : E →ₐ[K] E).comp x = x := hx ⟨w, hw⟩
  rw [hact, hxw, hL.comp_eq_of_mem_wildInertia P hw]

end WildInertia

section Splitting

variable {K : Type u} [Field K]

lemma finite_algHom_of_etale (L Ω : Type u) [CommRing L] [Algebra K L] [Algebra.Etale K L] [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] : Finite (L →ₐ[K] Ω) := by
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  let e₁ := Algebra.TensorProduct.liftEquivRight K Ω L Ω
  let e₂ := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum Ω (Ω ⊗[K] L)
  have : IsArtinianRing (Ω ⊗[K] L) := IsArtinianRing.of_finite Ω _
  exact Finite.of_equiv _ (e₁.trans e₂).symm

lemma card_algHom_eq_finrank_of_isSepClosed (L Ω : Type u) [CommRing L] [Algebra K L]
    [Algebra.Etale K L] [Field Ω] [IsSepClosed Ω] [Algebra K Ω] :
    Nat.card (L →ₐ[K] Ω) = Module.finrank K L := by
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  rw [ExposeV.card_algHom_eq_rankAtStalk, Module.rankAtStalk_eq_finrank_of_free]
  rfl

/-- If `E ⊆ Ω` contains the values at generators of `L` of all maps `L → Ω`, all these maps land in `E`. -/
lemma bijective_comp_val {Ω : Type u} [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω) {L : Type u}
    [CommRing L] [Algebra K L] {s : Set L} (hs : Algebra.adjoin K s = ⊤)
    (h : ∀ (t : L →ₐ[K] Ω), ∀ a ∈ s, t a ∈ E) :
    Function.Bijective fun t : L →ₐ[K] E ↦ E.val.comp t := by
  refine ⟨fun t t' htt' ↦ AlgHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun htt' x), fun t ↦ ?_⟩
  have hr (x : L) : t x ∈ E := by
    have hx : x ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact h t x hx
    | algebraMap r => rw [AlgHom.commutes]; exact E.algebraMap_mem r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  exact ⟨t.codRestrict E.toSubalgebra hr, AlgHom.ext fun x ↦ rfl⟩

/-- Two étale algebras over a field `K` have all their points in a finite Galois extension of `K`. -/
theorem exists_isGalois_splitting (L M : Type u) [CommRing L] [Algebra K L] [Algebra.Etale K L]
    [CommRing M] [Algebra K M] [Algebra.Etale K M] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E),
      Nat.card (L →ₐ[K] E) = Module.finrank K L ∧ Nat.card (M →ₐ[K] E) = Module.finrank K M ∧
      ∀ m : Ideal M, m.IsMaximal → ∃ t : M →ₐ[K] E, RingHom.ker t = m := by
  let Ω := SeparableClosure K
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have : Module.Finite K M := Algebra.FormallyUnramified.finite_of_free K M
  have := finite_algHom_of_etale (K := K) L Ω
  have := finite_algHom_of_etale (K := K) M Ω
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType K L).out
  obtain ⟨s', hs'⟩ := (inferInstance : Algebra.FiniteType K M).out
  let T₁ : Set Ω := Set.range fun y : (L →ₐ[K] Ω) × s ↦ y.1 y.2.1
  let T₂ : Set Ω := Set.range fun y : (M →ₐ[K] Ω) × s' ↦ y.1 y.2.1
  have hT₁ : Finite T₁ := Set.finite_range _
  have hT₂ : Finite T₂ := Set.finite_range _
  let E : IntermediateField K Ω := IntermediateField.adjoin K (T₁ ∪ T₂)
  have hfd : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  have hnormal : Normal K E := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨⟨t, a⟩, rfl⟩ | ⟨⟨t, a⟩, rfl⟩, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨σ.comp t, a⟩, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨σ.comp t, a⟩, rfl⟩)
  have hsep : Algebra.IsSeparable K E := inferInstance
  have hgal : IsGalois K E := { to_isSeparable := hsep, to_normal := hnormal }
  have hL := bijective_comp_val E hs fun t a ha ↦
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨t, ⟨a, ha⟩⟩, rfl⟩)
  have hM := bijective_comp_val E hs' fun t a ha ↦
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨t, ⟨a, ha⟩⟩, rfl⟩)
  refine ⟨E, inferInstance, inferInstance, hfd, hgal,
    (Nat.card_congr (Equiv.ofBijective _ hL)).trans (card_algHom_eq_finrank_of_isSepClosed L Ω),
    (Nat.card_congr (Equiv.ofBijective _ hM)).trans (card_algHom_eq_finrank_of_isSepClosed M Ω),
    fun m hm ↦ ?_⟩
  let := Ideal.Quotient.field m
  have : Algebra.FormallyUnramified K (M ⧸ m) := Algebra.FormallyUnramified.comp K M _
  have : Algebra.IsSeparable K (M ⧸ m) := Algebra.FormallyUnramified.isSeparable K _
  let j : M ⧸ m →ₐ[K] Ω := IsSepClosed.lift
  obtain ⟨t, ht⟩ := hM.2 (j.comp (Ideal.Quotient.mkₐ K m))
  refine ⟨t, ?_⟩
  ext x
  have h₁ : ((t x : E) : Ω) = j (Ideal.Quotient.mk m x) := DFunLike.congr_fun ht x
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero j, ← h₁, ZeroMemClass.coe_eq_zero]

end Splitting

end SGA.SGA1.ExposeXIII
