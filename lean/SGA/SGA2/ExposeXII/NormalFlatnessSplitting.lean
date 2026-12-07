/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.NormalFlatnessDepth
import StacksFrontier.AlgebraicGeometry.Algebraization.CompletedStalkFreeOfFiniteLocallyFreeAdic
import StacksFrontier.AlgebraicGeometry.Algebraization.StalkOfIdealOnOpen
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.RegularSequenceCanonicalExtension
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.OpenStalkNonzerodivisor

/-!
# SGA 2, Exposé XII, 4.5: the layers of a formal vector bundle along a normally flat ideal

Let `A` be a noetherian local ring, normally flat along the proper ideal `J`, and let
`F̂ = (F_n)` be a locally free coherent module on the formal completion of an open `U ⊆ Spec A`
along `V(J)`. Then `Jⁿ⁺¹ F_{n+1}` is a direct sum of copies of `F_0`, the copies being
multiplication by elements of `Jⁿ⁺¹` that form a basis of `Jⁿ⁺¹/Jⁿ⁺²` over `A/J`
(`exists_isIso_idealPowerDesc_of_isNormallyFlat`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization

section Algebra

/-- Elements of `Jⁿ` whose classes form a basis of `Jⁿ/Jⁿ⁺¹` over `A/J`, for `A` local noetherian
and normally flat along `J`. -/
theorem exists_basis_lift (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (J : Ideal A) (hJ : J ≠ ⊤) (hflat : IsNormallyFlat A J) (n : ℕ) :
    ∃ (k : ℕ) (a : Fin k → A), (∀ i, a i ∈ J ^ n) ∧
      J ^ n = Ideal.span (Set.range a) ⊔ J ^ (n + 1) ∧
      ∀ c : Fin k → A, ∑ i, a i * c i ∈ J ^ (n + 1) → ∀ i, c i ∈ J := by
  have hnt : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : Module.Flat (A ⧸ J) (grPiece A J n) := hflat n
  have : Module.Finite (A ⧸ J) (grPiece A J n) := Module.Finite.of_restrictScalars_finite A _ _
  have : Module.Free (A ⧸ J) (grPiece A J n) := Module.free_of_flat_of_isLocalRing
  let b := (Module.Free.chooseBasis (A ⧸ J) (grPiece A J n)).reindex (Fintype.equivFin _)
  choose a ha using fun i ↦ Submodule.Quotient.mk_surjective _ (b i)
  have hcomb : ∀ c : _ → A, (Submodule.Quotient.mk (∑ i, c i • a i) : grPiece A J n) =
      ∑ i, Ideal.Quotient.mk J (c i) • b i := fun c ↦ by
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Submodule.mkQ_apply, ha]
    rfl
  refine ⟨_, fun i ↦ (a i : A), fun i ↦ (a i).2, le_antisymm (fun x hx ↦ ?_) ?_, fun c hc ↦ ?_⟩
  · choose c hc using fun i ↦ Ideal.Quotient.mk_surjective
      (b.repr (Submodule.Quotient.mk ⟨x, hx⟩) i)
    have h0 : (Submodule.Quotient.mk (⟨x, hx⟩ - ∑ i, c i • a i) : grPiece A J n) = 0 := by
      rw [Submodule.Quotient.mk_sub, hcomb, sub_eq_zero]
      simp only [hc]
      exact (b.sum_repr _).symm
    rw [mk_grPiece_eq_zero_iff] at h0
    refine Submodule.mem_sup.2 ⟨∑ i, c i * (a i : A), Submodule.sum_mem _ fun i _ ↦
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩), _, h0, ?_⟩
    simp
  · refine sup_le (Ideal.span_le.2 ?_) (Ideal.pow_le_pow_right n.le_succ)
    rintro _ ⟨i, rfl⟩
    exact (a i).2
  · have h0 : (Submodule.Quotient.mk (∑ i, c i • a i) : grPiece A J n) = 0 := by
      rw [mk_grPiece_eq_zero_iff]
      convert hc using 1
      simp [mul_comm]
    rw [hcomb] at h0
    intro i
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 i)

/-- Let `A → R` be flat and `M` a flat `R`-module. If the classes of the `a i ∈ Jⁿ` are linearly
independent over `A/J` in `Jⁿ/Jⁿ⁺¹`, then `∑ a i • z i ∈ Jⁿ⁺¹M` implies that the `z i` are in
`JM`. -/
theorem mem_of_sum_smul_mem {A R M : Type*} [CommRing A] [CommRing R] [AddCommGroup M] [Module R M]
    (φ : A →+* R) (hφ : φ.Flat) [Module.Flat R M] (J : Ideal A) (n : ℕ) {k : ℕ} (a : Fin k → A)
    (ha : ∀ c : Fin k → A, ∑ i, a i * c i ∈ J ^ (n + 1) → ∀ i, c i ∈ J) (z : Fin k → M)
    (K : Ideal R) (hK : K = J.map φ) (hz : ∑ i, φ (a i) • z i ∈ K ^ (n + 1) • (⊤ : Submodule R M))
    (i : Fin k) : z i ∈ K • (⊤ : Submodule R M) := by
  subst hK
  let : Algebra A R := φ.toAlgebra
  let : Module A M := Module.compHom M φ
  have : IsScalarTower A R M := ⟨fun x y w ↦ mul_smul (φ x) y w⟩
  have : Module.Flat A R := hφ
  have : Module.Flat A M := Module.Flat.trans A R M
  -- an element of `J^m M` is a combination of elements of `M` with coefficients in `J^m`
  have hJM : ∀ m, ∀ x ∈ J.map φ ^ m • (⊤ : Submodule R M), ∃ (s : ℕ) (b : Fin s → A)
      (w : Fin s → M), (∀ j, b j ∈ J ^ m) ∧ x = ∑ j, b j • w j := by
    intro m x hx
    rw [← Ideal.map_pow] at hx
    have hadd : ∀ x y : M, (∃ (s : ℕ) (b : Fin s → A) (w : Fin s → M), (∀ j, b j ∈ J ^ m) ∧
        x = ∑ j, b j • w j) → (∃ (s : ℕ) (b : Fin s → A) (w : Fin s → M), (∀ j, b j ∈ J ^ m) ∧
        y = ∑ j, b j • w j) → ∃ (s : ℕ) (b : Fin s → A) (w : Fin s → M), (∀ j, b j ∈ J ^ m) ∧
        x + y = ∑ j, b j • w j := by
      rintro _ _ ⟨s, b, v, hb, rfl⟩ ⟨s', b', v', hb', rfl⟩
      refine ⟨s + s', Fin.append b b', Fin.append v v', fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
        · rw [Fin.append_left]; exact hb j
        · rw [Fin.append_right]; exact hb' j
      · rw [Fin.sum_univ_add]
        simp
    refine Submodule.smul_induction_on hx (fun r hr w _ ↦ ?_) hadd
    refine Submodule.span_induction (p := fun r _ ↦ ∀ w : M, ∃ (s : ℕ) (b : Fin s → A)
      (v : Fin s → M), (∀ j, b j ∈ J ^ m) ∧ r • w = ∑ j, b j • v j) ?_ ?_ ?_ ?_ hr w
    · rintro _ ⟨b, hb, rfl⟩ w
      exact ⟨1, fun _ ↦ b, fun _ ↦ w, fun _ ↦ hb, by simp; rfl⟩
    · exact fun w ↦ ⟨0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
    · intro r r' _ _ h h' w
      rw [add_smul]
      exact hadd _ _ (h w) (h' w)
    · intro r r' _ h w
      obtain ⟨s, b, v, hb, h⟩ := h (r • w)
      refine ⟨s, b, v, hb, ?_⟩
      rw [← h, smul_smul, smul_eq_mul, mul_comm]
  obtain ⟨s, b, w, hb, hzb⟩ := hJM _ _ hz
  -- the relation `∑ a i • z i - ∑ b j • w j = 0` is trivial
  have hrel : ∑ t, Fin.append a (fun j ↦ - b j) t • Fin.append z w t = 0 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
    rw [← hzb]
    exact add_neg_cancel _
  obtain ⟨κ, c, y, hy, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have hci : ∀ l, c (Fin.castAdd s i) l ∈ J := by
    intro l
    refine ha (fun i ↦ c (Fin.castAdd s i) l) ?_ i
    have h1 := hc l
    rw [Fin.sum_univ_add] at h1
    simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib] at h1
    rw [← sub_eq_add_neg, sub_eq_zero] at h1
    rw [h1]
    exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (hb j)
  have hzi : z i = ∑ l, c (Fin.castAdd s i) l • y l := by
    rw [← hy (Fin.castAdd s i), Fin.append_left]
  rw [hzi]
  exact Submodule.sum_mem _ fun l _ ↦
    Submodule.smul_mem_smul (Ideal.mem_map_of_mem φ (hci l)) trivial

/-- An element of `(b₁, …, b_k) M` is a combination `∑ b i • z i`. -/
theorem exists_eq_sum_of_mem_span_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} (b : Fin k → R) (x : M) (hx : x ∈ Ideal.span (Set.range b) • (⊤ : Submodule R M)) :
    ∃ z : Fin k → M, x = ∑ i, b i • z i := by
  refine Submodule.smul_induction_on hx (fun r hr w _ ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
    exact ⟨fun i ↦ c i • w, by simp [Finset.sum_smul, mul_smul, smul_comm (b _)]⟩
  · rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
    exact ⟨z + z', by simp [Finset.sum_add_distrib]⟩

/-- If `Jⁿ = (a₁, …, a_k) + Jⁿ⁺¹`, every element of `JⁿM` is a combination `∑ a i • z i` modulo
`Jⁿ⁺¹M`. -/
theorem exists_sub_sum_mem {A R M : Type*} [CommRing A] [CommRing R] [AddCommGroup M] [Module R M]
    (φ : A →+* R) (J : Ideal A) (n : ℕ) {k : ℕ} (a : Fin k → A)
    (ha : J ^ n = Ideal.span (Set.range a) ⊔ J ^ (n + 1)) (K : Ideal R) (hK : K = J.map φ) (u : M)
    (hu : u ∈ K ^ n • (⊤ : Submodule R M)) :
    ∃ z : Fin k → M, u - ∑ i, φ (a i) • z i ∈ K ^ (n + 1) • (⊤ : Submodule R M) := by
  subst hK
  rw [← Ideal.map_pow, ha, Ideal.map_sup, Submodule.sup_smul, Ideal.map_span,
    ← Set.range_comp] at hu
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨z, rfl⟩ := exists_eq_sum_of_mem_span_smul_top _ u₁ hu₁
  refine ⟨z, ?_⟩
  simp only [Function.comp_apply, add_sub_cancel_left]
  rwa [← Ideal.map_pow]

end Algebra

section Sheaf

variable (S : AlgebraizationSituation.{u}) [IsLocalRing S.A]
  (F : Stacks.Coherent.CoherentAdicSystems (idealOnOpen S))

omit [IsLocalRing S.A] in
/-- The local ring of `U` at `y` is flat over `A`. -/
theorem flat_baseToPointStalk (y : S.U.toScheme) : (baseToPointStalk S y).Flat := by
  have h : baseToPointStalk S y = (pointStalkRingEquiv S y).symm.toRingHom.comp
      (algebraMap S.A (Localization.AtPrime (underlyingPrime S y).asIdeal)) := by
    ext a
    refine (pointStalkRingEquiv S y).injective ?_
    rw [pointStalkRingEquiv_baseToPointStalk_apply]
    simp
  rw [h]
  refine RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective (pointStalkRingEquiv S y).symm.bijective)
  exact RingHom.flat_algebraMap_iff.2 inferInstance

/-- **XII.4.5, the layers**: let `A` be a noetherian local ring, normally flat along the proper
ideal `J = S.I`, and `F̂ = (F_n)` a locally free coherent module on the formal completion of
`U = S.U` along `V(J)`. Then `Jⁿ⁺¹ F_{n+1}` is a direct sum of copies of `F_0`, by multiplication by
elements of `Jⁿ⁺¹`. -/
theorem exists_isIso_idealPowerDesc_of_isNormallyFlat (hJ : S.I ≠ ⊤)
    (hflat : IsNormallyFlat S.A S.I) (hF : IsFiniteLocallyFreeAdic _ F) (n : ℕ)
    (e : idealPowerQuotient (idealOnOpen S) 1 (F.obj.obj (op (n + 1))) ≅ F.obj.obj (op 0))
    (he : cokernel.π (C := S.U.toScheme.Modules)
        (idealPowerMultiple (idealOnOpen S) 1 (F.obj.obj (op (n + 1)))).ι ≫ e.hom =
      F.obj.map (homOfLE (Nat.zero_le (n + 1))).op) :
    ∃ (k : ℕ) (a : Fin k → S.A) (_ : ∀ i, a i ∈ S.I ^ (n + 1))
      (hb : ∀ i, RestrictMemIdealPow (idealOnOpen S) (n + 1) (scalarMap S (a i))),
      haveI := F.property.isQuasicoherent (n + 1)
      IsIso (idealPowerDesc (F.obj.obj (op (n + 1))) (n + 1)
        (F.property.idealPowerMultiple_eq_bot (n + 1)) hb e) := by
  have hqc : (F.obj.obj (op (n + 1))).IsQuasicoherent := F.property.isQuasicoherent (n + 1)
  have : IsLocallyNoetherian S.U.toScheme := isLocallyNoetherian_of_isOpenImmersion S.U.ι
  obtain ⟨k, a, ha, hspan, hind⟩ := exists_basis_lift S.A S.I hJ hflat (n + 1)
  refine ⟨k, a, ha, fun i ↦ restrictMemIdealPow_scalarMap S (n + 1) (ha i), ?_⟩
  refine AlgebraicGeometry.isIso_of_forall_modulesStalk _ fun y ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have hstalk : IdealSheafData.stalk (idealOnOpen S) y = S.I.map (baseToPointStalk S y) :=
    stalk_idealOnOpen_eq_map S y
  refine bijective_stalk_idealPowerDesc_of_completedStalk S F n a _ _ e he y ?_ ?_
  · intro hy z hz i
    have hfree : Module.Free (completedLocalRing (idealOnOpen S) y)
        (completedStalk (idealOnOpen S) F y) :=
      free_completedStalk_of_isFiniteLocallyFreeAdic _ F hF hy
    have hflat1 : Module.Flat (S.U.toScheme.presheaf.stalk y)
        (completedLocalRing (idealOnOpen S) y) := inferInstance
    have : Module.Flat (S.U.toScheme.presheaf.stalk y) (completedStalk (idealOnOpen S) F y) :=
      Module.Flat.trans _ (completedLocalRing (idealOnOpen S) y) _
    simp only [germOfBase_eq_baseToPointStalk] at hz
    exact mem_of_sum_smul_mem (baseToPointStalk S y) (flat_baseToPointStalk S y) S.I (n + 1) a hind
      z _ hstalk hz i
  · intro hy u hu
    simp only [germOfBase_eq_baseToPointStalk]
    exact exists_sub_sum_mem (baseToPointStalk S y) S.I (n + 1) a hspan _ hstalk u hu

end Sheaf

end SGA.SGA2.ExposeXII
