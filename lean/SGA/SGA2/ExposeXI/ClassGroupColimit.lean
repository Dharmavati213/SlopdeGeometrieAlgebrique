/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Factorial
import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.NormalWeilDivisorInvertible

/-!
# SGA 2, Exposé XI, 3.7.1: the divisor class group as a limit of Picard groups

Let `X` be a noetherian normal integral scheme and `(U_i)` a decreasing filtered family of opens
whose complements have codimension `≥ 2`, such that `𝒪_{X,x}` is factorial at the points `x` common
to all the `U_i`. Then `lim_i Pic(U_i) → Cl(X)` is an isomorphism (`classGroupColimitStatement`).

A class is that of a Weil divisor `D`. The ideal of a prime divisor is principal at every point with
a factorial local ring (`isPrincipal_stalk_idealSheaf`), so the open set where the ideals of `D⁺`
and `D⁻` are invertible contains all the points common to the `U_i`. Its complement is closed, with
finitely many generic points, so one `U_i` is contained in this open set
(`exists_le_of_forall_mem`); and there `D` comes from an invertible module.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing

namespace SGA.SGA2.ExposeXI

attribute [local instance] schemePicardGroupAddCommGroup

section Topology

/-- In a noetherian sober space, an open set containing the intersection of a decreasing filtered
family of opens contains one of them. -/
theorem exists_le_of_forall_mem {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    {ι : Type*} [Nonempty ι] (U : ι → Opens X) (hU : Directed (· ≥ ·) U) (V : Opens X)
    (h : ∀ x, (∀ i, x ∈ U i) → x ∈ V) : ∃ i, U i ≤ V := by
  obtain ⟨S, hS, hirr, hSV⟩ := NoetherianSpace.exists_finite_set_closeds_irreducible V.compl
  have key : ∀ T : Set (Closeds X), T.Finite → T ⊆ S →
      ∃ i, ∀ t ∈ T, Disjoint (t : Set X) (U i) := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty => exact fun _ ↦ ⟨Classical.arbitrary ι, fun t ht ↦ absurd ht (Set.notMem_empty t)⟩
    | @insert t T _ _ ih =>
      intro hTS
      obtain ⟨i, hi⟩ := ih ((Set.subset_insert t T).trans hTS)
      have htS : t ∈ S := hTS (Set.mem_insert t T)
      obtain ⟨ξ, hξ⟩ := QuasiSober.sober (hirr t htS) t.isClosed
      have hξV : ξ ∉ V := by
        have h1 : t ≤ V.compl := hSV ▸ le_sSup htS
        exact h1 hξ.mem
      obtain ⟨j, hj⟩ : ∃ j, ξ ∉ U j := by
        by_contra hcon
        push Not at hcon
        exact hξV (h ξ hcon)
      obtain ⟨k, hki, hkj⟩ := hU i j
      refine ⟨k, fun s hs ↦ ?_⟩
      rcases Set.mem_insert_iff.1 hs with rfl | hs
      · rw [Set.disjoint_left]
        intro y hy hyk
        have hspec : ξ ⤳ y := hξ.specializes hy
        exact hj (hkj (hspec.mem_open (U k).isOpen hyk))
      · exact (hi s hs).mono_right hki
  obtain ⟨i, hi⟩ := key S hS subset_rfl
  refine ⟨i, fun x hx ↦ ?_⟩
  by_contra hxV
  let C : Closeds X := ⟨⋃ t ∈ S, (t : Set X), hS.isClosed_biUnion fun t _ ↦ t.isClosed⟩
  have hC : V.compl ≤ C := by
    rw [hSV]
    exact sSup_le fun t ht y hy ↦ Set.mem_iUnion₂.2 ⟨t, ht, hy⟩
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hC (show x ∈ V.compl from hxV))
  exact Set.disjoint_left.1 (hi t ht) hxt hx

end Topology

section Principal

/-- Let `O` be a domain, `P` a prime and `O'` the localization of `O` at `P`. If `O'` is a discrete
valuation ring, `P` is the only nonzero prime contained in `P`. -/
theorem eq_of_le_of_isDiscreteValuationRing {O O' : Type*} [CommRing O] [IsDomain O] [CommRing O']
    [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
    [IsLocalization.AtPrime O' ((maximalIdeal O').under O)] (Q : Ideal O) [Q.IsPrime] (hQ0 : Q ≠ ⊥)
    (hQ : Q ≤ (maximalIdeal O').under O) : Q = (maximalIdeal O').under O := by
  have hdisj : Disjoint (((maximalIdeal O').under O).primeCompl : Set O) (Q : Set O) :=
    Set.disjoint_left.2 fun y hy hyQ ↦ hy (hQ hyQ)
  have hcomap : (Q.map (algebraMap O O')).comap (algebraMap O O') = Q :=
    IsLocalization.under_map_of_isPrime_disjoint ((maximalIdeal O').under O).primeCompl O'
      ‹Q.IsPrime› hdisj
  have hprime : (Q.map (algebraMap O O')).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint ((maximalIdeal O').under O).primeCompl O' Q ‹_› hdisj
  have hne : Q.map (algebraMap O O') ≠ ⊥ := by
    intro h
    have hinj : Function.Injective (algebraMap O O') :=
      IsLocalization.injective O'
        (Ideal.primeCompl_le_nonZeroDivisors ((maximalIdeal O').under O))
    rw [h, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj] at hcomap
    exact hQ0 hcomap.symm
  have hmax : Q.map (algebraMap O O') = maximalIdeal O' :=
    IsLocalRing.eq_maximalIdeal (hprime.isMaximal hne)
  rw [← hcomap, hmax]

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The ideal of a prime divisor is principal at every point with a factorial local ring. -/
theorem isPrincipal_stalk_idealSheaf (Z : PrimeDivisor X) (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    (IdealSheafData.stalk Z.idealSheaf x).IsPrincipal := by
  by_cases hx : x ∈ Z.idealSheaf.support
  swap
  · rw [IdealSheafData.stalk_eq_top_of_notMem_support _ hx]
    exact ⟨1, by simp⟩
  have := Z.integral
  obtain ⟨z, rfl⟩ : ∃ z, Z.idealSheaf.subschemeι z = x := by
    have h : x ∈ Set.range Z.idealSheaf.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hx
    exact h
  let η := Z.genericPoint
  let x := Z.idealSheaf.subschemeι z
  have hsp : η ⤳ x := by
    rw [specializes_iff_mem_closure, ← Z.support_eq_closure_genericPoint]
    exact hx
  let O := X.presheaf.stalk x
  let O' := X.presheaf.stalk η
  let : Algebra O O' := (X.presheaf.stalkSpecializes hsp).hom.toAlgebra
  let P : Ideal O := IdealSheafData.stalk Z.idealSheaf x
  have hdvr : IsDiscreteValuationRing O' :=
    Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk Z.coheight_genericPoint
  have hloc : IsLocalization.AtPrime O' ((maximalIdeal O').under O) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes hsp
  have hmap : P.map (algebraMap O O') = maximalIdeal O' :=
    (Stacks.Chow.idealStalk_eq_map_stalkSpecializes Z.idealSheaf hsp).symm.trans
      Z.stalk_idealSheaf_genericPoint
  have hP : P.IsPrime := by
    have h : RingHom.ker (Z.idealSheaf.subschemeι.stalkMap z).hom = P :=
      IdealSheafData.ker_stalkMap_subschemeι_eq_stalk Z.idealSheaf z
    rw [← h]
    exact RingHom.ker_isPrime _
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at hmap
    exact IsDiscreteValuationRing.not_a_field O' hmap.symm
  have hPle : P ≤ (maximalIdeal O').under O := Ideal.map_le_iff_le_comap.1 hmap.le
  obtain ⟨π, hπP, hπ⟩ := hP.exists_mem_prime_of_ne_bot hP0
  have hspan : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have h1 := eq_of_le_of_isDiscreteValuationRing P hP0 hPle
  have h2 := eq_of_le_of_isDiscreteValuationRing (Ideal.span {π})
    (fun h ↦ hπ.ne_zero (Ideal.span_singleton_eq_bot.1 h))
    (((Ideal.span_singleton_le_iff_mem P).2 hπP).trans hPle)
  exact ⟨π, h1.trans h2.symm⟩

/-- The ideal of the positive part of a Weil divisor is principal at every point with a factorial
local ring. -/
theorem isPrincipal_stalk_positiveWeilIdeal (D : WeilDivisor X) (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    (IdealSheafData.stalk (positiveWeilIdeal D) x).IsPrincipal := by
  classical
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have h : IdealSheafData.stalk (positiveWeilIdeal D) x =
      ∏ Z ∈ (finite_primeDivisors_meeting_affine D ⟨W, hW⟩).toFinset,
        IdealSheafData.stalk Z.idealSheaf x ^ (D.val Z).toNat := by
    rw [IdealSheafData.stalk_eq_map_germ _ x ⟨W, hW⟩ hxW, positiveWeilIdeal_ideal]
    refine (map_prod (Ideal.mapHom (X.presheaf.germ W x hxW).hom) _ _).trans ?_
    refine Finset.prod_congr rfl fun Z _ ↦ ?_
    rw [IdealSheafData.stalk_eq_map_germ Z.idealSheaf x ⟨W, hW⟩ hxW, ← Ideal.map_pow]
    rfl
  rw [h]
  choose a ha using fun Z : PrimeDivisor X ↦ (isPrincipal_stalk_idealSheaf Z x).principal
  refine ⟨∏ Z ∈ (finite_primeDivisors_meeting_affine D ⟨W, hW⟩).toFinset, a Z ^ (D.val Z).toNat, ?_⟩
  change _ = Ideal.span _
  rw [← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl fun Z _ ↦ ?_
  rw [ha Z, ← Ideal.span_singleton_pow]

end Principal

section ClassGroup

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The class of the positive part of a Weil divisor comes from an invertible module on every open
`U` on which its ideal is invertible. -/
theorem exists_picardToWeilDivisorClassGroup_eq (U : X.Opens) [Nonempty U]
    (hU : ∀ x : X, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (D : WeilDivisor X) (hD : U ≤ weilDivisorInvertibleOpen D) :
    ∃ L, picardToWeilDivisorClassGroup U.toScheme L =
      (weilDivisorRestrictEquiv U hU (positiveWeilDivisor D) :
        weilDivisorClassGroup U.toScheme) := by
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have : IsDominant U.ι := isDominant_opensι (U := U)
  have h1 : Stacks.Divisors.IsEffectiveCartierDivisor ((positiveWeilIdeal D).comap U.ι) :=
    isEffectiveCartierDivisor_comap_positiveWeilIdeal D U hD
  let L := Stacks.Divisors.modulesInvertibleSheaf ((positiveWeilIdeal D).comap U.ι)
  have hL : Stacks.SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property L := Stacks.Divisors.isTensorInvertible_invertibleSheaf _
  refine ⟨Stacks.SheafOfModules.picardClass U.toScheme.sheaf.obj U.toScheme.ringCatSheaf.property L
    hL, ?_⟩
  have := hL
  exact (weilDivisorClassOfPicardClass_picardClass U.toScheme L).trans
    (weilDivisorClassOfInvertibleSheaf_comap_positiveWeilIdeal U hU D hD)

/-- **XI.3.7.1**: let `X` be a noetherian normal integral scheme and `(U_i)` a decreasing filtered
family of opens whose complements have codimension `≥ 2`, such that `𝒪_{X,x}` is factorial for every
`x` in all the `U_i`. Then `lim_i Pic(U_i) → Cl(X)` is an isomorphism: every
`Pic(U_i) → Cl(U_i) ≅ Cl(X)` is injective, and every class of `Cl(X)` comes from some `Pic(U_i)`.

Compared with SGA: `X` is integral (SGA: noetherian and normal, hence a finite disjoint union of
integral schemes). -/
theorem classGroupColimitStatement : ClassGroupColimitStatement.{u} := by
  intro X _ _ _ ι _ U _ hdir hU hfac
  refine ⟨fun i ↦ ?_, fun c ↦ ?_⟩
  · have : IsNormal (U i).toScheme := isNormal_of_isOpenImmersion (U i).ι
    exact picardToWeilDivisorClassGroup_injective _
  · obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨i, hi⟩ := exists_le_of_forall_mem U hdir
      (weilDivisorInvertibleOpen D ⊓ weilDivisorInvertibleOpen (-D)) fun x hx ↦ by
        have := hfac x hx
        exact ⟨IdealSheafData.mem_principalOpen_of_stalk_isPrincipal _
            (isPrincipal_stalk_positiveWeilIdeal D x),
          IdealSheafData.mem_principalOpen_of_stalk_isPrincipal _
            (isPrincipal_stalk_positiveWeilIdeal (-D) x)⟩
    have : IsDominant (U i).ι := isDominant_opensι (U := U i)
    obtain ⟨L₁, hL₁⟩ := exists_picardToWeilDivisorClassGroup_eq (U i) (hU i) D
      (hi.trans inf_le_left)
    obtain ⟨L₂, hL₂⟩ := exists_picardToWeilDivisorClassGroup_eq (U i) (hU i) (-D)
      (hi.trans inf_le_right)
    refine ⟨i, L₁ - L₂, ?_⟩
    rw [map_sub, hL₁, hL₂, ← QuotientAddGroup.mk_sub, ← map_sub, positiveWeilDivisor_sub_neg]
    exact (weilDivisorClassRestrictEquiv_mk (U i) (hU i) D).symm

end ClassGroup

end SGA.SGA2.ExposeXI
