/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopGaloisGroup
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupLoopAlgebra

/-!
# The orbits of an inertia group and the points of the normalization

For XIII.2.12 over `ℂ` (inertia groups and loops). Let `E` be a Galois covering of `U`, `B` a
Dedekind domain with `Spec B[1/h] ⟶ U`, `C` the algebra of `E` over `Spec B[1/h]`, and `S` the
integral closure of `B` in `C`. Let `m` be a maximal ideal of `B`, and `O` a henselian discrete
valuation ring with fraction field `K`, unramified over `B_m`. Let `Spec K ≅ T ⟶ U` be the
corresponding morphism (for instance `T = U ×_X X̃`, with `X̃` a strict localization at `m`). The
image `H` of `π₁(T)` in `π₁(U)` is an inertia group at `m`.

* `exists_prime_forall_mem_smul_iff`: for a point `e` of the fibre of `E` there is a prime `P` of
  `S` over `m` such that `g ∈ Aut E` sends `e` into its `H`-orbit if and only if `g P = P`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct Module IsLocalRing
open scoped Pointwise

namespace SGA.SGA1.ExposeXIII

namespace LoopAlgebra

attribute [local instance] isLocalRing_integralClosure

/-- The centre on `S` of a point `Q` is a prime of `S` over `m`, if `𝔪_O = m O`. -/
lemma isPrime_and_liesOver_centre {B : Type*} [CommRing B] {S : Type*} [CommRing S] [Algebra B S]
    [Algebra.IsIntegral B S] {O : Type*} [CommRing O] [HenselianLocalRing O] [Algebra B O]
    {D : Type*} [CommRing D] [Algebra O D] (χ : S →+* D)
    (hχB : ∀ b, χ (algebraMap B S b) = algebraMap O D (algebraMap B O b)) (Q : Ideal D)
    [Q.IsMaximal] (m : Ideal B) [m.IsMaximal] (hmO : maximalIdeal O = m.map (algebraMap B O)) :
    (centre χ (isIntegral_apply χ hχB) Q).IsPrime ∧
      (centre χ (isIntegral_apply χ hχB) Q).LiesOver m := by
  let := Ideal.Quotient.field Q
  have hcomapO : (maximalIdeal O).comap (algebraMap B O) = m := by
    have hle : m ≤ (maximalIdeal O).comap (algebraMap B O) := by
      rw [hmO]
      exact Ideal.le_comap_map
    exact ((inferInstance : m.IsMaximal).eq_of_le
      (Ideal.comap_ne_top _ (maximalIdeal.isMaximal O).ne_top) hle).symm
  have hcomp : (centreHom χ (isIntegral_apply χ hχB) Q).comp (algebraMap B S) =
      (algebraMap O (integralClosure O (D ⧸ Q))).comp (algebraMap B O) := by
    ext b
    change Ideal.Quotient.mk Q (χ (algebraMap B S b)) = _
    rw [hχB]
    rfl
  have hOQ : (maximalIdeal (integralClosure O (D ⧸ Q))).comap
      (algebraMap O (integralClosure O (D ⧸ Q))) = maximalIdeal O :=
    HenselianLocalRing.comap_eq_maximalIdeal_of_isMaximal
      (maximalIdeal.isMaximal (integralClosure O (D ⧸ Q)))
  refine ⟨Ideal.comap_isPrime _ _, ⟨?_⟩⟩
  change m = ((maximalIdeal (integralClosure O (D ⧸ Q))).comap
    (centreHom χ (isIntegral_apply χ hχB) Q)).comap (algebraMap B S)
  rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap, hOQ, hcomapO]

end LoopAlgebra

namespace LoopInertia

open ExposeV PreGaloisCategory

variable {U T : Scheme.{u}} [ConnectedSpace U] [ConnectedSpace T] (f : T ⟶ U) {K : Type u} [Field K]
  (κ : Spec (.of K) ⟶ T) [IsIso κ] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (η : Spec (.of Ω) ⟶ Spec (.of K)) {Ω₁ : Type u} [Field Ω₁]
  {ξ : Spec (.of Ω₁) ⟶ U} (γ : etalePaths Ω Ω₁ ((η ≫ κ) ≫ f) ξ) (E : FEt U) [IsGalois E]
  {B : Type u} [CommRing B] [IsDedekindDomain B] {h : B} (hh : h ≠ 0)
  (κR : Spec (.of (Localization.Away h)) ⟶ U)
  [IsDomain (algebraOf E κR).obj] [IsIntegrallyClosed (algebraOf E κR).obj] [CharZero B]
  [Algebra B (algebraOf E κR).obj] [IsScalarTower B (Localization.Away h) (algebraOf E κR).obj]

omit [ConnectedSpace U] [IsGalois E] [IsDedekindDomain B] [IsDomain (algebraOf E κR).obj]
  [IsIntegrallyClosed (algebraOf E κR).obj] [CharZero B] in
/-- The action of `Aut E` on the algebra of `E` over `Spec B[1/h]` is `B`-linear. -/
lemma smulCommClass_algebraOf :
    letI := algebraOfAction E κR
    SMulCommClass (Aut E) B (algebraOf E κR).obj := by
  let := algebraOfAction E κR
  refine ⟨fun g b c ↦ ?_⟩
  rw [← algebraMap_smul (Localization.Away h) b c,
    ← algebraMap_smul (Localization.Away h) b (g • c)]
  exact map_smul (autHomOf E κR g) _ c

/-- The action of `Aut E` on the integral closure of `B` in the algebra of `E` over
`Spec B[1/h]`. -/
noncomputable abbrev closureAction :
    MulSemiringAction (Aut E) (integralClosure B (algebraOf E κR).obj) :=
  letI := algebraOfAction E κR
  haveI := smulCommClass_algebraOf E (B := B) κR
  inferInstance

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
  [Algebra O K] [IsFractionRing O K] [Algebra B O] [Algebra (Localization.Away h) K]
  (hBK : ∀ b : B, algebraMap (Localization.Away h) K (algebraMap B (Localization.Away h) b) =
    algebraMap O K (algebraMap B O b))
  (hκ : κ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away h) K)) ≫ κR)
  (m : Ideal B) [m.IsMaximal] [PerfectField m.ResidueField]
  (hmO : maximalIdeal O = m.map (algebraMap B O)) (hm : m ≠ ⊥)
  (hf1 : ∀ (P : Ideal (integralClosure B (algebraOf E κR).obj)) [P.IsPrime] [P.LiesOver m],
    P.inertiaDeg B = 1)

include hh hBK hκ hmO hm hf1 in
/-- **The orbits of an inertia group and the primes of the normalization.** For every point `e` of
the fibre of `E` at `ξ` there is a prime `P` of the integral closure `S`, over `m`, such that
`g ∈ Aut E` sends `e` into its orbit under the image of `π₁(T)` if and only if `g P = P`. -/
theorem exists_prime_forall_mem_smul_iff (e : (FEt.fiber Ω₁ ξ).obj E) :
    letI := closureAction E (B := B) κR
    ∃ P : m.primesOver (integralClosure B (algebraOf E κR).obj), ∀ g : Aut E,
      (∃ k ∈ (etaleFundamentalGroup.map Ω f (η ≫ κ)).range.map
        (etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω₁ γ).toMonoidHom,
        k • e = (FEt.fiber Ω₁ ξ).map g.hom e) ↔ g • P = P := by
  let := algebraOfAction E κR
  have := smulCommClass_algebraOf E (B := B) κR
  let C := (algebraOf E κR).obj
  let R := Localization.Away h
  let S := integralClosure B C
  let D := (TameGaloisAlgebra.pullbackAlgebra ((FEt.pullback f).obj E) κ).obj
  let : Algebra O D := ((algebraMap K D).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite R C := inferInstanceAs (Module.Finite R (algebraOf E κR).obj)
  have : Module.Flat R C := inferInstanceAs (Module.Flat R (algebraOf E κR).obj)
  have : IsGaloisGroup (Aut E) B S := isGaloisGroup_closure E hh κR
  have : IsDedekindDomain S :=
    ExposeXII.RiemannExtension.isDedekindDomain_integralClosure (C' := C) hh
  have : Module.Finite B S := ExposeXII.RiemannExtension.finite_integralClosure (C' := C) hh
  have : Module.Flat B S := ExposeXII.RiemannExtension.flat_integralClosure (C' := C) hh
  have : Module.IsTorsionFree B S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (ExposeXII.RiemannExtension.injective_algebraMap_integralClosure (C' := C) hh)
  let χ : S →+* D := (algebraMapToPullback f κ κR hκ E).comp S.val.toRingHom
  have hχB (b : B) : χ (algebraMap B S b) = algebraMap O D (algebraMap B O b) := by
    change algebraMapToPullback f κ κR hκ E (algebraMap B C b) =
      algebraMap K D (algebraMap O K (algebraMap B O b))
    rw [IsScalarTower.algebraMap_apply B R C]
    refine (algebraMapToPullback_algebraMap f κ κR hκ E _).trans ?_
    exact congrArg (algebraMap K D) (hBK b)
  let ρ : Aut E →* (D ≃ₐ[K] D) := autHomPullback f κ E
  have hχρ (g : Aut E) (s : S) : χ (g • s) = ρ g (χ s) :=
    algebraMapToPullback_autHomOf f κ κR hκ E g (s : C)
  let := algebraOfPoint (.of K) Ω η
  have hS : ∀ φ : D →ₐ[K] Ω, Function.Bijective fun g : Aut E ↦ φ.comp (ρ g).toAlgHom :=
    bijective_comp_autHomPullback f κ η E
  let Q : Ideal D := RingHom.ker (pointOfPath f κ η γ E e)
  have hQp : Q.IsPrime := RingHom.ker_isPrime _
  have : IsArtinianRing D := IsArtinianRing.of_finite K D
  have hQ : Q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime Q
  obtain ⟨hP, hPm⟩ := LoopAlgebra.isPrime_and_liesOver_centre χ hχB Q m hmO
  let P : Ideal S := LoopAlgebra.centre χ (LoopAlgebra.isIntegral_apply χ hχB) Q
  have hin : m.inertiaDegIn S = 1 := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg m P (Aut E)]
    exact hf1 P
  refine ⟨⟨P, hP, hPm⟩, fun g ↦ ?_⟩
  rw [exists_mem_map_smul_eq_iff_comap_eq f κ η γ E e g]
  change Q.comap (ρ g⁻¹) = Q ↔ _
  rw [LoopAlgebra.comap_eq_iff_mem_stabilizer_centre χ hχB ρ hχρ m hmO hm hin hS Q g⁻¹, inv_mem_iff,
    MulAction.mem_stabilizer_iff, Subtype.ext_iff]
  rfl

end LoopInertia

end SGA.SGA1.ExposeXIII
