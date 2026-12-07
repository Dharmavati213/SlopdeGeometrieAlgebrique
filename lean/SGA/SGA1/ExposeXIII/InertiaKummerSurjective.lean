/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.GaloisFunctors
import SGA.SGA1.ExposeIX.FundamentalGroupDescent
import SGA.SGA1.ExposeXII.RiemannExtensionAlgebra
import SGA.SGA1.ExposeXIII.Abhyankar
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCharZero

/-!
# SGA 1, XIII.2.11: the local step

Let `A` be a strictly henselian regular local ring and `t` a regular parameter, such that the
field of fractions of `A/t` has characteristic `0`. The residue field of `A` may have any
characteristic. Let `O` be a discrete valuation ring with field of fractions `K`, and `A → O` a ring
map which sends `t` to a uniformizer.

* `isTamelyRamifiedAlong_of_charZero_branch`: every finite étale algebra over `A[1/t]` is tamely
  ramified along `t = 0`.
* `preservesIsConnected_pullback_of_uniformizer`: a connected étale covering of `Spec A[1/t]` stays
  connected over `Spec K`.
* `surjective_map_of_uniformizer`: `π₁(Spec K) → π₁(Spec A[1/t])` is surjective.

In the proof of XIII.2.11, `A` is the strict localization of a relative curve at a point of a
section `t = 0`, and `O` is the strict localization of a geometric fibre of the curve at the point
of the section. So inertia groups of the fibres have the same image as `π₁(Spec A[1/t])`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing Polynomial PreGaloisCategory
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Tame

/-- XIII.2.3 c): let `A` be a regular local ring and `aᵢ` part of a regular system of parameters,
such that the rings `A/aᵢ` have characteristic `0`. Every finite étale algebra over `A[1/∏ aᵢ]` is
tamely ramified along `Σ div aᵢ`. -/
theorem isTamelyRamifiedAlong_of_charZero_branch (A : Type u) [CommRing A] [IsRegularLocalRing A]
    {I : Type} [Fintype I] (a : I → A) (ha : IsPartOfRegularSystemOfParameters a)
    (hchar : ∀ i, CharZero (A ⧸ Ideal.span {a i})) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, a i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B] :
    IsTamelyRamifiedAlong a B := by
  classical
  intro j Q _ hQ
  obtain ⟨hp, _⟩ := ha.isDiscreteValuationRing_localization j
  set p := Ideal.span {a j}
  let R := Localization.AtPrime p
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra R (FractionRing A) := (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A R (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing R (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have hπK : IsUnit (algebraMap A (FractionRing A) (∏ i, a i)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha.ne_zero i))
  let _ : Algebra Aₕ (FractionRing A) := (IsLocalization.Away.lift _ hπK).toAlgebra
  have : IsScalarTower A Aₕ (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq _ hπK x).symm
  let eE : FractionRing A ⊗[Aₕ] B ≃ₐ[FractionRing A] FractionRing A ⊗[A] B :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers (∏ i, a i))
      Aₕ (FractionRing A) B).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B) := Algebra.Etale.of_equiv eE
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.equiv eE.toLinearEquiv
  -- the residue field of `R = A_p` has characteristic `0`
  have hchar' : ringChar (ResidueField R) = 0 := by
    have : CharZero (ResidueField R) := charZero_of_inj_zero fun n hn ↦ by
      have h1 : algebraMap A R (n : A) ∈ maximalIdeal R := by
        rw [← residue_eq_zero_iff, map_natCast, map_natCast, hn]
      have h2 : (n : A) ∈ p :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff R p (n : A)).mp h1
      have h3 : ((n : ℕ) : A ⧸ p) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk p)]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
      have := hchar j
      exact Nat.cast_eq_zero.mp h3
    exact ringChar.eq_zero
  have hT : IsTameAlgebra R (K := FractionRing A) (FractionRing A ⊗[A] B) :=
    isTameAlgebra_of_ringChar_eq_zero R hchar' _
  exact isTamelyRamifiedAt_of_isTameAlgebra p R (FractionRing A) (FractionRing A ⊗[A] B) hT B
    AlgEquiv.refl Q hQ

end Tame

section Connected

open ExposeV

variable (A : Type u) [CommRing A] [IsRegularLocalRing A] [HenselianLocalRing A]
  [IsSepClosed (ResidueField A)] (t : A)
  (ht : IsPartOfRegularSystemOfParameters fun _ : Fin 1 ↦ t)
  (hchar : CharZero (A ⧸ Ideal.span {t}))
  {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (φ : A →+* O)
  (hφ : Irreducible (φ t)) {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K]
  (ψ : Localization.Away (∏ _i : Fin 1, t) →+* K)
  (hψ : ∀ a, ψ (algebraMap A _ a) = algebraMap O K (φ a))

include ht hchar hφ hψ in
/-- A connected étale covering of `Spec A[1/t]` stays connected over the field of fractions of a
discrete valuation ring in which `t` is a uniformizer. -/
theorem preservesIsConnected_pullback_of_uniformizer :
    PreservesIsConnected (FEt.pullback (Spec.map (CommRingCat.ofHom ψ) :
      Spec (.of K) ⟶ Spec (.of (Localization.Away (∏ _i : Fin 1, t))))) := by
  let Aₕ := Localization.Away (∏ _i : Fin 1, t)
  have ht0 : (∏ _i : Fin 1, t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ht.ne_zero i
  have hdom : IsDomain Aₕ := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  have : IsIntegrallyClosed Aₕ := isIntegrallyClosed_of_isLocalization (R := A) Aₕ
    (Submonoid.powers (∏ _i : Fin 1, t)) (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  let κ : Spec (.of K) ⟶ Spec (.of Aₕ) := Spec.map (CommRingCat.ofHom ψ)
  let H : FEt (Spec (.of Aₕ)) ⥤ FEt (Spec (.of K)) := FEt.pullback κ
  have : ConnectedSpace (PrimeSpectrum Aₕ) := inferInstance
  have : ConnectedSpace (Spec (.of Aₕ)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum Aₕ))
  refine ⟨fun {Z} hZ ↦ ?_⟩
  -- the algebra of the covering
  let B := ((specEquivalence (.of Aₕ)).inverse.obj Z).unop
  let i : (specFunctor (.of Aₕ)).obj (op B) ≅ Z := (specEquivalence (.of Aₕ)).counitIso.app Z
  have hconn : ConnectedSpace (PrimeSpectrum B.obj) := by
    have h1 : PreGaloisCategory.IsConnected ((specFunctor (.of Aₕ)).obj (op B)) :=
      isConnected_of_iso i.symm
    exact (FEt.isConnected_iff_connectedSpace _).mp h1
  have : IsDomain B.obj :=
    ExposeXII.RiemannExtension.isDomain_of_connectedSpace_of_etale (A := Aₕ) (C' := B.obj)
  let : Algebra A B.obj := ((algebraMap Aₕ B.obj).comp (algebraMap A Aₕ)).toAlgebra
  have : IsScalarTower A Aₕ B.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have htame : IsTamelyRamifiedAlong (fun _ : Fin 1 ↦ t) B.obj :=
    isTamelyRamifiedAlong_of_charZero_branch A _ ht (fun _ ↦ hchar) Aₕ B.obj
  -- it is a quotient of a Kummer covering
  obtain ⟨n, hn, ϕ, -⟩ := tameCoveringsOfStrictlyLocalAt A 1 _ ht B.obj htame
  let f₁ : Fin 1 → Aₕ := fun _ ↦ algebraMap A Aₕ t
  let KA := KummerAlgebra n f₁
  have hn0 : NeZero (n 0) := ⟨(hn 0).1.ne'⟩
  have hfin : Module.Finite Aₕ KA := by
    have : Module.Finite Aₕ (AdjoinRoot (Polynomial.X ^ n 0 - C (f₁ 0))) :=
      (monic_X_pow_sub_C (f₁ 0) hn0.out).finite_adjoinRoot
    exact Module.Finite.equiv (KummerAlgebra.equivAdjoinRoot n f₁).symm.toLinearEquiv
  have het : Algebra.Etale Aₕ KA := by
    refine KummerAlgebra.etale (fun i ↦ ?_) fun i ↦ ?_
    · have h1 : IsUnit (n i : A) := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        exact (hn i).2
      have h2 := h1.map (algebraMap A Aₕ)
      rwa [map_natCast] at h2
    · have h1 := IsLocalization.Away.algebraMap_isUnit (S := Aₕ) (∏ _i : Fin 1, t)
      have h2 : algebraMap A Aₕ (∏ _i : Fin 1, t) = algebraMap A Aₕ t :=
        congrArg (algebraMap A Aₕ) (Fin.prod_univ_one _)
      change IsUnit (algebraMap A Aₕ t)
      exact h2 ▸ h1
  let KE : FEt (Spec (.of Aₕ)) := (specFunctor (.of Aₕ)).obj (op (CommAlgCat.FiniteEtale.of Aₕ KA))
  let g : KE ⟶ Z := (specFunctor (.of Aₕ)).map
    (CommAlgCat.FiniteEtale.ofHom (ϕ : B.obj →ₐ[Aₕ] KA) : B ⟶ CommAlgCat.FiniteEtale.of Aₕ KA).op ≫
      i.hom
  -- over `K` the Kummer covering is connected
  let : Algebra Aₕ K := ψ.toAlgebra
  have hKE : PreGaloisCategory.IsConnected (H.obj KE) := by
    rw [FEt.isConnected_iff_connectedSpace]
    let e : KA ⊗[Aₕ] K ≃ₐ[Aₕ] K ⊗[Aₕ] KA := Algebra.TensorProduct.comm Aₕ KA K
    let e₂ : K ⊗[Aₕ] KA ≃ₐ[K] KummerAlgebra n (fun i ↦ algebraMap Aₕ K (f₁ i)) :=
      KummerAlgebra.baseChangeEquiv n f₁ K
    let e₃ := KummerAlgebra.equivAdjoinRoot n (fun i ↦ algebraMap Aₕ K (f₁ i))
    have hval : algebraMap Aₕ K (f₁ 0) = algebraMap O K (φ t) := hψ t
    have hirr : Irreducible (Polynomial.X ^ n 0 - C (algebraMap Aₕ K (f₁ 0)) : K[X]) := by
      rw [hval]
      have : Fact (Irreducible (φ t)) := ⟨hφ⟩
      exact irreducible_X_pow_sub_C_algebraMap (φ t) (n 0) K
    have : Fact (Irreducible (Polynomial.X ^ n 0 - C (algebraMap Aₕ K (f₁ 0)) : K[X])) := ⟨hirr⟩
    have h1 : IsDomain (AdjoinRoot (Polynomial.X ^ n 0 - C (algebraMap Aₕ K (f₁ 0)) : K[X])) :=
      inferInstance
    have h2 : IsDomain (KummerAlgebra n (fun i ↦ algebraMap Aₕ K (f₁ i))) :=
      e₃.toMulEquiv.isDomain_iff.mpr h1
    have h3 : IsDomain (K ⊗[Aₕ] KA) := e₂.toMulEquiv.isDomain_iff.mpr h2
    have h4 : IsDomain (KA ⊗[Aₕ] K) := e.toMulEquiv.isDomain_iff.mpr h3
    have h5 : ConnectedSpace (Spec (.of (KA ⊗[Aₕ] K))) :=
      inferInstanceAs (ConnectedSpace (PrimeSpectrum (KA ⊗[Aₕ] K)))
    exact ((pullbackSpecIso Aₕ KA K).symm.hom.homeomorph.surjective).connectedSpace
      (pullbackSpecIso Aₕ KA K).symm.hom.continuous
  -- so the covering is connected over `K`
  let Ω := AlgebraicClosure K
  let η : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let F' := FEt.fiber Ω η
  have : FiberFunctor (H ⋙ F') := fiberFunctor_of_iso (FEt.pullbackFiberIso Ω κ η).symm
  obtain ⟨z⟩ := nonempty_fiber_of_isConnected F' (H.obj KE)
  have hne : Nonempty ((H ⋙ F').obj KE) := ⟨z⟩
  have hsurj : Function.Surjective (F'.map (H.map g)) :=
    surjective_of_nonempty_fiber_of_isConnected (H ⋙ F') g
  have : Nonempty (F'.obj (H.obj Z)) := ⟨F'.map (H.map g) z⟩
  have : MulAction.IsPretransitive (Aut F') (F'.obj (H.obj Z)) := ⟨fun a b ↦ by
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Aut F') a' b'
    exact ⟨σ, mulAction_naturality F' σ (H.map g) a'⟩⟩
  exact ExposeIX.isConnected_of_isPretransitive F' (H.obj Z)

include ht hchar hφ hψ in
/-- **XIII.2.11, the local step**: let `A` be a strictly henselian regular local ring and `t` a
regular parameter, such that `A/t` has characteristic `0`. Let `O` be a discrete valuation ring with
field of fractions `K`, and `A → O` a ring map which sends `t` to a uniformizer. Then
`π₁(Spec K) → π₁(Spec A[1/t])` is surjective. -/
theorem surjective_map_of_uniformizer {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (η : Spec (.of Ω) ⟶ Spec (.of K)) :
    Function.Surjective (etaleFundamentalGroup.map Ω (Spec.map (CommRingCat.ofHom ψ) :
      Spec (.of K) ⟶ Spec (.of (Localization.Away (∏ _i : Fin 1, t)))) η) := by
  have ht0 : (∏ _i : Fin 1, t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ht.ne_zero i
  have hdom : IsDomain (Localization.Away (∏ _i : Fin 1, t)) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht0)
  have : ConnectedSpace (Spec (.of (Localization.Away (∏ _i : Fin 1, t)))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Localization.Away (∏ _i : Fin 1, t))))
  have := preservesIsConnected_pullback_of_uniformizer A t ht hchar φ hφ ψ hψ
  let κ : Spec (.of K) ⟶ Spec (.of (Localization.Away (∏ _i : Fin 1, t))) :=
    Spec.map (CommRingCat.ofHom ψ)
  have : FiberFunctor (FEt.pullback κ ⋙ FEt.fiber Ω η) :=
    fiberFunctor_of_iso (FEt.pullbackFiberIso Ω κ η).symm
  rw [etaleFundamentalGroup.map, ExposeIX.autMap_eq_conjAut_comp, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom]
  exact (MulEquiv.surjective _).comp
    (ExposeIX.surjective_of_preservesIsConnected (FEt.pullback κ) (FEt.fiber Ω η))

end Connected

end SGA.SGA1.ExposeXIII
