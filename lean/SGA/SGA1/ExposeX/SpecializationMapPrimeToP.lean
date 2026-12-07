/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.SpecializationMap
import SGA.SGA1.ExposeXIII.CurveTameLiftFibre

/-!
# SGA 1, Exposé X, 3.8 and 3.9, for the specialization map itself

Let `f : X ⟶ Y` be proper and smooth with geometrically connected fibres, `Y` locally noetherian, and
`sp : π₁(X_{b₁}) → π₁(X_{b₀})` the specialization map of X.2.4 (`specializationMap`).

* X.3.8: every continuous map from `π₁(X_{b₁})` to a finite group of order prime to the
  characteristic of `b₀` comes from `π₁(X_{b₀})` (`factorsPrimeTo_specializationMap`).
* X.3.9: in characteristic `0` the map `sp` is an isomorphism (`bijective_specializationMap`). In
  characteristic `p` its kernel is contained in the kernels of all maps to finite groups of order prime
  to `p` (`ker_specializationMap_le`), and it induces an isomorphism of the largest quotients prime to
  `p` (`specializationMapPrimeToEquiv`).

Before this file, X.3.8 and X.3.9 said only that some map with these properties exists
(`TameSpecializationStatement`). The proof uses SGA 1 XIII: smooth maps are locally `1`-aspherical, so
a principal covering of the fibre `X_{b₁}`, with a group of order prime to `p`, extends to the scheme
over the strict localization of `Y`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory IsLocalRing

namespace SGA.SGA1.ExposeX

section Henselian

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A]

omit [IsStrictlyHenselian A] in
/-- A prime number which is nonzero in a field `Ω` with a local map `A ⟶ Ω` is invertible on
`Spec A`. -/
lemma mem_primesInvertibleOn_of_ringExpChar {Ω : Type u} [Field Ω] (τ : A ⟶ .of Ω)
    [IsLocalHom τ.hom] {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ¬ℓ ∣ ringExpChar Ω) :
    ℓ ∈ ExposeXIII.primesInvertibleOn (Spec A) := by
  refine ⟨hℓ, fun s hs ↦ ?_⟩
  -- `ℓ` is invertible in `A`
  have hΩ : (ℓ : Ω) ≠ 0 := fun h0 ↦ by
    have hdvd : ringChar Ω ∣ ℓ := (ringChar.spec Ω ℓ).mp h0
    have hp : ringChar Ω = ℓ := by
      rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | h1
      · exact absurd h1 (CharP.ringChar_ne_one)
      · exact h1
    refine h ?_
    rw [ringExpChar, hp, max_eq_left hℓ.one_lt.le]
  have hA : IsUnit (ℓ : A) := by
    refine (isUnit_map_iff τ.hom _).mp ?_
    rw [map_natCast]
    exact hΩ.isUnit
  have hs' : ((ℓ : ℕ) : (Spec A).residueField s) = 0 := hs ▸ ringChar.Nat.cast_ringChar
  have hu : IsUnit ((ℓ : ℕ) : (Spec A).residueField s) := by
    have := hA.map ((Scheme.ΓSpecIso A).inv ≫ (Spec A).Γevaluation s).hom
    rwa [map_natCast] at this
  rw [hs'] at hu
  exact not_isUnit_zero hu

variable {X X₀ X₁ : Scheme.{u}} {F : X ⟶ Spec A} [IsProper F] [GeometricallyConnected F] [Smooth F]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {τ : A ⟶ .of Ω} [IsLocalHom τ.hom] {m₀ : X₀ ⟶ X}
  {p₀ : X₀ ⟶ Spec (.of Ω)} (h₀ : IsPullback m₀ p₀ F (Spec.map τ)) (m₁ : X₁ ⟶ X) {K₀ K₁ : Type u}
  [Field K₀] [IsSepClosed K₀] [Field K₁] [IsSepClosed K₁] (a₀ : Spec (.of K₀) ⟶ X₀)
  (a₁ : Spec (.of K₁) ⟶ X₁)
  (φ : ExposeV.FEt.fiber K₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber K₀ (a₀ ≫ m₀))

omit [IsSepClosed K₀] in
/-- The kernel of the specialization map of a smooth scheme is contained in the kernel of the map to
the maximal pro-`L` quotient, where `L` is the set of the primes invertible in `A`. -/
theorem ker_henselianSpecializationMap_le {Ω₁ : Type u} [Field Ω₁] [IsAlgClosed Ω₁]
    {β : Spec (.of Ω₁) ⟶ Spec A} {p₁ : X₁ ⟶ Spec (.of Ω₁)} (h₁ : IsPullback m₁ p₁ F β) :
    (henselianSpecializationMap h₀ m₁ a₀ a₁ φ).ker ≤
      ExposeXIII.proLKernel (ExposeXIII.primesInvertibleOn (Spec A))
        (ExposeV.etaleFundamentalGroup K₁ a₁) := by
  have : ConnectedSpace X₁ := GeometricallyConnected.geometrically_connectedSpace (f := F) β _ _ h₁
  have hasph : ExposeXIII.IsLocallyOneAspherical (ExposeXIII.primesInvertibleOn (Spec A)) F :=
    (ExposeXIII.localAsphericitySmoothStatement F).isLocallyAcyclicFor
  intro σ hσ
  refine ExposeXIII.comap_primeKernel_le_proLKernel_geometricFibre h₁ hasph
    (fun C _ hC ↦ ?_) a₁ ?_
  · have : Finite C := hC.1
    exact ExposeXIII.isCohomologicallyProperLEOneGroup_of_isProper_of_constantGroup _ (𝟙 (Spec A)) F
      (Scheme.locConstConstantGroup X C)
  · have hm : ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁ σ = 1 := by
      refine φ.conjAut.injective ?_
      rw [map_one, ← map_henselianSpecializationMap h₀ m₁ a₀ a₁ φ, MonoidHom.mem_ker.mp hσ, map_one]
    rw [Subgroup.mem_comap]
    change ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁ σ ∈ _
    rw [hm]
    exact one_mem _

end Henselian

section Factor

variable {G₁ : Type*} {G₀ : Type*} [Group G₁] [TopologicalSpace G₁] [CompactSpace G₁] [Group G₀]
  [TopologicalSpace G₀] [T2Space G₀] {sp : G₁ →* G₀}

/-- A continuous homomorphism of a compact group to a discrete group, which is trivial on the kernel of
the continuous surjection `sp`, comes from a continuous homomorphism. -/
lemma exists_comp_eq_of_ker_le (hc : Continuous sp) (hs : Function.Surjective sp) {Q : Type*}
    [Group Q] [TopologicalSpace Q] (f : G₁ →* Q) (hf : Continuous f) (h : sp.ker ≤ f.ker) :
    ∃ g : G₀ →* Q, Continuous g ∧ g.comp sp = f := by
  let g : G₀ →* Q := sp.liftOfSurjective hs ⟨f, h⟩
  have hg : g.comp sp = f := MonoidHom.liftOfRightInverse_comp sp _
    (Function.rightInverse_surjInv hs) _
  refine ⟨g, ?_, hg⟩
  have hq : Topology.IsQuotientMap sp := hc.isClosedMap.isQuotientMap hc hs
  refine hq.continuous_iff.mpr ?_
  have : (g ∘ sp) = f := congrArg DFunLike.coe hg
  rw [this]
  exact hf

end Factor

section Base

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [IsProper f] [GeometricallyConnected f] [Smooth f]
  [IsLocallyNoetherian Y] {Ω₀ Ω₁ : Type u} [Field Ω₀] [IsAlgClosed Ω₀] [Field Ω₁] [IsAlgClosed Ω₁]
  {b₀ : Spec (.of Ω₀) ⟶ Y} {b₁ : Spec (.of Ω₁) ⟶ Y}
  {β : Spec (.of Ω₁) ⟶ Spec b₀.strictLocalization} (hβ : β ≫ b₀.fromSpecStrictLocalization = b₁)
  {K₀ K₁ : Type u} [Field K₀] [IsSepClosed K₀] [Field K₁] [IsSepClosed K₁]
  (a₀ : Spec (.of K₀) ⟶ pullback f b₀) (a₁ : Spec (.of K₁) ⟶ pullback f b₁)
  (φ : SpecializationPath hβ a₀ a₁)

omit [IsProper f] [GeometricallyConnected f] [IsLocallyNoetherian Y] in
/-- A smooth morphism is separable (X.1.1). -/
private lemma isSeparable_of_smooth' : IsSeparable f where

attribute [local instance] isSeparable_of_smooth'

/-- **X.3.8**: the specialization map of a proper smooth morphism is surjective. -/
theorem surjective_specializationMap_of_smooth :
    Function.Surjective (specializationMap hβ a₀ a₁ φ) :=
  surjective_specializationMap hβ a₀ a₁ φ

/-- **X.3.8**: every continuous homomorphism of `π₁(X_{b₁}, a₁)` into a finite group of order prime to
the characteristic exponent of `Ω₀` comes from `π₁(X_{b₀}, a₀)`, through the specialization map. -/
theorem factorsPrimeTo_specializationMap :
    FactorsPrimeTo (specializationMap hβ a₀ a₁ φ) (ringExpChar Ω₀) := by
  intro Q _ _ _ _ hQ g hg
  refine exists_comp_eq_of_ker_le (continuous_specializationMap hβ a₀ a₁ φ)
    (surjective_specializationMap hβ a₀ a₁ φ) g hg ?_
  refine (ker_henselianSpecializationMap_le _ _ a₀ a₁ φ
    (isPullback_fibreToStrictLocalization f b₀ β hβ)).trans ?_
  refine ExposeXIII.proLKernel_le_ker ⟨inferInstance, fun ℓ hℓ hdvd ↦ ?_⟩ g hg
  refine mem_primesInvertibleOn_of_ringExpChar b₀.strictLocalizationToField hℓ fun hdvd' ↦ ?_
  exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hQ hdvd hdvd')

/-- **X.3.9**, first part: if `Ω₀` has characteristic `0`, the specialization map is an isomorphism. -/
theorem bijective_specializationMap [CharZero Ω₀] :
    Function.Bijective (specializationMap hβ a₀ a₁ φ) := by
  have hfac := factorsPrimeTo_specializationMap hβ a₀ a₁ φ
  rw [ringExpChar.eq_one Ω₀] at hfac
  exact bijective_of_forall_factor (continuous_specializationMap hβ a₀ a₁ φ)
    (surjective_specializationMap hβ a₀ a₁ φ) hfac

/-- **X.3.9**, second part: the kernel of the specialization map is contained in the intersection of the
kernels of the continuous homomorphisms of `π₁(X_{b₁}, a₁)` into finite groups of order prime to `p`. -/
theorem ker_specializationMap_le :
    (specializationMap hβ a₀ a₁ φ).ker ≤
      primeToKernel (ringExpChar Ω₀) (ExposeV.etaleFundamentalGroup K₁ a₁) :=
  ker_le_primeToKernel (continuous_specializationMap hβ a₀ a₁ φ)
    (surjective_specializationMap hβ a₀ a₁ φ) (factorsPrimeTo_specializationMap hβ a₀ a₁ φ)

/-- **X.3.9**, last part: the specialization map induces an isomorphism
`π₁(X_{b₁})^(p) ≅ π₁(X_{b₀})^(p)` of the largest quotients of order prime to `p`. -/
noncomputable def specializationMapPrimeToEquiv :
    ExposeV.etaleFundamentalGroup K₁ a₁ ⧸
        primeToKernel (ringExpChar Ω₀) (ExposeV.etaleFundamentalGroup K₁ a₁) ≃*
      ExposeV.etaleFundamentalGroup K₀ a₀ ⧸
        primeToKernel (ringExpChar Ω₀) (ExposeV.etaleFundamentalGroup K₀ a₀) :=
  primeToQuotientEquiv (continuous_specializationMap hβ a₀ a₁ φ)
    (surjective_specializationMap hβ a₀ a₁ φ) (factorsPrimeTo_specializationMap hβ a₀ a₁ φ)

theorem specializationMapPrimeToEquiv_mk (x : ExposeV.etaleFundamentalGroup K₁ a₁) :
    specializationMapPrimeToEquiv hβ a₀ a₁ φ (QuotientGroup.mk x) =
      QuotientGroup.mk (specializationMap hβ a₀ a₁ φ x) :=
  primeToQuotientEquiv_mk _ _ _ x

end Base

end SGA.SGA1.ExposeX
