/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.CurveSurfaceGroup
import SGA.SGA1.ExposeXI.RootsOfUnityCharacters
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.RootsOfUnityFirstCohomology
import StacksFrontier.AlgebraicGeometry.Picard.CurvePicardTorsionRank

/-!
# SGA 1, X.2.6 over `ℂ`: the number of generators is twice the genus

Let `X` be a smooth proper connected curve over an algebraically closed field `k`, with genus
`dim H¹(X, 𝒪_X)`.

* `natCard_monoidHom_curve`: if `n` is invertible in `k`, then `π₁(X)` has `n ^ (2 genus)`
  continuous homomorphisms to a cyclic group of order `n`. This is Kummer theory,
  `Hom(π₁(X), μ_n) = H¹(X, μ_n) = Pic(X)[n]`, and the count of `Pic(X)[n]` in the Stacks library.
* `genus_eq_of_isProLSurfaceGroup`: if the largest pro-`L` quotient of `π₁(X)` is the pro-`L`
  completion of a surface group with `2g` generators, and `L` contains a prime number which is
  invertible in `k`, then `g` is the genus.
* `exists_isProLSurfaceGroup_genus`: X.2.6, last assertion, for `k = ℂ`.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXIII

section Count

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {g : ℕ}

/-- A pro-`L` surface group with `2g` generators has `#A ^ (2g)` continuous homomorphisms to a
finite commutative `L`-group `A`. -/
theorem natCard_monoidHom_of_isProLSurfaceGroup {L : Set ℕ} {x y : Fin g → Γ} {σ : Fin 0 → Γ}
    (h : IsProLSurfaceGroup.{u} L x y σ) (A : Type u) [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (hA : IsLGroup L A) :
    Nat.card {ρ : Γ →* A // Continuous ρ} = Nat.card A ^ (2 * g) := by
  have : Finite A := hA.1
  obtain ⟨h1, h2⟩ := h.2 A hA
  let F (ρ : {ρ : Γ →* A // Continuous ρ}) : (Fin g → A) × (Fin g → A) :=
    (ρ.1 ∘ x, ρ.1 ∘ y)
  have hF : Function.Bijective F := by
    refine ⟨fun ρ ρ' hρ ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
    · have := h1 ⟨ρ.1, ρ.2⟩ ⟨ρ'.1, ρ'.2⟩ (congrArg Prod.fst hρ) (congrArg Prod.snd hρ)
        (funext fun i ↦ i.elim0)
      exact Subtype.ext (congrArg ContinuousMonoidHom.toMonoidHom this)
    · obtain ⟨φ, hφx, hφy, -⟩ := h2 a b Fin.elim0 (by
        rw [surfaceWord_zero_points]
        refine List.prod_eq_one fun c hc ↦ ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
        rw [mul_comm (a i), mul_assoc (b i), mul_inv_cancel, mul_one, mul_inv_cancel])
      exact ⟨⟨φ.toMonoidHom, φ.continuous_toFun⟩, Prod.ext hφx hφy⟩
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_fun, Nat.card_fin, two_mul,
    pow_add]

end Count

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

omit [IsAlgClosed k] in
/-- A smooth proper connected scheme of relative dimension `1` over a field is a curve in the sense of
the Stacks library (integral, of dimension `1`). -/
theorem isCurve_of_smooth [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X] :
    IsCurve k f := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  refine { topologicalKrullDim_eq_one := ?_ }
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  simp_rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim,
    topologicalKrullDimAt_eq_one_of_smoothOfRelativeDimension_one f]
  exact ciSup_const

/-- Kummer theory for the fundamental group of a curve: a smooth proper connected curve `X` over an
algebraically closed field, with genus `dim H¹(X, 𝒪_X)`, has `n ^ (2 genus)` continuous homomorphisms
from `π₁(X)` to a cyclic group of order `n`, for `n` invertible in the field. -/
theorem natCard_monoidHom_curve [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X]
    (n : ℕ) (hn : (n : k) ≠ 0) (A : Type u) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (eA : A ≃* Multiplicative (ZMod n)) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ X) :
    Nat.card {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} =
      n ^ (2 * AlgebraicGeometry.genus f) := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsCurve k f := isCurve_of_smooth f
  have : NeZero (n : k) := ⟨hn⟩
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  have : IsProjectiveVariety k f := (isProjectiveVariety_iff_isProjectiveMorphism k f).2
    (isProjectiveMorphism_of_isProper_of_isCurve k f)
  have hu : IsUnit (n : k) := isUnit_iff_ne_zero.2 hn
  rw [← ExposeXI.natCard_h1_rootsOfUnity f hζ eA s,
    Nat.card_congr
      (Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion_of_isCurve.{u + 1, 0, u} X n (NeZero.ne n)
        (Stacks.Kummer.isUnit_natCast_globalSections X n f hu) f hu).toEquiv]
  exact Stacks.Picard.natCard_torsionBy_eq_pow_genus f n hu

/-- X.2.6, X.3.10, the number of generators: let `X` be a smooth proper connected curve over an
algebraically closed field, and suppose that the largest pro-`L` quotient of `π₁(X)` is the pro-`L`
completion of a surface group with `2g` generators. If `L` contains a prime number which is invertible
in the field, then `g` is the genus `dim H¹(X, 𝒪_X)`. -/
theorem genus_eq_of_isProLSurfaceGroup [SmoothOfRelativeDimension 1 f] [IsProper f]
    [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ X} {L : Set ℕ}
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓL : ℓ ∈ L) (hℓk : (ℓ : k) ≠ 0) {g : ℕ}
    {x y : Fin g → ExposeV.etaleFundamentalGroup Ω s}
    {σ : Fin 0 → ExposeV.etaleFundamentalGroup Ω s} (h : IsProLSurfaceGroup.{u} L x y σ) :
    g = AlgebraicGeometry.genus f := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let A := ULift.{u} (Multiplicative (ZMod ℓ))
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hcard : Nat.card A = ℓ := by
    rw [Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hA : IsLGroup L A := by
    refine ⟨inferInstance, fun p hp hpA ↦ ?_⟩
    rw [hcard, Nat.prime_dvd_prime_iff_eq hp hℓ] at hpA
    exact hpA ▸ hℓL
  have h1 := natCard_monoidHom_of_isProLSurfaceGroup h A hA
  rw [natCard_monoidHom_curve f ℓ hℓk A MulEquiv.ulift Ω s, hcard] at h1
  have h2 : 2 * AlgebraicGeometry.genus f = 2 * g := Nat.pow_right_injective hℓ.two_le h1
  omega

end Curve

/-- X.2.6, last assertion, for `k = ℂ`: the fundamental group of a smooth proper connected curve `X`
of genus `g = dim H¹(X, 𝒪_X)` is the profinite group with generators `sᵢ, tᵢ` (`i < g`) and the only
relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`, at every geometric point. The presentation is stated with
`IsProLSurfaceGroup` for the set of all primes: a homomorphism to a finite group is the same as
elements which satisfy the relation. Universe `0`. -/
theorem exists_isProLSurfaceGroup_genus (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    [ConnectedSpace X] (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ s t : Fin (AlgebraicGeometry.genus (X ↘ Spec (.of ℂ))) → ExposeV.etaleFundamentalGroup Ω x,
      IsProLSurfaceGroup.{0} Set.univ s t (Fin.elim0 : Fin 0 → _) := by
  obtain ⟨g, hg⟩ := exists_isProLSurfaceGroup_curve X
  obtain ⟨p⟩ : Nonempty X := ConnectedSpace.toNonempty
  let y : Spec (.of (AlgebraicClosure (X.residueField p))) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField p)
      (AlgebraicClosure (X.residueField p)))) ≫ X.fromSpecResidueField p
  obtain ⟨s, t, h⟩ := hg _ y
  have := genus_eq_of_isProLSurfaceGroup (X ↘ Spec (.of ℂ)) Nat.prime_two (Set.mem_univ 2)
    (by simp) h
  subst this
  exact hg Ω x

end SGA.SGA1.ExposeX
