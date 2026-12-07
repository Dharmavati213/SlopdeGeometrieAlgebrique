/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.CoordinateHyperplane
import SGA.SGA1.ExposeXII.RelativeComparisonDevissage
import SGA.SGA1.ExposeXII.RelativeProjectiveVanishing

/-!
# SGA 1, XII.4.2 for the projection `ℙʳ × 𝔸^τ ⟶ 𝔸^τ`

We prove XII.4.2 for the projection `f : ℙʳ × 𝔸^τ ⟶ 𝔸^τ` and every coherent module
(`isRelativelyComparable_relProjection`). The proof is by induction on `r`.

* `r = 0`: the projection is finite.
* `r > 0`: XII.4.2 holds for `𝒪(-1)`, because both sides are `0`. By induction it holds for the modules supported on the
  hyperplane `x_r = 0`. Multiplication by `x_r` is a map `𝒪(d) ⟶ 𝒪(d + 1)` that is bijective off this hyperplane. So
  XII.4.2 holds for all `𝒪(d)`. Every coherent module is a quotient of a sum of copies of some `𝒪(d)`, and both sides
  vanish in degree `> r`; so Serre's descending induction on the degree applies.
-/

noncomputable section

open CategoryTheory Limits Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.RelativeProjective

open AnalyticGluing SchemePoints AffineAnalytification LocallyRingedSpace.Modules projectiveSpace CohomologyAux

attribute [local instance] MvPolynomial.gradedAlgebra specOver sectionsAlgebra finitePresentation_sections

variable {r : ℕ} {τ : Type} [Fintype τ]

instance isLocallyNoetherian_relProj : IsLocallyNoetherian (relProj r τ) :=
  LocallyOfFiniteType.isLocallyNoetherian (relProj r τ ↘ Spec (.of ℂ))

omit [Fintype τ] in
instance compactSpace_relProj : CompactSpace (relProj r τ) :=
  have := isProper_relProjection r τ
  QuasiCompact.compactSpace_of_compactSpace (relProjection r τ)

omit [Fintype τ] in
/-- `ℙ⁰ × 𝔸^τ ⟶ 𝔸^τ` is finite. -/
lemma isFinite_relProjection_zero : IsFinite (relProjection 0 τ) := by
  have := isProper_relProjection 0 τ
  have htop : (⊤ : (relProj 0 τ).Opens) = stdCover (Fin 1) (MvPolynomial τ ℂ) 0 := by
    rw [← iSup_stdCover (Fin 1) (MvPolynomial τ ℂ)]
    exact le_antisymm (iSup_le fun i ↦ le_of_eq (by rw [Subsingleton.elim i 0])) (le_iSup (stdCover _ _) 0)
  have haff : IsAffineOpen (⊤ : (relProj 0 τ).Opens) := by
    rw [htop]
    exact (relStdChart 0 τ 0).2
  have : IsAffine (relProj 0 τ) := by
    have : IsAffine (⊤ : (relProj 0 τ).Opens) := haff
    exact .of_isIso (relProj 0 τ).topIso.inv
  have : IsAffineHom (relProjection 0 τ) := inferInstance
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

/-- The hyperplane `x_{r+1} = 0`. -/
abbrev relHyperplane (r : ℕ) (τ : Type) : relProj r τ ⟶ relProj (r + 1) τ :=
  IndexedProjectiveSpace.coordinateHyperplane r (MvPolynomial τ ℂ)

omit [Fintype τ] in
lemma relHyperplane_relProjection : relHyperplane r τ ≫ relProjection (r + 1) τ = relProjection r τ :=
  IndexedProjectiveSpace.coordinateHyperplane_projToSpec r (MvPolynomial τ ℂ)

instance isOver_relHyperplane : (relHyperplane r τ).IsOver (Spec (.of ℂ)) := by
  refine ⟨?_⟩
  change relHyperplane r τ ≫ relProjection (r + 1) τ ≫ (Spec (polyRing τ) ↘ Spec (.of ℂ)) =
    relProjection r τ ≫ (Spec (polyRing τ) ↘ Spec (.of ℂ))
  rw [← Category.assoc, relHyperplane_relProjection]

/-- If XII.4.2 holds on `ℙʳ × 𝔸^τ`, it holds for the modules on `ℙʳ⁺¹ × 𝔸^τ` supported on the hyperplane
`x_{r+1} = 0`. -/
theorem isRelativelyComparable_of_vanishesOff
    (h : ∀ N : (relProj r τ).Modules, N.IsCoherent → IsRelativelyComparable (relProjection r τ) N)
    (N : (relProj (r + 1) τ).Modules) [N.IsCoherent]
    (hN : VanishesOff N ((stdCover (Fin (r + 2)) (MvPolynomial τ ℂ) (Fin.last (r + 1)) : (relProj (r + 1) τ).Opens) :
      Set (relProj (r + 1) τ))ᶜ) :
    IsRelativelyComparable (relProjection (r + 1) τ) N := by
  have hi : IsClosedImmersion (relHyperplane r τ) :=
    IndexedProjectiveSpace.isClosedImmersion_coordinateHyperplane r (MvPolynomial τ ℂ)
  exact isRelativelyComparable_of_vanishesOff_range (relProjection (r + 1) τ) (relHyperplane r τ) (relProjection r τ)
    relHyperplane_relProjection h N
    (hN.mono (IndexedProjectiveSpace.compl_basicOpen_subset_range r (MvPolynomial τ ℂ)))

local notation "𝓛" => projectiveSpace.twistingBundle (Fin (r + 2)) (MvPolynomial τ ℂ)

/-- The last coordinate, as a section of `𝒪(1)`. -/
def lastCoordinate (r : ℕ) (τ : Type) :
    (projectiveSpace.twistingBundle (Fin (r + 2)) (MvPolynomial τ ℂ)).sections 1 :=
  Proj.twistingSheaf.homogeneousSection (fun i : ULift (Fin (r + 2)) ↦ MvPolynomial.X i.down)
    (fun i ↦ X_mem i.down) iSup_stdCover_ulift (X_mem (Fin.last (r + 1)))

/-- If XII.4.2 holds on `ℙʳ × 𝔸^τ`, then it holds for `𝒪(d)` on `ℙʳ⁺¹ × 𝔸^τ` if and only if it holds for
`𝒪(d + 1)`. -/
theorem isRelativelyComparable_twist_succ_iff
    (h : ∀ N : (relProj r τ).Modules, N.IsCoherent → IsRelativelyComparable (relProjection r τ) N) (d : ℤ) :
    IsRelativelyComparable (relProjection (r + 1) τ) (relTwist (r + 1) τ d) ↔
      IsRelativelyComparable (relProjection (r + 1) τ) (relTwist (r + 1) τ (d + 1)) := by
  let M := projectiveSpace.twist (Fin (r + 2)) (MvPolynomial τ ℂ) d
  let s := lastCoordinate r τ
  have hM : M.IsCoherent := isCoherent_relTwist (r := r + 1) d
  have hM1 : ((𝓛).twist M 1).IsCoherent := Scheme.LineBundle.isCoherent_twist (𝓛) M 1
  let U : (relProj (r + 1) τ).Opens := stdCover (Fin (r + 2)) (MvPolynomial τ ℂ) (Fin.last (r + 1))
  have hU : IsAffineOpen U := (relStdChart (r + 1) τ (Fin.last (r + 1))).2
  have hnv : U ≤ (𝓛).nonvanishingLocus s := by
    have := Proj.twistingSheaf.nonvanishingLocus_homogeneousSection
      (fun i : ULift (Fin (r + 2)) ↦ (MvPolynomial.X i.down : MvPolynomial (Fin (r + 2)) (MvPolynomial τ ℂ)))
      (fun i ↦ X_mem i.down) iSup_stdCover_ulift (X_mem (Fin.last (r + 1)))
    exact this.ge
  have hbij : Function.Bijective (((𝓛).mulSection M s).app U) :=
    (𝓛).mulSection_app_bijective M s (idx _ (MvPolynomial τ ℂ) (Fin.last (r + 1))) le_rfl
      ((𝓛).isUnit_of_le_nonvanishingLocus s (idx _ (MvPolynomial τ ℂ) (Fin.last (r + 1))) le_rfl hnv)
  have h₁ := isRelativelyComparable_iff_of_bijective (relProjection (r + 1) τ) hU
    (fun N _ hN ↦ isRelativelyComparable_of_vanishesOff h N hN) M ((𝓛).twist M 1) ((𝓛).mulSection M s) hbij
  refine h₁.trans ?_
  have e : (𝓛).twist M 1 ≅ projectiveSpace.twist (Fin (r + 2)) (MvPolynomial τ ℂ) (d + 1) :=
    (𝓛).twistTwistIso (CohomologyAux.unitModule _) d 1
  exact ⟨fun h ↦ IsRelativelyComparable.of_iso _ e h, fun h ↦ IsRelativelyComparable.of_iso _ e.symm h⟩

/-- If XII.4.2 holds on `ℙʳ × 𝔸^τ`, then it holds for all sheaves `𝒪(d)` on `ℙʳ⁺¹ × 𝔸^τ`. -/
theorem isRelativelyComparable_relTwist_of_hyperplane
    (h : ∀ N : (relProj r τ).Modules, N.IsCoherent → IsRelativelyComparable (relProjection r τ) N) (d : ℤ) :
    IsRelativelyComparable (relProjection (r + 1) τ) (relTwist (r + 1) τ d) := by
  have h₀ : IsRelativelyComparable (relProjection (r + 1) τ) (relTwist (r + 1) τ (-1)) :=
    isRelativelyComparable_relTwist (r := r + 1) (-1) (by push_cast; omega) (by omega)
  have hup (n : ℕ) : IsRelativelyComparable (relProjection (r + 1) τ) (relTwist (r + 1) τ (-1 + n)) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have := (isRelativelyComparable_twist_succ_iff h (-1 + n)).mp ih
      have e : (-1 : ℤ) + n + 1 = -1 + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
  have hdown (n : ℕ) : IsRelativelyComparable (relProjection (r + 1) τ) (relTwist (r + 1) τ (-1 - n)) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      refine (isRelativelyComparable_twist_succ_iff h (-1 - ((n + 1 : ℕ) : ℤ))).mpr ?_
      have e : (-1 : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = -1 - n := by push_cast; ring
      rwa [e]
  rcases le_total (-1) d with hd | hd
  · have := hup (d + 1).toNat
    have e : (-1 : ℤ) + ((d + 1).toNat : ℤ) = d := by omega
    rwa [e] at this
  · have := hdown (-1 - d).toNat
    have e : (-1 : ℤ) - ((-1 - d).toNat : ℤ) = d := by omega
    rwa [e] at this

/-- XII.4.2 for a direct sum of copies of `𝒪(d)`. -/
theorem isRelativelyComparable_twist_unitBiproduct
    (h : ∀ d : ℤ, IsRelativelyComparable (relProjection r τ) (relTwist r τ d)) (k : ℕ) (d : ℤ) :
    IsRelativelyComparable (relProjection r τ)
      ((projectiveSpace.twistingBundle (Fin (r + 1)) (MvPolynomial τ ℂ)).twist
        (CohomologyAux.unitBiproduct (relProj r τ) k) d) := by
  let L := projectiveSpace.twistingBundle (Fin (r + 1)) (MvPolynomial τ ℂ)
  let G : Fin k → (relProj r τ).Modules := fun _ ↦ L.twist (CohomologyAux.unitModule (relProj r τ)) d
  have htot : ∑ j, biproduct.π G j ≫ biproduct.ι G j = 𝟙 (⨁ G) := biproduct.total
  let P : (relProj r τ).Modules := ⨁ G
  have h₁ : IsRelativelyComparable (relProjection r τ) P :=
    IsRelativelyComparable.of_total (relProjection r τ) (F := P) G (fun j ↦ biproduct.ι G j) (fun j ↦ biproduct.π G j) htot
      fun _ ↦ h d
  exact IsRelativelyComparable.of_iso _
    (L.twistBiproductIso d (fun _ : Fin k ↦ CohomologyAux.unitModule (relProj r τ))).symm h₁

/-- Serre's descending induction on the degree: if XII.4.2 holds for all `𝒪(d)`, it holds for all coherent modules. -/
theorem isRelativelyComparable_of_twist
    (h : ∀ d : ℤ, IsRelativelyComparable (relProjection r τ) (relTwist r τ d))
    (F : (relProj r τ).Modules) [F.IsCoherent] : IsRelativelyComparable (relProjection r τ) F := by
  refine (isRelativelyComparable_iff (relProjection r τ) F).mpr fun p ↦ ?_
  -- `key d` covers the degrees `p` with `r + 1 ≤ p + d`
  suffices key : ∀ d p, r + 1 ≤ p + d → ∀ G : (relProj r τ).Modules, G.IsCoherent →
      IsIso (relativeMap (relProjection r τ) G p) from key (r + 1) p (by omega) F ‹_›
  intro d
  induction d with
  | zero =>
    intro p hp G hG
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    exact isIso_relativeMap_of_isZero _ (isZero_rightDerived_relProjection_of_lt G q (by omega))
      (isZero_rightDerived_relProjection_an_of_lt G q (by omega))
  | succ d ih =>
    intro p hp G hG
    by_cases hpd : r + 1 ≤ p + d
    · exact ih p hpd G hG
    have hp1 : ∀ G' : (relProj r τ).Modules, G'.IsCoherent → IsIso (relativeMap (relProjection r τ) G' (p + 1)) :=
      fun G' hG' ↦ ih (p + 1) (by omega) G' hG'
    have hres (F' : (relProj r τ).Modules) (hF' : F'.IsCoherent) : ∃ S : ShortComplex (relProj r τ).Modules,
        S.ShortExact ∧ S.X₃ = F' ∧ S.X₁.IsCoherent ∧ IsRelativelyComparable (relProjection r τ) S.X₂ := by
      obtain ⟨m, k, π, hπ⟩ := projectiveSpace.exists_epi_twist (σ := Fin (r + 1)) (A := MvPolynomial τ ℂ)
        (projectiveSpace.IsStdFinite.of_isCoherent F')
      let S := ShortComplex.kernelSequence π
      have hS : S.ShortExact := CohomologyAux.shortExact_kernelSequence π
      have hX₂ : S.X₂.IsCoherent := ((projectiveSpace.IsStdFinite.unitBiproduct k).twist (-(m : ℤ))).isCoherent
      have hX₃ : S.X₃.IsCoherent := hF'
      exact ⟨S, hS, rfl, projectiveSpace.isCoherent_X₁_of_shortExact hS,
        isRelativelyComparable_twist_unitBiproduct h k (-(m : ℤ))⟩
    have hepi (F' : (relProj r τ).Modules) (hF' : F'.IsCoherent) : Epi (relativeMap (relProjection r τ) F' p) := by
      obtain ⟨S, hS, rfl, h₁, h₂⟩ := hres F' hF'
      have := hp1 S.X₁ h₁
      exact epi_relativeMap_X₃ (relProjection r τ) (S := S) hS p h₂ (hp1 S.X₁ h₁).epi_of_iso
    have hmono : Mono (relativeMap (relProjection r τ) G p) := by
      obtain ⟨S, hS, rfl, h₁, h₂⟩ := hres G hG
      exact mono_relativeMap_X₃ (relProjection r τ) (S := S) hS p h₂ (hepi S.X₁ h₁) (hp1 S.X₁ h₁).mono_of_iso
    have := hepi G hG
    exact isIso_of_mono_of_epi _

/-- XII.4.2 for the projection `ℙʳ × 𝔸^τ ⟶ 𝔸^τ` and every coherent module. -/
theorem isRelativelyComparable_relProjection (r : ℕ) :
    ∀ F : (relProj r τ).Modules, F.IsCoherent → IsRelativelyComparable (relProjection r τ) F := by
  induction r with
  | zero =>
    intro F hF p
    have := isFinite_relProjection_zero (τ := τ)
    have : F.IsQuasicoherent := hF.isQuasicoherent
    exact isIso_relativeComparison_of_isFinite (relProjection 0 τ) F p
  | succ r ih => exact fun F hF ↦ isRelativelyComparable_of_twist (isRelativelyComparable_relTwist_of_hyperplane ih) F

end SGA.SGA1.ExposeXII.RelativeProjective
