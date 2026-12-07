/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentFrechetOpen
import SGA.SGA1.ExposeXII.GAGAProperBoxes
import SGA.SGA1.ExposeXII.HigherDirectImages
import SGA.SGA1.ExposeXII.RelativeCharts

/-!
# SGA 1, XII.4.2: vanishing over boxes in affine space

Let `f : X ⟶ 𝔸^τ` be a morphism of `ℂ`-schemes. The open boxes form a basis of `(𝔸^τ)^an` (`isBasis_baseBoxes`). For an
affine open set `V ⊆ X` and a box `B`, the part of `V^an` over `B` is a box in `X`, so Theorem B applies to it
(`subsingleton_H'_over_baseBox`). It follows that `Rᵖ f^an_* (F^an) = 0` for `F` coherent and `p ≥ n`, if `X` has a
cover by `n` affine open sets whose intersections are affine (`isZero_rightDerived_analyticMap_of_cover`).
-/

noncomputable section

open CategoryTheory Limits Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open SchemePoints AffineAnalytification LocallyRingedSpace.Modules

attribute [local instance] specOver sectionsAlgebra finitePresentation_sections

section Boxes

variable {τ : Type} [Fintype τ]

/-- The coordinate `y_t` of `𝔸^τ`. -/
abbrev baseCoord (t : τ) : Γ(Spec (polyRing τ), affineSpaceTop τ) := affineSpaceCoord τ (MvPolynomial.X t)

/-- The open box in `(𝔸^τ)^an` with the factors `κ t`. -/
abbrev baseBox (κ : τ → FactorKind) : Opens (analyticSpace (Spec (polyRing τ))) :=
  affineBox κ (affineSpaceTop τ) (affineSpaceCoord τ)

variable (τ) in
/-- The open boxes whose factors are rectangles. -/
def baseBoxes : Set (Opens (analyticSpace (Spec (polyRing τ)))) :=
  Set.range fun ab : (τ → ℂ) × (τ → ℂ) ↦ baseBox fun t ↦ .rect (ab.1 t) (ab.2 t)

variable (τ) in
/-- The open boxes form a basis of `(𝔸^τ)^an`. -/
theorem isBasis_baseBoxes : Opens.IsBasis (baseBoxes τ) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ?_
  obtain ⟨w, rfl⟩ := exists_affineChart_base_eq (affineSpaceTop τ) (affineSpaceCoord τ) x trivial
  let W : Opens (TopCat.of (τ → ℂ)) :=
    (Opens.map (affineChart (affineSpaceTop τ) (affineSpaceCoord τ)).base).obj U
  obtain ⟨a, b, hwab, hab⟩ := exists_openBox_mem_subset W.2 (show w ∈ W from hx)
  refine ⟨_, ⟨(a, b), rfl⟩, ⟨w, hwab, rfl⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  exact hab hw'

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] (f : X ⟶ Spec (polyRing τ)) [f.IsOver (Spec (.of ℂ))]

/-- The coordinates of `𝔸^τ`, as functions on an open subset of `X`. -/
def pulledCoord (V : X.Opens) (t : τ) : Γ(X, V) :=
  X.presheaf.map (homOfLE (show V ≤ f ⁻¹ᵁ (affineSpaceTop τ : (Spec (polyRing τ)).Opens) from fun _ _ ↦ trivial)).op
    (f.app (affineSpaceTop τ : (Spec (polyRing τ)).Opens) (baseCoord t))

omit [Fintype τ] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
lemma value_pulledCoord (V : X.Opens) (t : τ) (p : SchemePoints ℂ X) (hp : p.pt ∈ V)
    (h : (SchemePoints.map f p).pt ∈ (affineSpaceTop τ : (Spec (polyRing τ)).Opens)) :
    SchemePoints.value (pulledCoord f V t) p hp = SchemePoints.value (baseCoord t) (SchemePoints.map f p) h := by
  refine (SchemePoints.value_res _ _ p hp).trans ?_
  exact (SchemePoints.value_map f (baseCoord t) p h).symm

lemma mem_baseBox_iff (κ : τ → FactorKind) (x : analyticSpace X) (V : X.Opens)
    (hx : (pointsHomeomorph X x).pt ∈ V) :
    (analyticMap f).base x ∈ baseBox κ ↔
      ∀ t, SchemePoints.value (pulledCoord f V t) (pointsHomeomorph X x) hx ∈ (κ t).domain := by
  have e := pointsHomeomorph_analyticMap f x
  refine (mem_affineBox_iff κ (affineSpaceTop τ) (affineSpaceCoord τ) _ trivial).trans (forall_congr' fun t ↦ ?_)
  have hm : (SchemePoints.map f (pointsHomeomorph X x)).pt ∈ (affineSpaceTop τ : (Spec (polyRing τ)).Opens) := trivial
  have h₁ := schemePointsValue_congr (baseCoord t) e trivial
  have h₂ := value_pulledCoord f V t (pointsHomeomorph X x) hx hm
  exact iff_of_eq (congrArg (· ∈ (κ t).domain) (h₁.trans h₂.symm))

/-- The part of `X^an` over a box of `𝔸^τ`. -/
abbrev overBox (κ : τ → FactorKind) : Opens (analyticSpace X) := (Opens.map (analyticMap f).base).obj (baseBox κ)

/-- The part of `V^an` over a box, for `V` affine, is a box of `X`. -/
lemma analyticBox_pulledCoord (V : X.affineOpens) (κ : τ → FactorKind) :
    analyticBox V (pulledCoord f (V : X.Opens)) κ =
      (Opens.map (toScheme X).base).obj (V : X.Opens) ⊓ overBox f κ := by
  ext x
  have hpt : (pointsHomeomorph X x).pt = (toScheme X).base x := pt_pointsHomeomorph x
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨?_, (mem_baseBox_iff f κ x (V : X.Opens) h).mpr hx⟩
    rw [hpt] at h
    exact h
  · rintro ⟨h, hx⟩
    have h' : (pointsHomeomorph X x).pt ∈ (V : X.Opens) := by
      rw [hpt]
      exact h
    exact ⟨h', (mem_baseBox_iff f κ x (V : X.Opens) h').mp hx⟩

/-- Theorem B over a box: `H^q = 0` on the part of `V^an` over a box, for `V` affine and `q > 0`. -/
theorem subsingleton_H'_over_baseBox (V : X.affineOpens) (κ : τ → FactorKind) (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    Subsingleton (((modulesAn X).obj F).toAbSheaf.H' (q + 1)
      ((Opens.map (toScheme X).base).obj (V : X.Opens) ⊓ overBox f κ)) := by
  rw [← analyticBox_pulledCoord]
  exact subsingleton_H'_analyticBox (pulledCoord f (V : X.Opens)) κ F q

variable {n : ℕ} (U : Fin n → X.Opens) (hU : ⨆ i, U i = ⊤)
  (hUa : ∀ {m : ℕ} (x : Fin (m + 1) → Fin n), IsAffineOpen (TopCat.Presheaf.cechOpen U x))

lemma cechOpen_overBox (κ : τ → FactorKind) {m : ℕ} (x : Fin (m + 1) → Fin n) :
    TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (toScheme X).base).obj (U i) ⊓ overBox f κ) x =
      (Opens.map (toScheme X).base).obj (TopCat.Presheaf.cechOpen U x) ⊓ overBox f κ := by
  rw [← TopCat.Presheaf.cechOpen_map]
  ext t
  simp only [SetLike.mem_coe, Opens.mem_inf, RelativeCharts.mem_cechOpen_iff]
  exact ⟨fun h ↦ ⟨fun a ↦ (h a).1, (h 0).2⟩, fun h a ↦ ⟨h.1 a, h.2⟩⟩

include hUa in
lemma subsingleton_H'_cechOpen_overBox (κ : τ → FactorKind) (F : X.Modules) [F.IsCoherent] {m : ℕ}
    (x : Fin (m + 1) → Fin n) (q : ℕ) :
    Subsingleton (((modulesAn X).obj F).toAbSheaf.H' (q + 1)
      (TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (toScheme X).base).obj (U i) ⊓ overBox f κ) x)) := by
  rw [cechOpen_overBox]
  exact subsingleton_H'_over_baseBox f ⟨_, hUa x⟩ κ F q

include hU hUa in
/-- If `X` has a cover by `n` affine open sets with affine intersections, then `Hᵖ = 0` over a box for `p ≥ n`. -/
theorem subsingleton_H'_overBox (κ : τ → FactorKind) (F : X.Modules) [F.IsCoherent] (p : ℕ) (hp : n ≤ p + 1) :
    Subsingleton (((modulesAn X).obj F).toAbSheaf.H' (p + 1) (overBox f κ)) := by
  let W : Fin n → Opens (analyticSpace X) := fun i ↦ (Opens.map (toScheme X).base).obj (U i) ⊓ overBox f κ
  have h := (TopCat.Sheaf.cechComplex_exactAt_iff_subsingleton_H' W p
    ((modulesAn X).obj F).toAbSheaf fun x q ↦ subsingleton_H'_cechOpen_overBox f U hUa κ F x q).mp
    (TopCat.Presheaf.cechComplex_exactAt_of_card_le _ W hp (Nat.succ_pos p))
  have hW : ⨆ i, W i = overBox f κ := by
    have h₁ : ⨆ i, (Opens.map (toScheme X).base).obj (U i) = ⊤ := TopCat.Sheaf.iSup_map_eq_top (toScheme X).base hU
    change ⨆ i, (Opens.map (toScheme X).base).obj (U i) ⊓ overBox f κ = _
    rw [← iSup_inf_eq, h₁, top_inf_eq]
  rwa [hW] at h

include hU hUa in
/-- If `X` has a cover by `n` affine open sets with affine intersections, then `Rᵖ f^an_* (F^an) = 0` for `p ≥ n`,
`p > 0`. -/
theorem isZero_rightDerived_analyticMap_of_cover (F : X.Modules) [F.IsCoherent] (p : ℕ) (hp : n ≤ p + 1) :
    IsZero (((pushforward (analyticMap f)).rightDerived (p + 1)).obj ((modulesAn X).obj F)) := by
  refine isZero_rightDerived_pushforward_of_basis (analyticMap f) (isBasis_baseBoxes τ) p _ ?_
  rintro _ ⟨ab, rfl⟩ q hq
  exact subsingleton_H'_overBox f U hU hUa _ F q (by omega)

end Boxes

end SGA.SGA1.ExposeXII.AnalyticGluing
