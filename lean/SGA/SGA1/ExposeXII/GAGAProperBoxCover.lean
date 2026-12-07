/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperBad

/-!
# SGA 1, Exposé XII, 4.4: boxes whose boundary consists of good points

Let `X` be proper over `ℂ`, `𝓕` a coherent analytic sheaf on `X^an`, and suppose that every coherent
analytic sheaf on every closed subscheme `Z ≠ X` is algebraic.

* Every point of `X^an` lies in a box `|s_k| < r`, where the `s_k` generate the functions on an
  affine
  open, such that the points with `|s_k| ≤ r` which are not in the box are good (`exists_box`). The
  bad values of the `s_k` are countable, so a radius `r` which avoids them exists.
* So there are finitely many such boxes which cover `X^an`, and a map `E^an → 𝓕`, `E` coherent,
  which
  is surjective at all points of their boundaries (`exists_boxes`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- The closed box `|s_k| ≤ r` in `V^an`. -/
def closedBox (V : X.affineOpens) {m : ℕ} (s : Fin m → Γ(X, V)) (r : ℝ) : Set (analyticSpace X) :=
  {x | ∃ h : (toScheme X).base x ∈ (V : X.Opens), ∀ k, ‖val (s k) x h‖ ≤ r}

lemma isCompact_closedBox' (V : X.affineOpens) {m : ℕ} (s : Fin m → Γ(X, V))
    (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s)) (r : ℝ) :
    IsCompact (closedBox V s r) := by
  have h := isCompact_closedBox V hs r
  have e : closedBox V s r = {x : analyticSpace X | ∃ h : (pointsHomeomorph X x).pt ∈ (V : X.Opens),
      ∀ k, ‖SchemePoints.value (s k) (pointsHomeomorph X x) h‖ ≤ r} := by
    ext x
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨by rwa [pt_pointsHomeomorph], hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨by rwa [pt_pointsHomeomorph] at h, hx⟩
  rw [e]
  exact h

lemma mem_discBox (V : X.affineOpens) {m : ℕ} (s : Fin m → Γ(X, V)) (r : ℝ) (x : analyticSpace X) :
    x ∈ discBox V s r ↔ ∃ h : (toScheme X).base x ∈ (V : X.Opens), ∀ k, ‖val (s k) x h‖ < r := by
  rw [mem_discBox_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [pt_pointsHomeomorph] at h, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [pt_pointsHomeomorph], hx⟩

lemma discBox_subset_closedBox (V : X.affineOpens) {m : ℕ} (s : Fin m → Γ(X, V)) (r : ℝ) :
    (discBox V s r : Set (analyticSpace X)) ⊆ closedBox V s r := fun x hx ↦ by
  obtain ⟨h, hx⟩ := (mem_discBox V s r x).mp hx
  exact ⟨h, fun k ↦ (hx k).le⟩

/-- Generators of the functions on an affine open, with the value zero at a given point. -/
lemma exists_generators (V : X.affineOpens) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ (V : X.Opens)) : ∃ (m : ℕ) (s : Fin m → Γ(X, V)),
      Function.Surjective (MvPolynomial.aeval (R := ℂ) s) ∧ ∀ k, val (s k) x hx = 0 := by
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ Γ(X, V))
  let t : Fin m → Γ(X, V) := fun k ↦ f (MvPolynomial.X k)
  have ht : f = MvPolynomial.aeval t := MvPolynomial.algHom_ext fun k ↦ by simp [t]
  let s : Fin m → Γ(X, V) := fun k ↦ t k - cstOn (V : X.Opens) (val (t k) x hx)
  refine ⟨m, s, ?_, fun k ↦ ?_⟩
  · rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    have h₁ : (⊤ : Subalgebra ℂ Γ(X, V)) = Algebra.adjoin ℂ (Set.range t) := by
      rw [Algebra.adjoin_range_eq_range_aeval, ← ht, eq_comm, AlgHom.range_eq_top]
      exact hf
    rw [h₁, Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    have h₂ : t k = s k + algebraMap ℂ Γ(X, V) (val (t k) x hx) := by
      simp only [s]
      rw [cstOn_eq]
      exact (sub_add_cancel _ _).symm
    rw [SetLike.mem_coe, h₂]
    exact add_mem (Algebra.subset_adjoin ⟨k, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  · rw [val_sub, val_cstOn (isAffineOpen V), sub_self]

/-- **A box with good boundary** around a given point. -/
theorem exists_box (hX : AllAlgebraicOnClosed X) (𝓕 : (analyticSpace X).Modules)
    [𝓕.IsFinitePresentation] (x₀ : analyticSpace X) :
    ∃ (V : X.affineOpens) (m : ℕ) (s : Fin m → Γ(X, V)) (r : ℝ),
      Function.Surjective (MvPolynomial.aeval (R := ℂ) s) ∧ x₀ ∈ discBox V s r ∧
        ∀ x ∈ closedBox V s r, x ∉ discBox V s r → GoodAt 𝓕 x := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((toScheme X).base x₀)) isOpen_univ
  obtain ⟨m, s, hs, hs0⟩ := exists_generators ⟨V, hV⟩ x₀ hxV
  choose D hD hDv using fun k ↦ exists_countable_value hX 𝓕 hV (s k)
  have hc : (⋃ k, (fun z : ℂ ↦ ‖z‖) '' D k).Countable :=
    Set.countable_iUnion fun k ↦ (hD k).image _
  obtain ⟨r, hr, hr0, -⟩ := (hc.dense_compl ℝ).exists_mem_open (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨V, hV⟩, m, s, r, hs, (mem_discBox _ s r x₀).mpr ⟨hxV, fun k ↦ ?_⟩, fun x hx hx' ↦ ?_⟩
  · rw [hs0, norm_zero]
    exact hr0
  · by_contra hbad
    obtain ⟨h, hle⟩ := hx
    refine hx' ((mem_discBox _ s r x).mpr ⟨h, fun k ↦ lt_of_le_of_ne (hle k) fun he ↦ hr ?_⟩)
    exact Set.mem_iUnion.mpr ⟨k, _, hDv k x h hbad, he⟩

/-- A box in an affine open of `X`. -/
structure Box (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] where
  /-- The affine open. -/
  V : X.affineOpens
  /-- The number of functions. -/
  m : ℕ
  /-- The functions. -/
  s : Fin m → Γ(X, V)
  /-- The radius. -/
  r : ℝ

/-- The open box. -/
abbrev Box.disc (B : Box X) : Opens (analyticSpace X) := discBox B.V B.s B.r

/-- The closed box. -/
abbrev Box.closed (B : Box X) : Set (analyticSpace X) := closedBox B.V B.s B.r

/-- The functions of the box generate the functions on the affine open. -/
def Box.Generates (B : Box X) : Prop := Function.Surjective (MvPolynomial.aeval (R := ℂ) B.s)

/-- **Finitely many boxes** cover `X^an`, and one map `E^an → 𝓕` is surjective at all points of
their
boundaries. -/
theorem exists_boxes (hX : AllAlgebraicOnClosed X) (𝓕 : (analyticSpace X).Modules)
    [𝓕.IsFinitePresentation] : ∃ (n : ℕ) (B : Fin n → Box X) (E : X.Modules) (_ : E.IsCoherent)
      (u : (analytification X).obj E ⟶ 𝓕), (∀ i, (B i).Generates) ∧ (∀ x, ∃ i, x ∈ (B i).disc) ∧
        ∀ i, ∀ x ∈ (B i).closed, x ∉ (B i).disc → Function.Surjective (stalkMap u x) := by
  choose V m s r hs hx₀ hgood using exists_box hX 𝓕
  let B : analyticSpace X → Box X := fun x ↦ ⟨V x, m x, s x, r x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : analyticSpace X ↦ ((B x).disc : Set (analyticSpace X))) (fun x ↦ (B x).disc.2)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx₀ x⟩)
  have hK : IsCompact (⋃ x ∈ t, (B x).closed \ ((B x).disc : Set (analyticSpace X))) :=
    t.isCompact_biUnion fun x _ ↦ (isCompact_closedBox' (V x) (s x) (hs x) (r x)).diff (B x).disc.2
  obtain ⟨E, hE, u, hu⟩ := exists_hom_of_isCompact 𝓕 hK fun x hx ↦ by
    obtain ⟨y, -, hxy, hxy'⟩ := Set.mem_iUnion₂.mp hx
    exact hgood y x hxy hxy'
  refine ⟨t.card, fun i ↦ B (t.equivFin.symm i), E, hE, u, fun i ↦ hs _, fun x ↦ ?_,
    fun i x hx hx' ↦ hu x (Set.mem_iUnion₂.mpr ⟨_, (t.equivFin.symm i).2, hx, hx'⟩)⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
