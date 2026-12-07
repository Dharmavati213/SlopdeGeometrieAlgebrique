/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperBoxes
import SGA.SGA1.ExposeXII.GAGACartanSerre
import SGA.Foundations.Analytic.CartanSerreOne
import SGA.Foundations.Analytic.FrechetSheafCechAll
import SGA.Foundations.Cohomology.ProperFiniteness

/-!
# SGA 1, Exposé XII, §4: the cohomology of `F^an` is finite-dimensional

For `X` proper over `ℂ` and `F` a coherent `𝒪_X`-module, `H^q(X^an, F^an)` is a finite-dimensional
complex vector space for every `q` (`finite_H'_analytification`). This is the theorem of Cartan and
Serre for the sheaves `F^an`, in all degrees; for arbitrary coherent analytic sheaves only
the degree `1` is proved (`AnalyticGeometry.cartanSerreFinitenessOneStatement`).

Proof: cover `X` by finitely many affine opens `Uᵢ` with generators `s_{ik}` of `Γ(X, Uᵢ)`, and let
`Bᵢ(r) ⊆ X^an` be the box `|s_{ik}| < r`. For `r` large the `Bᵢ(r)` cover the compact space
`X^an`; `closure Bᵢ(r) ⊆ Bᵢ(r + 1)`; and finite intersections of the `Bᵢ(r)` are boxes of the
intersections of the `Uᵢ`, so the covers are Leray covers for `F^an` by Theorem B on boxes
(`subsingleton_H'_analyticBox`). The argument of Cartan and Serre
(`TopCat.Sheaf.SectionFunctionals.module_finite_H'`) applies.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open SchemePoints LocallyRingedSpace.Modules

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

section Disc

variable (V : X.affineOpens) {m : ℕ} (s : Fin m → Γ(X, V))

/-- The box `|s_k| < r`. -/
abbrev discBox (r : ℝ) : Opens (analyticSpace X) := analyticBox V s fun _ ↦ .disc r

lemma mem_discBox_iff (r : ℝ) (x : analyticSpace X) : x ∈ discBox V s r ↔
    ∃ h : (pointsHomeomorph X x).pt ∈ (V : X.Opens),
      ∀ k, ‖SchemePoints.value (s k) (pointsHomeomorph X x) h‖ < r := by
  refine (mem_analyticBox_iff s _ x).trans (exists_congr fun h ↦ forall_congr' fun k ↦ ?_)
  exact mem_ball_zero_iff

lemma discBox_mono {r r' : ℝ} (h : r ≤ r') : discBox V s r ≤ discBox V s r' := by
  intro x hx
  obtain ⟨hV, hx⟩ := (mem_discBox_iff V s r x).mp hx
  exact (mem_discBox_iff V s r' x).mpr ⟨hV, fun k ↦ (hx k).trans_le h⟩

/-- Every point of `φ⁻¹(V)` lies in a box. -/
lemma exists_nat_mem_discBox (x : analyticSpace X)
    (h : (pointsHomeomorph X x).pt ∈ (V : X.Opens)) : ∃ n : ℕ, x ∈ discBox V s n := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (∑ k, ‖SchemePoints.value (s k) (pointsHomeomorph X x) h‖)
  refine ⟨n, (mem_discBox_iff V s n x).mpr ⟨h, fun k ↦ lt_of_le_of_lt ?_ hn⟩⟩
  exact Finset.single_le_sum (f := fun k ↦ ‖SchemePoints.value (s k) (pointsHomeomorph X x) h‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- The value of `a ∈ Γ(X, V)` at the point of a chart. -/
lemma schemePointsValue_chart_self (a : Γ(X, V)) (χ : Points ℂ Γ(X, V))
    (h : (SchemePoints.chart (isAffineOpen V) χ).pt ∈ (V : X.Opens)) :
    SchemePoints.value a (SchemePoints.chart (isAffineOpen V) χ) h = χ a := by
  have h₂ : X.presheaf.map (homOfLE (le_refl (V : X.Opens))).op a = a :=
    ConcreteCategory.congr_hom (X.presheaf.map_id (op (V : X.Opens))) _
  rw [SchemePoints.value_chart (isAffineOpen V) (le_refl (V : X.Opens)), h₂]

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- The closed box in `X(ℂ)` is the image of a closed box in `Spec(Γ(X, V))(ℂ)`. -/
lemma closedBox_eq_image (r : ℝ) :
    {p : SchemePoints ℂ X | ∃ h : p.pt ∈ (V : X.Opens), ∀ k, ‖SchemePoints.value (s k) p h‖ ≤ r} =
      SchemePoints.chart (isAffineOpen V) '' {χ | ∀ k, ‖χ (s k)‖ ≤ r} := by
  ext p
  constructor
  · rintro ⟨h, hp⟩
    obtain ⟨χ, rfl⟩ := SchemePoints.exists_chart_eq (K := ℂ) (isAffineOpen V) p h
    refine ⟨χ, fun k ↦ ?_, rfl⟩
    have := hp k
    rwa [schemePointsValue_chart_self] at this
  · rintro ⟨χ, hχ, rfl⟩
    refine ⟨SchemePoints.pt_chart (isAffineOpen V) χ, fun k ↦ ?_⟩
    rw [schemePointsValue_chart_self]
    exact hχ k

variable {s} in
omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
lemma isCompact_closedBox_points
    (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s)) (r : ℝ) :
    IsCompact {χ : Points ℂ Γ(X, V) | ∀ k, ‖χ (s k)‖ ≤ r} := by
  have hK := (Points.isClosedEmbedding_coords hs).isCompact_preimage
    (isCompact_univ_pi fun _ : Fin m ↦ isCompact_closedBall (0 : ℂ) r)
  have e : {χ : Points ℂ Γ(X, V) | ∀ k, ‖χ (s k)‖ ≤ r} =
      Points.coords (MvPolynomial.aeval (R := ℂ) s) ⁻¹'
        Set.univ.pi fun _ ↦ Metric.closedBall 0 r := by
    ext χ
    have hc : ∀ k, Points.coords (MvPolynomial.aeval (R := ℂ) s) χ k = χ (s k) := fun k ↦
      congrArg χ (MvPolynomial.aeval_X s k)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, mem_closedBall_zero_iff, hc]
  rw [e]
  exact hK

variable {s} in
/-- If the `s_k` generate `Γ(X, V)`, the closed box `|s_k| ≤ r` is compact. -/
lemma isCompact_closedBox (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s)) (r : ℝ) :
    IsCompact {x : analyticSpace X | ∃ h : (pointsHomeomorph X x).pt ∈ (V : X.Opens),
      ∀ k, ‖SchemePoints.value (s k) (pointsHomeomorph X x) h‖ ≤ r} := by
  have h₁ : IsCompact {p : SchemePoints ℂ X | ∃ h : p.pt ∈ (V : X.Opens),
      ∀ k, ‖SchemePoints.value (s k) p h‖ ≤ r} := by
    rw [closedBox_eq_image]
    exact (isCompact_closedBox_points V hs r).image
      (SchemePoints.continuous_chart (isAffineOpen V))
  exact (pointsHomeomorph X).isCompact_preimage.mpr h₁

variable {s} in
/-- `closure B(r) ⊆ B(r')` for `r < r'`. -/
lemma closure_discBox_subset (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s))
    {r r' : ℝ} (h : r < r') :
    closure (discBox V s r : Set (analyticSpace X)) ⊆ discBox V s r' := by
  refine (closure_minimal (fun x hx ↦ ?_) (isCompact_closedBox V hs r).isClosed).trans
    fun x hx ↦ ?_
  · obtain ⟨hV, hx⟩ := (mem_discBox_iff V s r x).mp hx
    exact ⟨hV, fun k ↦ (hx k).le⟩
  · obtain ⟨hV, hx⟩ := hx
    exact (mem_discBox_iff V s r' x).mpr ⟨hV, fun k ↦ (hx k).trans_lt h⟩

end Disc

section Cover

variable {n : ℕ} (U : Fin n → X.affineOpens)
  (hU : ∀ {m : ℕ} (x : Fin (m + 1) → Fin n),
    IsAffineOpen (TopCat.Presheaf.cechOpen (fun i ↦ (U i : X.Opens)) x))
  {m : Fin n → ℕ} (s : ∀ i, Fin (m i) → Γ(X, U i))

include hU in
/-- The covers by boxes are Leray covers for `F^an`, `F` coherent. -/
theorem isLerayAcyclic_discBox (F : X.Modules) [F.IsCoherent] (r : ℝ) :
    TopCat.Sheaf.IsLerayAcyclic (fun i ↦ discBox (U i) (s i) r)
      ((analytification X).obj F).toAbSheaf := by
  refine ⟨fun {p} x q ↦ ?_⟩
  let W : X.affineOpens := ⟨TopCat.Presheaf.cechOpen (fun i ↦ (U i : X.Opens)) x, hU x⟩
  have hW : ∀ a, (W : X.Opens) ≤ U (x a) := fun a ↦
    TopCat.Presheaf.cechOpen_le (fun i ↦ (U i : X.Opens)) x a
  let f : (Σ a : Fin (p + 1), Fin (m (x a))) → Γ(X, W) := fun t ↦
    X.presheaf.map (homOfLE (hW t.1)).op (s (x t.1) t.2)
  have h := subsingleton_H'_analyticBox f (fun _ ↦ .disc r) F q
  suffices e : TopCat.Presheaf.cechOpen (fun i ↦ discBox (U i) (s i) r) x =
      analyticBox W f fun _ ↦ .disc r by
    rw [e]
    exact h
  refine Opens.ext (Set.ext fun y ↦ ?_)
  have h₁ : y ∈ TopCat.Presheaf.cechOpen (fun i ↦ discBox (U i) (s i) r) x ↔
      ∀ a, y ∈ discBox (U (x a)) (s (x a)) r := by
    rw [← SetLike.mem_coe, TopCat.Presheaf.cechOpen, Opens.coe_iInf]
    exact Set.mem_iInter
  have h₂ : (pointsHomeomorph X y).pt ∈ (W : X.Opens) ↔
      ∀ a, (pointsHomeomorph X y).pt ∈ (U (x a) : X.Opens) := by
    rw [← SetLike.mem_coe]
    change _ ∈ ((TopCat.Presheaf.cechOpen (fun i ↦ (U i : X.Opens)) x : X.Opens) : Set X) ↔ _
    rw [TopCat.Presheaf.cechOpen, Opens.coe_iInf]
    exact Set.mem_iInter
  refine h₁.trans (Iff.trans ?_ (mem_analyticBox_iff f _ y).symm)
  constructor
  · intro hy
    choose hV hval using fun a ↦ (mem_discBox_iff _ _ _ _).mp (hy a)
    refine ⟨h₂.mpr hV, fun t ↦ ?_⟩
    rw [SchemePoints.value_res]
    exact mem_ball_zero_iff.mpr (hval t.1 t.2)
  · rintro ⟨hy, hval⟩ a
    refine (mem_discBox_iff _ _ _ _).mpr ⟨h₂.mp hy a, fun k ↦ ?_⟩
    have := hval ⟨a, k⟩
    rw [SchemePoints.value_res] at this
    exact mem_ball_zero_iff.mp this

end Cover

end AnalyticGluing

namespace AnalyticGluing

open SchemePoints LocallyRingedSpace.Modules

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- **Cartan–Serre for `F^an`, in every degree**: for `X` proper over `ℂ`, `F` coherent and `q ≥ 0`,
`H^q(X^an, F^an)` is a finite-dimensional complex vector space (for the `ℂ`-structure of
`X^an → X → Spec ℂ`). -/
theorem finite_H'_analytification (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    letI := cohomologyModule (LocallyRingedSpace.structureRingHom (structureMorphism X))
      ((analytification X).obj F) q ⊤
    Module.Finite ℂ (((analytification X).obj F).toAbSheaf.H' q ⊤) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
  have : IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X)) :=
    CohomologyAux.isAffineHom_diagonal_of_isSeparated (X ↘ Spec (.of ℂ))
  obtain ⟨n, U₀, hcov, hU₀⟩ := CohomologyAux.exists_cechCover X
  have hU₁ : ∀ i, IsAffineOpen (U₀ i) := fun i ↦ by
    have h := hU₀ (fun _ : Fin 1 ↦ i)
    have e : TopCat.Presheaf.cechOpen U₀ (fun _ : Fin 1 ↦ i) = U₀ i :=
      le_antisymm (TopCat.Presheaf.cechOpen_le U₀ (fun _ : Fin 1 ↦ i) 0) (le_iInf fun _ ↦ le_rfl)
    rwa [e] at h
  let U : Fin n → X.affineOpens := fun i ↦ ⟨U₀ i, hU₁ i⟩
  have hft : ∀ i, Algebra.FiniteType ℂ Γ(X, U i) := fun i ↦
    have : Algebra.FinitePresentation ℂ Γ(X, U i) := finitePresentation_sections X (U i)
    inferInstance
  choose m g hg using fun i ↦ Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (hft i)
  let s : ∀ i, Fin (m i) → Γ(X, U i) := fun i k ↦ g i (MvPolynomial.X k)
  have hs : ∀ i, Function.Surjective (MvPolynomial.aeval (R := ℂ) (s i)) := fun i ↦ by
    have : MvPolynomial.aeval (s i) = g i := by
      ext k
      simp [s]
    rw [this]
    exact hg i
  -- a radius
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover
    (fun N : ℕ ↦ ⋃ i, (discBox (U i) (s i) N : Set (analyticSpace X)))
    (fun N ↦ isOpen_iUnion fun i ↦ (discBox (U i) (s i) N).isOpen)
    (fun x _ ↦ by
      have hx : (pointsHomeomorph X x).pt ∈ ⨆ i, U₀ i := by rw [hcov]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      obtain ⟨N, hN⟩ := exists_nat_mem_discBox (U i) (s i) x hi
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨i, hN⟩⟩)
    (Monotone.directed_le fun N N' h ↦ Set.iUnion_mono fun i ↦
      discBox_mono (U i) (s i) (Nat.cast_le.mpr h))
  have hcover : ∀ r : ℝ, (N : ℝ) ≤ r → ⨆ i, discBox (U i) (s i) r = ⊤ := fun r hr ↦ by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hN (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨i, discBox_mono _ _ hr hi⟩
  -- the Fréchet topologies
  set M := (analytification X).obj F
  have : SheafOfModules.IsFinitePresentation.{0} M := isFinitePresentation_analytification F
  have hX : IsAnalyticSpaceOver ℂ (analyticSpace X) (structureMorphism X) :=
    isAnalyticSpaceOver_analyticSpace
  let := sectionsComplexModule (structureMorphism X) M
  let := cohomologyModule (LocallyRingedSpace.structureRingHom (structureMorphism X)) M q ⊤
  set J := jetFunctionals (structureMorphism X) hX.isAnalyticSpace M
  have : CompactSpace ↑↑(analyticSpace X).toPresheafedSpace := compactSpace_analyticSpace (X := X)
  have : SecondCountableTopology ↑↑(analyticSpace X).toPresheafedSpace :=
    secondCountableTopology_of_isAnalyticSpace hX.isAnalyticSpace
  have hpair := exists_jet_pair hX M
  have hall : ∀ W, J.HasAdmissible W := J.hasAdmissible_of_basis fun x O hx ↦ by
    obtain ⟨P, P', h, hxP', hPO, -, -, hP', -⟩ := hpair x O hx
    exact ⟨P', hxP', h.trans hPO, hP'⟩
  refine J.module_finite_H' hall (fun h ↦ J.continuous_resSec (hall _) (hall _) h)
    (fun h hcl ↦ J.isCompactOperator_resSec_of_closure_subset hall (fun x O hx ↦ ?_) h
      isClosed_closure.isCompact hcl)
    (U := fun i ↦ discBox (U i) (s i) (N + 1)) (V := fun i ↦ discBox (U i) (s i) N)
    (fun i ↦ discBox_mono _ _ (by simp))
    (fun i ↦ closure_discBox_subset (U i) (hs i) (by simp))
    (hcover _ (by simp)) (hcover _ le_rfl)
    (isLerayAcyclic_discBox U hU₀ s F _) (isLerayAcyclic_discBox U hU₀ s F _) q
    (fun c ↦ M.smulHom (LocallyRingedSpace.structureRingHom (structureMorphism X) c))
    (fun c W x ↦ smulHom_structureRingHom_app (structureMorphism X) M c x) fun c y ↦ rfl
  obtain ⟨P, P', h, hxP', hPO, -, -, -, hc, -⟩ := hpair x O hx
  exact ⟨P, P', h, hxP', hPO, hc⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
