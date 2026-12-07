/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.CurveGenus
import SGA.SGA1.ExposeXI.UnirationalCurves
import SGA.SGA1.ExposeXII.RiemannHigherNormal
import SGA.SGA1.ExposeXIII.CurveLoopNeighbourhood
import SGA.SGA1.ExposeXIII.CurveSurfaceGroupReorder

/-!
# SGA 1, XIII.2.12 over the complex numbers

Let `X` be a proper smooth connected curve over `ℂ`, of genus `g`, let `a₁, …, aₙ` be distinct
closed points of `X`, and `U = X ∖ {a₁, …, aₙ}`.

* `tameCurvePrimeToPConclusion_complex`: `π₁(U)` is the profinite group with generators `xᵢ, yᵢ`
  (`i < g`) and `σⱼ` (`j < n`) and the only relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and `σⱼ` generates an
  inertia group at `aⱼ`.

Proof, as in SGA. The group `π₁(U(ℂ))` has such a presentation, where `σⱼ` is a loop around `aⱼ`
(`Complex.BranchedCoveringOfSphere.exists_presentation`). The group `π₁(U)` is its profinite
completion, by Riemann's existence theorem (XII.5.1). The loop `σⱼ` generates an inertia group
(`inertiaLoopComparisonStatement`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Topology Set Complex OnePoint

namespace FundamentalGroup

/-- A loop is a loop around `s` if its image by a homeomorphism is one. -/
theorem IsLoopAround.of_mapHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : X → ℂ} {j' : Y → ℂ} (e : X ≃ₜ Y) (hj : ∀ x, j' (e x) = j x) {s : ℂ} {x : X}
    {τ : FundamentalGroup X x} (h : IsLoopAround j' s (mapHomeomorph e x τ)) :
    IsLoopAround j s τ := by
  obtain ⟨r, hr, κ, hκ, δ, hδ⟩ := h
  let κ' : C(↥(Metric.closedBall s r \ {s}), X) := ⟨e.symm ∘ κ, e.symm.continuous.comp κ.continuous⟩
  let δ' : Path x (κ' ⟨s + r, Complex.add_ofReal_mem_closedBall_diff hr⟩) :=
    (δ.map e.symm.continuous).cast (e.symm_apply_apply x).symm rfl
  refine ⟨r, hr, κ', fun z ↦ ?_, δ', (mapHomeomorph e x).injective ?_⟩
  · rw [← hj]
    change j' (e (e.symm (κ z))) = z
    rw [e.apply_symm_apply, hκ]
  · rw [hδ]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t ↦ ?_))
    change _ = e _
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (e.apply_symm_apply _).symm
    · exact (e.apply_symm_apply _).symm
    · exact (e.apply_symm_apply _).symm

end FundamentalGroup

namespace Complex.BranchedCoveringOfSphere

/-- We can add points to the branch locus of a branched covering of the sphere. -/
theorem exists_superset {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [LocallyPathConnectedSpace Y] {p : Y → OnePoint ℂ} (D : BranchedCoveringOfSphere Y p)
    (hP : ∀ y : Y, SGA.SGA1.ExposeXII.HasConnectedPuncturedNhds y) {B : Finset (OnePoint ℂ)}
    (hB : D.B ⊆ B) : ∃ D' : BranchedCoveringOfSphere Y p, D'.B = B := by
  have hopen : IsOpen ((↑D.B : Set (OnePoint ℂ))ᶜ) := D.B.finite_toSet.isClosed.isOpen_compl
  have h1 : IsCoveringMapOn p ((↑D.B : Set (OnePoint ℂ))ᶜ) :=
    IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hopen (hopen.preimage D.continuous)
      D.isCoveringMap
  have h2 : IsCoveringMapOn p ((↑B : Set (OnePoint ℂ))ᶜ) :=
    h1.mono (compl_subset_compl.mpr (Finset.coe_subset.mpr hB))
  obtain ⟨D', hD', -⟩ := SGA.SGA1.ExposeX.exists_branchedCoveringOfSphere D.continuous B D.d
    h2.isCoveringMap_restrictPreimage (fun z hz ↦ D.card_fibre z fun h ↦ hz (hB h))
    D.finite_fibre fun y _ ↦ hP y
  exact ⟨D', hD'⟩

end Complex.BranchedCoveringOfSphere

namespace SGA.SGA1.ExposeXIII

open ExposeXII ExposeV

section Group

/-- A presentation by the surface relation, read on homomorphisms. -/
theorem surface_relation_of_presentation {G : Type} [Group G] {g n : ℕ} {a b : Fin g → G}
    {c : Fin n → G} {h : ∀ r ∈ ({surfaceRelator g n} : Set (FreeGroup _)),
      FreeGroup.lift (Sum.elim (Sum.elim a b) c) r = 1}
    (hbij : Function.Bijective (PresentedGroup.toGroup h)) :
    surfaceWord a b c = 1 ∧
    Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range c) = ⊤ ∧
    ∀ (H : Type) [Group H] (a' b' : Fin g → H) (c' : Fin n → H), surfaceWord a' b' c' = 1 →
      ∃ f : G →* H, ⇑f ∘ a = a' ∧ ⇑f ∘ b = b' ∧ ⇑f ∘ c = c' := by
  have hrel (H : Type) [Group H] (a' b' : Fin g → H) (c' : Fin n → H) :
      FreeGroup.lift (Sum.elim (Sum.elim a' b') c') (surfaceRelator g n) =
        surfaceWord a' b' c' := lift_surfaceRelator a' b' c'
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrel]
    exact h _ rfl
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨z, rfl⟩ := hbij.2 y
    obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ z
    change FreeGroup.lift _ z ∈ _
    have hle : (FreeGroup.lift (Sum.elim (Sum.elim a b) c)).range ≤
        Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range c) := by
      refine FreeGroup.range_lift_le ?_
      rintro _ ⟨(i | i) | i, rfl⟩
      · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
    exact hle ⟨z, rfl⟩
  · intro H _ a' b' c' hc'
    have h' : ∀ r ∈ ({surfaceRelator g n} : Set (FreeGroup _)),
        FreeGroup.lift (Sum.elim (Sum.elim a' b') c') r = 1 := by
      rintro r rfl
      rw [hrel, hc']
    let E := MulEquiv.ofBijective _ hbij
    have key (i) : E.symm (Sum.elim (Sum.elim a b) c i) = PresentedGroup.of i := by
      rw [MulEquiv.symm_apply_eq]
      exact (PresentedGroup.toGroup.of h (x := i)).symm
    refine ⟨(PresentedGroup.toGroup h').comp E.symm.toMonoidHom, ?_, ?_, ?_⟩
    · funext i
      change PresentedGroup.toGroup h' (E.symm (Sum.elim (Sum.elim a b) c (.inl (.inl i)))) = a' i
      rw [key]
      exact PresentedGroup.toGroup.of h'
    · funext i
      change PresentedGroup.toGroup h' (E.symm (Sum.elim (Sum.elim a b) c (.inl (.inr i)))) = b' i
      rw [key]
      exact PresentedGroup.toGroup.of h'
    · funext i
      change PresentedGroup.toGroup h' (E.symm (Sum.elim (Sum.elim a b) c (.inr i))) = c' i
      rw [key]
      exact PresentedGroup.toGroup.of h'

/-- If an inertia group at `x̄` and an element `σ` generate the same closed subgroup modulo the
kernel of `π₁ → π₁^L`, the same is true for any conjugate of `σ`. -/
theorem exists_isInertiaSubgroupAt_conj {X : Scheme.{0}} {U : X.Opens} {Ω₀ : Type} [Field Ω₀]
    [IsSepClosed Ω₀] {xb : Spec (.of Ω₀) ⟶ X} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    {ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})} {L : Set ℕ} {σ : etaleFundamentalGroup Ω ξ}
    (h : ∃ H : Subgroup (etaleFundamentalGroup Ω ξ), IsInertiaSubgroupAt U xb ξ H ∧
      (H ⊔ proLKernel L _).topologicalClosure =
        (Subgroup.zpowers σ ⊔ proLKernel L _).topologicalClosure)
    (γ : etaleFundamentalGroup Ω ξ) :
    ∃ H : Subgroup (etaleFundamentalGroup Ω ξ), IsInertiaSubgroupAt U xb ξ H ∧
      (H ⊔ proLKernel L _).topologicalClosure =
        (Subgroup.zpowers (γ * σ * γ⁻¹) ⊔ proLKernel L _).topologicalClosure := by
  obtain ⟨H, hH, hHσ⟩ := h
  let ψ := etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω (s := ξ) (s' := ξ) γ
  refine ⟨H.map (ψ : _ →* _), hH.map_path γ, ?_⟩
  have hK := map_proLKernel_of_continuousMulEquiv (L := L) ψ
  have e₁ := map_topologicalClosure_of_continuousMulEquiv ψ (H ⊔ proLKernel L _)
  have e₂ := map_topologicalClosure_of_continuousMulEquiv ψ (Subgroup.zpowers σ ⊔ proLKernel L _)
  rw [Subgroup.map_sup, hK] at e₁ e₂
  rw [← e₁, hHσ, e₂, MonoidHom.map_zpowers]
  rfl

/-- The number of punctures can be replaced by an equal number. -/
lemma IsProLSurfaceGroup.cast {L : Set ℕ} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {g N n : ℕ}
    {x y : Fin g → Γ} {σ : Fin N → Γ} (h : IsProLSurfaceGroup.{0} L x y σ) (hN : n = N) :
    IsProLSurfaceGroup.{0} L x y fun j ↦ σ (Fin.cast hN j) := by
  subst hN
  exact h

end Group

section Curve

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]

/-- **The fundamental group of an open part of a complex curve.** Let `X(ℂ)` be a branched covering
of the sphere, and `P` a finite set of points of `X(ℂ)`. Suppose that `π₁(X(ℂ) ∖ P)` is presented by
`aᵢ, bᵢ` (`i < g`) and loops `cⱼ` around the points of `P`, with the surface relation (hypothesis
`hg`, see `Complex.BranchedCoveringOfSphere.exists_presentation`). Let `Y` be a connected open part
of `X` such that `Y(ℂ) = X(ℂ) ∖ P`. Then the images of `aᵢ, bᵢ, cⱼ` in `π₁(Y)` are generators of a
pro-`L` surface group. -/
theorem exists_isProLSurfaceGroup_of_branchedCovering (i : Y ⟶ X) [i.IsOver (Spec (.of ℂ))]
    [IsOpenImmersion i] [ConnectedSpace Y] {p : SchemePoints ℂ X → OnePoint ℂ}
    (D : BranchedCoveringOfSphere (SchemePoints ℂ X) p) {g : ℕ} {P : Finset (SchemePoints ℂ X)}
    (hg : ∀ x : ((↑P : Set (SchemePoints ℂ X))ᶜ : Set (SchemePoints ℂ X)),
      ∃ (q : Fin P.card ≃ P)
        (a b : Fin g → _root_.FundamentalGroup ((↑P : Set (SchemePoints ℂ X))ᶜ : Set _) x)
        (c : Fin P.card → _root_.FundamentalGroup ((↑P : Set (SchemePoints ℂ X))ᶜ : Set _) x),
        (∀ j, D.IsLoopAround Subtype.val (q j : SchemePoints ℂ X) (c j)) ∧
        ∃ h : ∀ r ∈ ({surfaceRelator g P.card} : Set (FreeGroup _)),
          FreeGroup.lift (Sum.elim (Sum.elim a b) c) r = 1,
          Function.Bijective (PresentedGroup.toGroup h))
    (hi : range (SchemePoints.map (K := ℂ) i) = (↑P : Set (SchemePoints ℂ X))ᶜ)
    (y : SchemePoints ℂ Y) (L : Set ℕ) :
    ∃ (q : Fin P.card ≃ P) (a b : Fin g → _root_.FundamentalGroup (SchemePoints ℂ Y) y)
      (c : Fin P.card → _root_.FundamentalGroup (SchemePoints ℂ Y) y),
      (∀ j, FundamentalGroup.IsLoopAround
        (fun z ↦ chartCoord (D.φ (q j)) (SchemePoints.map (K := ℂ) i z)) 0 (c j)) ∧
      IsProLSurfaceGroup.{0} L (comparisonHom Y y ∘ a) (comparisonHom Y y ∘ b)
        (comparisonHom Y y ∘ c) := by
  have hemb := SchemePoints.isOpenEmbedding_map (K := ℂ) i
  let e : SchemePoints ℂ Y ≃ₜ ((↑P : Set (SchemePoints ℂ X))ᶜ : Set (SchemePoints ℂ X)) :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hi)
  have he (z : SchemePoints ℂ Y) : (e z : SchemePoints ℂ X) = SchemePoints.map (K := ℂ) i z := rfl
  obtain ⟨q, a, b, c, hc, h, hbij⟩ := hg (e y)
  let ψ : _root_.FundamentalGroup (SchemePoints ℂ Y) y ≃*
    _root_.FundamentalGroup ((↑P : Set (SchemePoints ℂ X))ᶜ : Set _) (e y) :=
    FundamentalGroup.mapHomeomorph e y
  obtain ⟨hrel, hgen, hpres⟩ := surface_relation_of_presentation hbij
  have : (schemePointsFunctor ℂ Y).IsEquivalence := schemeRiemannExistenceStatement Y
  have : ConnectedSpace (SchemePoints ℂ Y) := SchemePoints.connectedComparison Y inferInstance
  have : LocallyPathConnectedSpace (SchemePoints ℂ Y) := locallyPathConnectedStatement Y
  have : PathConnectedSpace (SchemePoints ℂ Y) :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hψψ {ι : Type} (f : ι → _root_.FundamentalGroup
      ((↑P : Set (SchemePoints ℂ X))ᶜ : Set _) (e y)) : ψ ∘ (ψ.symm ∘ f) = f := by
    funext i
    exact ψ.apply_symm_apply _
  refine ⟨q, ψ.symm ∘ a, ψ.symm ∘ b, ψ.symm ∘ c, fun j ↦ ?_,
    isProLSurfaceGroup_comparisonHom Y y L _ _ _ ?_ ?_ ?_⟩
  · -- the loop around the point
    have hcoord (z : SchemePoints ℂ X) : D.coord (q j) z = chartCoord (D.φ (q j)) z := by
      by_cases hz : z ∈ D.W (q j)
      · rw [chartCoord_of_mem _ hz, BranchedCoveringOfSphere.coord, dite_eq_left hz]
      · rw [chartCoord_of_notMem _ hz, BranchedCoveringOfSphere.coord, dite_eq_right hz]
    refine FundamentalGroup.IsLoopAround.of_mapHomeomorph e
      (j' := fun z : ((↑P : Set (SchemePoints ℂ X))ᶜ : Set (SchemePoints ℂ X)) ↦
        D.coord (q j) (z : SchemePoints ℂ X)) (fun z ↦ ?_) ?_
    · rw [he, hcoord]
    · have h1 : FundamentalGroup.mapHomeomorph e y ((ψ.symm ∘ c) j) = c j := ψ.apply_symm_apply _
      rw [h1]
      exact hc j
  · rw [← (map_eq_one_iff ψ ψ.injective), ← MulEquiv.coe_toMonoidHom, map_surfaceWord]
    change surfaceWord (ψ ∘ ψ.symm ∘ a) (ψ ∘ ψ.symm ∘ b) (ψ ∘ ψ.symm ∘ c) = 1
    rw [hψψ, hψψ, hψψ]
    exact hrel
  · have h1 := congrArg (Subgroup.map ψ.symm.toMonoidHom) hgen
    rw [MonoidHom.map_closure, Set.image_union, Set.image_union, ← Set.range_comp,
      ← Set.range_comp, ← Set.range_comp] at h1
    exact h1.trans (Subgroup.map_top_of_surjective _ ψ.symm.surjective)
  · intro G _ _ a' b' c' hab
    obtain ⟨f, h1, h2, h3⟩ := hpres G a' b' c' hab
    refine ⟨f.comp ψ.toMonoidHom, ?_, ?_, ?_⟩
    · rw [← h1]
      exact congrArg (⇑f ∘ ·) (hψψ a)
    · rw [← h2]
      exact congrArg (⇑f ∘ ·) (hψψ b)
    · rw [← h3]
      exact congrArg (⇑f ∘ ·) (hψψ c)

/-- **XIII.2.12 over `ℂ`**: let `X` be a proper smooth connected curve over `ℂ`, of genus
`g = dim H¹(X, 𝒪_X)`, let `a₁, …, aₙ` be distinct closed points, and `U = X ∖ {a₁, …, aₙ}`. There
are `xᵢ, yᵢ` (`i < g`) and `σⱼ` (`j < n`) in `π₁(U, ξ)` which make `π₁(U, ξ)` the profinite group
with the only relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and `σⱼ` generates an inertia group at `aⱼ`. Universe
`0`. The genus is the one of the Stacks library (`AlgebraicGeometry.genus`). -/
theorem tameCurvePrimeToPConclusion_complex (X : Scheme.{0}) (f : X ⟶ Spec (.of ℂ)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [ConnectedSpace X] {n : ℕ} (a : Fin n → X)
    (ha : Function.Injective a) (hac : ∀ j, IsClosed {a j}) (U : X.Opens)
    (hU : (U : Set X) = (Set.range a)ᶜ) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    TameCurvePrimeToPConclusion ℂ X (AlgebraicGeometry.genus f) n a U Ω ξ := by
  classical
  let : X.Over (Spec (.of ℂ)) := .ofHom f
  have hf : X ↘ Spec (.of ℂ) = f := rfl
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ)) := ‹SmoothOfRelativeDimension 1 f›
  have : IsProper (X ↘ Spec (.of ℂ)) := ‹IsProper f›
  have hsm : Smooth (X ↘ Spec (.of ℂ)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have : IsIntegral X := ExposeX.isIntegral_of_isRegularScheme
    fun x ↦ ExposeII.isRegularLocalRing_stalk_of_smooth_field ℂ (X ↘ Spec (.of ℂ)) x
  have hnorm : ExposeI.IsNormalScheme X := ExposeX.isNormalScheme_of_isRegularScheme
    fun x ↦ ExposeII.isRegularLocalRing_stalk_of_smooth_field ℂ (X ↘ Spec (.of ℂ)) x
  -- the punctures as complex points
  let aC : Fin n → SchemePoints ℂ X := fun j ↦ SchemePoints.equivClosedPoints.symm ⟨a j, hac j⟩
  have haC (j) : (aC j).pt = a j := by
    rw [← SchemePoints.coe_equivClosedPoints, Equiv.apply_symm_apply]
  have haCinj : Function.Injective aC := fun i j hij ↦ ha (by rw [← haC i, ← haC j, hij])
  let P : Finset (SchemePoints ℂ X) := Finset.univ.image aC
  have hPcard : P.card = n := by
    rw [Finset.card_image_of_injective _ haCinj, Finset.card_univ, Fintype.card_fin]
  -- the branched covering
  obtain ⟨_, _, _, p, D₀, hD₀⟩ := ExposeX.exists_branchedCoveringOfSphere_curve X
  have : LocallyPathConnectedSpace (SchemePoints ℂ X) := locallyPathConnectedStatement X
  obtain ⟨D, hDB⟩ := D₀.exists_superset
    (fun y ↦ ExposeX.hasConnectedPuncturedNhds_of_smooth y) (B := D₀.B ∪ P.image p)
    Finset.subset_union_left
  have hDcard : 2 ≤ D.B.card := hD₀.trans (Finset.card_le_card (hDB ▸ Finset.subset_union_left))
  have hPD : (↑P : Set (SchemePoints ℂ X)) ⊆ p ⁻¹' (↑D.B : Set (OnePoint ℂ)) := fun y hy ↦ by
    rw [mem_preimage, hDB]
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem p hy))
  obtain ⟨g, -, -, hg⟩ := D.exists_presentation hDcard
  -- the number `g` is the genus
  have hgenus : g = AlgebraicGeometry.genus f := by
    obtain ⟨y⟩ : Nonempty (SchemePoints ℂ X) := ConnectedSpace.toNonempty
    have hid : range (SchemePoints.map (K := ℂ) (𝟙 X)) =
        ((↑(∅ : Finset (SchemePoints ℂ X)) : Set (SchemePoints ℂ X))ᶜ) := by
      rw [SchemePoints.map_id, range_id, Finset.coe_empty, compl_empty]
    obtain ⟨-, s, t, c, -, h⟩ := exists_isProLSurfaceGroup_of_branchedCovering (𝟙 X) D
      (hg ∅ (by simp)) hid y Set.univ
    have hN : ∀ (N : ℕ), N = 0 → ∀ (c : Fin N → etaleFundamentalGroup ℂ y.1),
        IsProLSurfaceGroup.{0} Set.univ (comparisonHom X y ∘ s) (comparisonHom X y ∘ t) c →
        g = AlgebraicGeometry.genus f := by
      rintro _ rfl c hc
      exact ExposeX.genus_eq_of_isProLSurfaceGroup f (L := Set.univ) (ℓ := 2) Nat.prime_two
        (Set.mem_univ 2) two_ne_zero hc
    exact hN _ Finset.card_empty _ h
  -- the open part `U`
  let : (U : Scheme.{0}).Over (Spec (.of ℂ)) := RiemannLocal.overVia U.ι
  have := RiemannLocal.isOverVia U.ι
  have : LocallyOfFiniteType ((U : Scheme.{0}) ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (U.ι ≫ X ↘ Spec (.of ℂ))
    infer_instance
  have hUne : Nonempty (U : Scheme.{0}) := ⟨ξ (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral (U : Scheme.{0}) := isIntegral_of_isOpenImmersion U.ι
  have : ConnectedSpace (U : Scheme.{0}) := inferInstance
  have hrange : range (SchemePoints.map (K := ℂ) U.ι) = (↑P : Set (SchemePoints ℂ X))ᶜ := by
    ext y
    have hyP : y ∈ (↑P : Set (SchemePoints ℂ X)) ↔ y.pt ∈ Set.range a := by
      rw [Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨j, -, rfl⟩
        exact ⟨j, (haC j).symm⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, Finset.mem_univ _, SchemePoints.equivClosedPoints.injective (Subtype.ext ?_)⟩
        rw [SchemePoints.coe_equivClosedPoints, SchemePoints.coe_equivClosedPoints, haC, hj]
    have hyU : y.pt ∈ U ↔ y.pt ∉ Set.range a := by
      rw [← SetLike.mem_coe, hU, mem_compl_iff]
    rw [mem_compl_iff, hyP, ← hyU]
    constructor
    · rintro ⟨z, rfl⟩
      exact z.pt.2
    · intro hy
      have hr : range y.1 ⊆ range U.ι := by
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Opens.range_ι, Subsingleton.elim w (IsLocalRing.closedPoint ℂ)]
        exact hy
      refine ⟨⟨IsOpenImmersion.lift U.ι _ hr, ?_⟩,
        SchemePoints.ext (IsOpenImmersion.lift_fac _ _ _)⟩
      change IsOpenImmersion.lift U.ι _ hr ≫ U.ι ≫ X ↘ Spec (.of ℂ) = _
      rw [IsOpenImmersion.lift_fac_assoc]
      exact y.2
  obtain ⟨x⟩ : Nonempty (SchemePoints ℂ U) := SchemePoints.nonempty_iff.mpr hUne
  -- it is enough to treat one base point
  obtain ⟨γ⟩ := etalePaths.nonempty ℂ Ω x.1 ξ
  refine tameCurvePrimeToPConclusion_of_path (k := ℂ) ?_ γ
  set L := primesDifferentFrom (ringChar ℂ)
  obtain ⟨q, s, t, c, hc, h⟩ := exists_isProLSurfaceGroup_of_branchedCovering U.ι D
    (hg P hPD) hrange x L
  rw [← hgenus]
  -- put the punctures in the right order
  have hmemP (j) : aC j ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let q' : Fin n ≃ P := (finCongr hPcard.symm).trans q
  let c' : Fin n → _root_.FundamentalGroup (SchemePoints ℂ U) x :=
    fun j ↦ c (Fin.cast hPcard.symm j)
  have h' : IsProLSurfaceGroup.{0} L (comparisonHom U x ∘ s) (comparisonHom U x ∘ t)
    (comparisonHom U x ∘ c') := h.cast hPcard.symm
  have hc' (j : Fin n) : FundamentalGroup.IsLoopAround
      (fun z ↦ chartCoord (D.φ (q' j)) (SchemePoints.map (K := ℂ) U.ι z)) 0 (c' j) := hc _
  clear_value q' c'
  clear h hc
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective (fun j ↦ q'.symm ⟨aC j, hmemP j⟩)
    (Finite.injective_iff_bijective.mp fun i j hij ↦
      haCinj (congrArg Subtype.val (q'.symm.injective hij)))
  have hπ (j) : (q' (π j) : SchemePoints ℂ X) = aC j :=
    congrArg Subtype.val (q'.apply_symm_apply ⟨aC j, hmemP j⟩)
  obtain ⟨σ', hσ', hconj⟩ := h'.reorder π
  refine ⟨_, _, σ', hσ', fun j ↦ ?_⟩
  refine ⟨ℂ, inferInstance, inferInstance, (aC j).1, ?_⟩
  have hpt : Scheme.Hom.imagePoint (aC j).1 = a j :=
    (Scheme.Hom.apply_eq_imagePoint _ _).symm.trans (haC j)
  obtain ⟨z, hz⟩ := hconj j
  suffices hH : ∃ H : Subgroup (etaleFundamentalGroup ℂ x.1),
      IsInertiaSubgroupAt U (aC j).1 x.1 H ∧ (H ⊔ proLKernel L _).topologicalClosure =
        (Subgroup.zpowers (comparisonHom U x (c' (π j))) ⊔ proLKernel L _).topologicalClosure by
    obtain ⟨H, hH1, hH2⟩ := exists_isInertiaSubgroupAt_conj hH z
    exact ⟨H, hpt, hH1, by rw [hz]; exact hH2⟩
  -- the other punctures
  let O : X.Opens := ⟨(a '' {j}ᶜ)ᶜ, by
    rw [← biUnion_of_singleton (a '' {j}ᶜ)]
    refine (Set.Finite.isClosed_biUnion (Set.toFinite _) ?_).isOpen_compl
    rintro _ ⟨i, -, rfl⟩
    exact hac i⟩
  have haj : (aC j).pt ∉ U := by
    rw [← SetLike.mem_coe, hU, haC]
    exact fun h ↦ h ⟨j, rfl⟩
  have hajO : (aC j).pt ∈ O := by
    rintro ⟨i, hi, hij⟩
    rw [haC] at hij
    exact hi (ha hij)
  obtain ⟨hdom, hdvr⟩ := isDiscreteValuationRing_stalk_of_smooth (X ↘ Spec (.of ℂ)) (aC j).pt
    (by rw [haC]; exact hac j)
  have hqB : aC j ∈ p ⁻¹' (↑D.B : Set (OnePoint ℂ)) := hPD (hmemP j)
  have hcj := hc' (π j)
  rw [hπ] at hcj
  refine exists_isInertiaSubgroupAt_of_isLoopAround hnorm (O := O) (aC j) haj hajO
    (fun y hyO hy ↦ ?_) hdvr (D.isOpen_W _ hqB) (D.φ (aC j)) (D.mem_W _ hqB) (D.φ_self _ hqB)
    x (c' (π j)) hcj L
  rw [← SetLike.mem_coe, hU]
  rintro ⟨i, rfl⟩
  refine hyO ⟨i, fun hij ↦ hy ?_, rfl⟩
  rw [haC, show i = j from hij]

end Curve

end SGA.SGA1.ExposeXIII
