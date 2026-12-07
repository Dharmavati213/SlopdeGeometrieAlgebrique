/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.RegularLocalRing
import SGA.Foundations.Semistable.Components
import SGA.SGA1.ExposeII.Field
import SGA.SGA1.ExposeXII.AnalyticUniversalComparison
import SGA.SGA1.ExposeXII.ClosureComparison
import SGA.SGA1.ExposeXII.Connected
import SGA.SGA1.ExposeXII.GrauertRemmertAlgebraicRamified
import SGA.SGA1.ExposeXII.NormalConnectedComplement

/-!
# SGA 1, XII.2.4: `X` is irreducible if and only if `X^an` is

* `IsIrreducibleSpace X`: the analytic space `X` is irreducible, i.e. not empty and not the union of two closed analytic
  subsets different from `X`.
* `isClopen_interior_of_isAnalyticSubset`: if the local rings of `X` are domains, then the interior of an analytic subset is
  open and closed.
* `isIrreducibleSpace_of_connectedSpace`: a connected analytic space whose local rings are domains is irreducible.
* `AnalyticOf.isIrreducibleSpace_space_iff`: XII.2.4. A scheme `X` locally of finite type over `ℂ` is irreducible if and only
  if `X^an` is.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry

namespace SGA.SGA1.ExposeXII

/-- XII.2.4: an analytic space is *irreducible* if it is not empty and not the union of two closed analytic subsets that are
different from the whole space. -/
def IsIrreducibleSpace (X : LocallyRingedSpace.{0}) : Prop :=
  Nonempty X ∧ ∀ A B : Set X, IsAnalyticSubset A → IsAnalyticSubset B → A ∪ B = Set.univ → A = Set.univ ∨ B = Set.univ

section Interior

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} (hX : IsAnalyticSpaceOver ℂ X s)

include hX in
/-- Let `A` be an analytic subset, and `x` a point whose local ring is a domain. If `x` is in the closure of the interior of
`A`, then `x` is in the interior of `A`. -/
theorem mem_interior_of_mem_closure_interior {A : Set X} (hA : IsAnalyticSubset A) (x : X)
    [IsDomain (X.presheaf.stalk x)] (hx : x ∈ closure (interior A)) : x ∈ interior A := by
  obtain ⟨W, hxW, k, a, ha⟩ := hA x
  obtain ⟨n, D, ι, d, c, hc, hιW, hι, rfl, -, hac⟩ := hX.exists_chart_sections hxW a
  have hdom : IsDomain (D.Fiber d) := isDomain_fiber ι d
  have hemb : IsOpenEmbedding ι.base := hι.base_open
  have hAc (z : D.zeroSet) : ι.base z ∈ A ↔ ∀ i, c i z = 0 := by
    rw [ha _ (hιW z)]
    refine forall_congr' fun i ↦ ?_
    rw [isUnit_germ_iff ι z W (hιW z) (a i), hac i z, LocalModelData.evalFiber_classOf, not_not]
  have hnhds (P : X → Prop) (h : ∀ᶠ z in 𝓝 d, P (ι.base z)) : ∀ᶠ y in 𝓝 (ι.base d), P y := by
    rw [← hemb.map_nhds_eq d, eventually_map]
    exact h
  by_cases hall : ∀ i, D.classOf d (c i) (hc i d (D.mem_U d)) = 0
  · have h₁ : ∀ᶠ z in 𝓝 d, ∀ i, c i (z : D.zeroSet) = 0 :=
      eventually_all.mpr fun i ↦ D.eventually_eq_zero_of_classOf d (hc i d (D.mem_U d)) (hall i)
    exact mem_interior_iff_mem_nhds.mpr (hnhds (· ∈ A) (h₁.mono fun z hz ↦ (hAc z).mpr hz))
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hcl : IsClosed A := hA.isClosed
    have hcov : ∀ᶠ z in 𝓝 d, c i (z : D.zeroSet) ≠ 0 → z ∈ ι.base ⁻¹' interior A ∪ ι.base ⁻¹' Aᶜ :=
      Eventually.of_forall fun z hz ↦ Or.inr fun hzA ↦ hz ((hAc z).mp hzA i)
    have hdis : Disjoint (interior A) Aᶜ := Set.disjoint_left.mpr fun y hy hy' ↦ hy' (interior_subset hy)
    rcases D.eventually_notMem_or_of_disjoint d (hc i d (D.mem_U d)) hi (isOpen_interior.preimage hemb.continuous)
      (hcl.isOpen_compl.preimage hemb.continuous) (hdis.preimage _) hcov with h | h
    · have h' : ∀ᶠ y in 𝓝 (ι.base d), y ∉ interior A := hnhds (· ∉ interior A) h
      obtain ⟨W', hW', hWo, hdW⟩ := eventually_nhds_iff.mp h'
      obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.mp hx W' hWo hdW
      exact absurd hyA (hW' y hyW)
    · have h' : ∀ᶠ y in 𝓝 (ι.base d), y ∈ A := hnhds (· ∈ A) (h.mono fun z hz ↦ not_not.mp hz)
      exact mem_interior_iff_mem_nhds.mpr h'

include hX in
/-- If the local rings of an analytic space are domains, then the interior of an analytic subset is open and closed. -/
theorem isClopen_interior_of_isAnalyticSubset (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x)) {A : Set X}
    (hA : IsAnalyticSubset A) : IsClopen (interior A) :=
  ⟨isClosed_of_closure_subset fun x hx ↦ by
    have := hdom x
    exact mem_interior_of_mem_closure_interior hX hA x hx, isOpen_interior⟩

include hX in
/-- XII.2.4: a connected analytic space whose local rings are domains is irreducible. -/
theorem isIrreducibleSpace_of_connectedSpace [ConnectedSpace X] (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    IsIrreducibleSpace X := by
  refine ⟨inferInstance, fun A B hA hB hAB ↦ ?_⟩
  have huniv (C : Set X) (h : interior C = Set.univ) : C = Set.univ :=
    Set.eq_univ_of_univ_subset (h ▸ interior_subset)
  rcases isClopen_iff.mp (isClopen_interior_of_isAnalyticSubset hX hdom hA) with h | h
  · right
    have hd : Dense Aᶜ := interior_eq_empty_iff_dense_compl.mp h
    have hsub : Aᶜ ⊆ B := fun y hy ↦ by
      have : y ∈ A ∪ B := hAB ▸ Set.mem_univ y
      exact this.resolve_left hy
    exact (hB.isClosed.closure_eq ▸ (hd.mono hsub).closure_eq)
  · exact Or.inl (huniv A h)

/-- If an irreducible analytic space has a morphism with dense image to `X`, then `X` is irreducible. -/
theorem IsIrreducibleSpace.of_denseRange {X Y : LocallyRingedSpace.{0}} (h : IsIrreducibleSpace Y) (f : Y ⟶ X)
    (hf : DenseRange f.base) : IsIrreducibleSpace X := by
  obtain ⟨⟨y⟩, h⟩ := h
  refine ⟨⟨f.base y⟩, fun A B hA hB hAB ↦ ?_⟩
  have huniv (C : Set X) (hC : IsAnalyticSubset C) (h : f.base ⁻¹' C = Set.univ) : C = Set.univ := by
    have hsub : Set.range f.base ⊆ C := by
      rintro _ ⟨z, rfl⟩
      exact (h ▸ Set.mem_univ z : z ∈ f.base ⁻¹' C)
    exact (hC.isClosed.closure_eq ▸ (hf.mono hsub).closure_eq)
  rcases h _ _ (isAnalyticSubset_preimage f hA) (isAnalyticSubset_preimage f hB)
    (by rw [← Set.preimage_union, hAB, Set.preimage_univ]) with h' | h'
  · exact Or.inl (huniv A hA h')
  · exact Or.inr (huniv B hB h')

end Interior

namespace AnalyticOf

open SchemePoints LocallyRingedSpaceComparison

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-- XII.2.4: `X` is connected if and only if `X^an` is. -/
theorem connectedSpace_space_iff : ConnectedSpace (space X) ↔ ConnectedSpace X := by
  rw [← SchemePoints.connectedSpace_iff' X]
  exact ⟨fun _ ↦ (pointsHomeomorph X).surjective.connectedSpace (pointsHomeomorph X).continuous,
    fun _ ↦ (pointsHomeomorph X).symm.surjective.connectedSpace (pointsHomeomorph X).symm.continuous⟩

/-- If `X` is smooth and connected, then `X^an` is irreducible. -/
theorem isIrreducibleSpace_space_of_smooth [Smooth (X ↘ Spec (.of ℂ))] [ConnectedSpace X] :
    IsIrreducibleSpace (space X) := by
  have hc : ConnectedSpace (space X) := (connectedSpace_space_iff X).mpr inferInstance
  have hreg := (forall_isRegularLocalRing_iff X).mp
    (ExposeII.isRegularLocalRing_stalk_of_smooth_field ℂ (X ↘ Spec (.of ℂ)))
  refine isIrreducibleSpace_of_connectedSpace (isAnalyticSpaceOver_space X) fun x ↦ ?_
  have := hreg x
  infer_instance

/-- XII.2.4, first half: if `X^an` is irreducible, so is `X`. -/
theorem irreducibleSpace_of_isIrreducibleSpace (h : IsIrreducibleSpace (space X)) : IrreducibleSpace X := by
  have hN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  obtain ⟨⟨x⟩, h⟩ := h
  have hne : Nonempty X := ⟨(toScheme X).base x⟩
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  -- a closed subset of `X` that contains the image of `X^an` is everything
  have huniv (Z : Set X) (hZ : IsClosed Z) (hZ' : (toScheme X).base ⁻¹' Z = Set.univ) : Z = Set.univ := by
    have hsub : closedPoints X ⊆ Z := by
      rw [← range_toScheme_base (X := X)]
      rintro _ ⟨z, rfl⟩
      exact (hZ' ▸ Set.mem_univ z : z ∈ (toScheme X).base ⁻¹' Z)
    have e : closure (closedPoints X) = Set.univ := closure_closedPoints
    exact Set.eq_univ_of_univ_subset (e.symm.subset.trans (closure_minimal hsub hZ))
  have hpre : IsPreirreducible (Set.univ : Set X) := by
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro Z₁ Z₂ h₁ h₂ hZ
    have hcov : (toScheme X).base ⁻¹' Z₁ ∪ (toScheme X).base ⁻¹' Z₂ = Set.univ :=
      Set.eq_univ_of_forall fun z ↦ hZ (Set.mem_univ _)
    rcases h _ _ (isAnalyticSubset_preimage (toScheme X) (isAnalyticSubset_of_isClosed X h₁))
      (isAnalyticSubset_preimage (toScheme X) (isAnalyticSubset_of_isClosed X h₂)) hcov with h' | h'
    · exact Or.inl (huniv Z₁ h₁ h').ge
    · exact Or.inr (huniv Z₂ h₂ h').ge
  exact { isPreirreducible_univ := hpre, toNonempty := hne }

/-- XII.2.4, second half: if `X` is irreducible, so is `X^an`. -/
theorem isIrreducibleSpace_of_irreducibleSpace [IrreducibleSpace X] : IsIrreducibleSpace (space X) := by
  -- the smooth open subset of the reduced scheme
  let Y : Scheme.{0} := X.reducedSubscheme
  let i : Y ⟶ X := X.reducedSubschemeι
  let _ : Y.Over (Spec (.of ℂ)) := ⟨i ≫ X ↘ Spec (.of ℂ)⟩
  have hYt : LocallyOfFiniteType (Y ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of ℂ)))
  have hi : i.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hYp : LocallyOfFinitePresentation (Y ↘ Spec (.of ℂ)) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hYt
  have hr : Set.range i = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    rfl
  have hsurj : Function.Surjective i := Set.range_eq_univ.mp hr
  have hemb : IsOpenEmbedding i := ⟨i.isClosedEmbedding.isEmbedding, hr ▸ isOpen_univ⟩
  have hYne : Nonempty Y := (inferInstance : Nonempty X).map fun x ↦ (hsurj x).choose
  have hY : IrreducibleSpace Y :=
    { isPreirreducible_univ := by
        simpa using (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.preimage hemb
      toNonempty := hYne }
  let U : Y.Opens := (Y ↘ Spec (.of ℂ)).smoothLocus
  have hUd : Dense (U : Set Y) := Scheme.Hom.dense_smoothLocus_of_perfectField _
  let _ : U.toScheme.Over (Spec (.of ℂ)) := ⟨U.ι ≫ Y ↘ Spec (.of ℂ)⟩
  have hUt : LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y ↘ Spec (.of ℂ)))
  have hj : U.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hUs : Smooth (U.toScheme ↘ Spec (.of ℂ)) := by
    refine Scheme.Hom.smoothLocus_eq_top_iff.mp ?_
    change (U.ι ≫ Y ↘ Spec (.of ℂ)).smoothLocus = ⊤
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self U
  have hUne : Nonempty U := hUd.nonempty.to_subtype
  have hUi : IrreducibleSpace U :=
    { isPreirreducible_univ := by
        simpa using (IrreducibleSpace.isIrreducible_univ Y).isPreirreducible.preimage U.ι.isOpenEmbedding
      toNonempty := hUne }
  have h₁ : IsIrreducibleSpace (space U.toScheme) := isIrreducibleSpace_space_of_smooth _
  have hq : QuasiCompact U.ι := by
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
    infer_instance
  have hd₁ : DenseRange (map U.ι).base := (denseRange_map_iff U.ι).mpr (by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact hUd)
  have hd₂ : DenseRange (map i).base := (denseRange_map_iff i).mpr hsurj.denseRange
  exact (h₁.of_denseRange _ hd₁).of_denseRange _ hd₂

/-- XII.2.4: a scheme `X` locally of finite type over `ℂ` is irreducible if and only if `X^an` is. An analytic space is
irreducible if it is not empty and not the union of two closed analytic subsets different from it. -/
theorem isIrreducibleSpace_space_iff : IsIrreducibleSpace (space X) ↔ IrreducibleSpace X :=
  ⟨irreducibleSpace_of_isIrreducibleSpace X, fun _ ↦ isIrreducibleSpace_of_irreducibleSpace X⟩

end AnalyticOf

end SGA.SGA1.ExposeXII
