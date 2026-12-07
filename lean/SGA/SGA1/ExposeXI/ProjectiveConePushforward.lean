/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ProjectiveConeCounterexample
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LerayFirstCohomologyExactness

/-!
# The projective cone: `𝒪_Y = f_* 𝒪_X` on all of `Y` (SGA 1, XI.3)

Let `S` be a graded domain generated in degree `1` over a field `k`, `Y` the projective cone
`Proj S[t]` and `f : X ⟶ Y` the blow-up of its vertex (`projConeBlowupToCone`, glued from the
blow-up of the affine cone and `Y - {vertex}`).

* `isIntegral_projConeBlowup`: `X` is integral.
* `isBirational_projConeBlowupToCone`: `f` is birational.
* `isIso_app_projConeBlowupToCone`: if `Y` is normal, then `𝒪_Y = f_* 𝒪_X`: the map
  `Γ(Y, U) → Γ(X, f⁻¹ U)` is an isomorphism for every open `U` of `Y`.

The last statement is Stacks' `IsModification.isIso_c_of_isNormal_target` (Tag 0AY8) for the
proper birational map `f` between integral schemes. Before, it was known over the affine cone
only (`isIso_app_coneBlowupToSpec`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace SGA.SGA1.ExposeXI.Cone

/-- A space covered by two irreducible sets, one of them open, that meet is irreducible. -/
lemma irreducibleSpace_of_union {T : Type*} [TopologicalSpace T] {A B : Set T}
    (hA : IsIrreducible A) (hB : IsIrreducible B) (hAo : IsOpen A)
    (hAB : (B ∩ A).Nonempty) (hcov : A ∪ B = Set.univ) : IrreducibleSpace T := by
  have h1 : B ⊆ closure A :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hB.isPreirreducible hAo hAB).trans
      (closure_mono Set.inter_subset_right)
  have h2 : closure A = Set.univ :=
    Set.eq_univ_of_univ_subset (hcov ▸ Set.union_subset subset_closure h1)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← h2]
  exact hA.closure

/-- If `a ≫ g = e` with `a` and `e` open immersions, `g` is an isomorphism on the local rings at
the points of the image of `a`. -/
lemma isIso_stalkMap_of_comp_eq {A B C : Scheme.{u}} {a : A ⟶ B} {g : B ⟶ C} {e : A ⟶ C}
    [IsOpenImmersion a] [IsOpenImmersion e] (h : a ≫ g = e) (w : A) :
    IsIso (g.stalkMap (a w)) := by
  subst h
  have h1 : IsIso ((a ≫ g).stalkMap w) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 w
  have h2 : IsIso (a.stalkMap w) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 w
  rw [Scheme.Hom.stalkMap_comp] at h1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (g.stalkMap (a w)) (a.stalkMap w) h2 h1

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜] {ι : Type u} {x : ι → S} (hx : ∀ i, x i ∈ 𝒜 1)
  (hgen : Algebra.adjoin k (Set.range x) = ⊤)

lemma isIntegral_projectiveCone [IsDomain S] : IsIntegral (projectiveCone 𝒜) :=
  AlgebraicGeometry.Proj.isIntegral_of_isDomain (𝒜 := Polynomial.totalGrading 𝒜)
    Polynomial.X_mem_totalGrading one_pos Polynomial.X_ne_zero

/-- The two pieces of `X`: the blow-up of the affine cone and `Y - {vertex}`. They are integral,
they meet, and they cover `X`. -/
lemma pieces_projConeBlowup [IsDomain S] (h : ∃ i, x i ≠ 0) :
    IsIntegral (coneBlowup x) ∧ IsIntegral (projVertexCompl 𝒜 x).toScheme ∧
      (Set.range (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)) ∩
        Set.range (pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx))).Nonempty ∧
      Set.range (pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx)) ∪
        Set.range (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)) = Set.univ := by
  have h₀ : IsIntegral (coneBlowup x) := isIntegral_coneBlowup h
  have : IsIntegral (projectiveCone 𝒜) := isIntegral_projectiveCone 𝒜
  obtain ⟨i, hi⟩ := h
  let p₀ : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩
  have hp₀ : (p₀ : Spec (.of S)) ∈ vertexCompl x := fun hsub ↦
    hi ((Submodule.mem_bot S).mp (hsub (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨w, -⟩ : (p₀ : Spec (.of S)) ∈ Set.range (vertexCompl x).ι := by
    rw [Scheme.Opens.range_ι]
    exact hp₀
  have : Nonempty (projVertexCompl 𝒜 x).toScheme := ⟨coneJ₂ 𝒜 x hx w⟩
  refine ⟨h₀, isIntegral_of_isOpenImmersion (projVertexCompl 𝒜 x).ι, ?_, ?_⟩
  · refine ⟨pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx) (coneJ₁ x w), ⟨coneJ₂ 𝒜 x hx w, ?_⟩, _, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← pushout.condition, Scheme.Hom.comp_apply]
  · have h' := congrArg (fun U : (projConeBlowup 𝒜 hx).Opens ↦ (U : Set (projConeBlowup 𝒜 hx)))
      (opensRange_pushout_inl_sup_opensRange_pushout_inr (coneJ₁ x) (coneJ₂ 𝒜 x hx))
    simpa using h'

/-- XI.3: `X` is integral if `S` is a domain. -/
theorem isIntegral_projConeBlowup [IsDomain S] (h : ∃ i, x i ≠ 0) :
    IsIntegral (projConeBlowup 𝒜 hx) := by
  obtain ⟨h₁, h₂, hint, hcov⟩ := pieces_projConeBlowup 𝒜 hx h
  have hirr : IrreducibleSpace (projConeBlowup 𝒜 hx) := by
    refine irreducibleSpace_of_union ?_ ?_
      (pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx)).isOpenEmbedding.isOpen_range hint hcov
    · simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ _).image _
        (pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx)).continuous.continuousOn
    · simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ _).image _
        (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)).continuous.continuousOn
  have hstalk (z : projConeBlowup 𝒜 hx) :
      _root_.IsReduced ((projConeBlowup 𝒜 hx).presheaf.stalk z) := by
    have hz : z ∈ Set.range (pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx)) ∪
        Set.range (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)) := hcov ▸ Set.mem_univ z
    rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have := (IsOpenImmersion.iff_isIso_stalkMap.1
        (inferInstance : IsOpenImmersion (pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx)))).2 w
      exact isReduced_of_injective ((pushout.inl (coneJ₁ x) (coneJ₂ 𝒜 x hx)).stalkMap w).hom
        (ConcreteCategory.bijective_of_isIso _).1
    · have := (IsOpenImmersion.iff_isIso_stalkMap.1
        (inferInstance : IsOpenImmersion (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)))).2 w
      exact isReduced_of_injective ((pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)).stalkMap w).hom
        (ConcreteCategory.bijective_of_isIso _).1
  have : IsReduced (projConeBlowup 𝒜 hx) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

include hgen in
/-- XI.3: `f` is surjective: it is proper and its image contains the dense open set
`Y - {vertex}`. -/
theorem surjective_projConeBlowupToCone [IsDomain S] [Finite ι] (h : ∃ i, x i ≠ 0) :
    Surjective (projConeBlowupToCone 𝒜 hx) := by
  have : IsIntegral (projectiveCone 𝒜) := isIntegral_projectiveCone 𝒜
  have := isProper_projConeBlowupToCone 𝒜 hx hgen
  obtain ⟨-, h₂, -, -⟩ := pieces_projConeBlowup 𝒜 hx h
  obtain ⟨u₀⟩ : Nonempty (projVertexCompl 𝒜 x).toScheme := inferInstance
  have hsub : ((projVertexCompl 𝒜 x : (projectiveCone 𝒜).Opens) : Set (projectiveCone 𝒜)) ⊆
      Set.range (projConeBlowupToCone 𝒜 hx) := by
    intro y hy
    obtain ⟨u, rfl⟩ : y ∈ Set.range (projVertexCompl 𝒜 x).ι := by
      rw [Scheme.Opens.range_ι]
      exact hy
    exact ⟨pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx) u, by
      rw [← Scheme.Hom.comp_apply, inr_projConeBlowupToCone]⟩
  have hdense : Dense ((projVertexCompl 𝒜 x : (projectiveCone 𝒜).Opens) :
      Set (projectiveCone 𝒜)) :=
    (projVertexCompl 𝒜 x).isOpen.dense ⟨_, u₀.2⟩
  have hrange : Set.range (projConeBlowupToCone 𝒜 hx) = Set.univ := by
    rw [← (projConeBlowupToCone 𝒜 hx).isClosedMap.isClosed_range.closure_eq]
    exact Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_mono hsub)
  exact ⟨Set.range_eq_univ.1 hrange⟩

include hgen in
/-- XI.3: `f` is birational: it is surjective and an isomorphism on the local ring at the generic
point of `X`, which lies over `Y - {vertex}`. -/
theorem isBirational_projConeBlowupToCone [IsDomain S] [Finite ι] (h : ∃ i, x i ≠ 0) :
    IsBirational (projConeBlowupToCone 𝒜 hx) := by
  have : IsIntegral (projectiveCone 𝒜) := isIntegral_projectiveCone 𝒜
  have : IsIntegral (projConeBlowup 𝒜 hx) := isIntegral_projConeBlowup 𝒜 hx h
  have := surjective_projConeBlowupToCone 𝒜 hx hgen h
  obtain ⟨-, h₂, -, -⟩ := pieces_projConeBlowup 𝒜 hx h
  obtain ⟨u₀⟩ : Nonempty (projVertexCompl 𝒜 x).toScheme := inferInstance
  have hgp : genericPoint (projConeBlowup 𝒜 hx) ∈
      (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)).opensRange :=
    ((genericPoint_spec (projConeBlowup 𝒜 hx)).mem_open_set_iff
      (pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx)).opensRange.isOpen).2
      ⟨pushout.inr (coneJ₁ x) (coneJ₂ 𝒜 x hx) u₀, Set.mem_univ _, u₀, rfl⟩
  obtain ⟨w, hw⟩ := hgp
  have : IsIso ((projConeBlowupToCone 𝒜 hx).stalkMap (genericPoint (projConeBlowup 𝒜 hx))) := by
    rw [← hw]
    exact isIso_stalkMap_of_comp_eq (inr_projConeBlowupToCone 𝒜 hx) w
  exact isBirational_of_isIso_stalkMap_genericPoint _

include hgen in
/-- **XI.3, `𝒪_Y = f_* 𝒪_X` for the projective cone.** Let `S` be a graded domain generated in
degree `1` over a field (with `x ≠ 0`), `Y` the projective cone and `f : X ⟶ Y` the blow-up of
its vertex. If `Y` is normal, then `Γ(Y, U) → Γ(X, f⁻¹ U)` is an isomorphism for every open `U`
of `Y`. SGA assumes `V` smooth and the embedding such that `Y` is normal; here normality of `Y` is
the hypothesis. -/
theorem isIso_app_projConeBlowupToCone [IsDomain S] [Finite ι] (h : ∃ i, x i ≠ 0)
    [IsNormal (projectiveCone 𝒜)] (U : (projectiveCone 𝒜).Opens) :
    IsIso ((projConeBlowupToCone 𝒜 hx).app U) := by
  have : IsIntegral (projectiveCone 𝒜) := isIntegral_projectiveCone 𝒜
  have hmod : IsModification (projConeBlowupToCone 𝒜 hx) :=
    ⟨isBirational_projConeBlowupToCone 𝒜 hx hgen h, isProper_projConeBlowupToCone 𝒜 hx hgen,
      isIntegral_projConeBlowup 𝒜 hx h⟩
  have := hmod.isIso_c_of_isNormal_target
  exact NatIso.isIso_app_of_isIso (projConeBlowupToCone 𝒜 hx).c (Opposite.op U)

end SGA.SGA1.ExposeXI.Cone
