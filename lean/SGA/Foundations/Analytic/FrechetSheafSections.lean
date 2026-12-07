/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Fréchet topologies on the sections of a sheaf of complex vector spaces

Let `F` be a sheaf of abelian groups on a topological space `X` whose groups of sections carry
`ℂ`-vector space structures with `ℂ`-linear restriction maps. A *family of section functionals*
(`TopCat.Sheaf.SectionFunctionals F`) is a set `S W` of `ℂ`-linear functionals on each `F(W)`
which separates sections, is stable under restriction (a functional on `F(W')` composed with
the restriction `F(W) → F(W')` is again one, up to equality of functions) and is local (each
functional on `F(W)` factors through the restriction to any open `W' ⊆ W` containing a point
attached to it). The example to keep in mind: for a coherent analytic sheaf `M`, the functionals
`s ↦ μ(s_y)` with `μ` a linear form on the stalk `M_y` vanishing on `𝔪_yᵐ M_y` for some `m`
(they separate sections by Krull's intersection theorem).

A topology on `F(W)` is *admissible* (`SectionFunctionals.IsAdmissible`) if it makes `F(W)` a
complex Fréchet space (a complete first countable locally convex topological vector space) in
which every functional of `S W` is continuous. Admissible topologies are Hausdorff, because the
functionals separate points, and by the closed graph theorem there is at most one of them
(`SGA.Foundations.Analytic.FrechetSheafGluing`): this replaces the comparison of the Fréchet
structures given by different charts of an analytic space.

`SectionFunctionals.Sec J W` is the type `F(W)` with the topology chosen as follows: an admissible
topology if one exists (`SectionFunctionals.HasAdmissible`), the indiscrete topology otherwise.
In both cases `Sec J W` is a complete first countable locally convex topological vector space
(the instances below), and it is Hausdorff with continuous functionals in the first case
(`SectionFunctionals.t2Space`, `SectionFunctionals.continuous_of_mem`). An admissible topology
is transported from any Fréchet space `E` with a `ℂ`-linear isomorphism `F(W) ≃ E` along which
the functionals are continuous (`SectionFunctionals.hasAdmissible_of_linearEquiv`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology Filter Set

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}}
  (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  [∀ W : Opens X, Module ℂ (F.obj.obj (op W))]

/-- A **family of section functionals** on a sheaf `F` of complex vector spaces (`ℂ`-linear
restriction maps): a set `S W` of `ℂ`-linear functionals on each `F(W)` which separates sections,
is stable under restriction and is local. See the module docstring. -/
structure SectionFunctionals : Type u where
  /-- The restriction maps are `ℂ`-linear. -/
  map_smul : ∀ {W W' : Opens X} (h : W' ≤ W) (c : ℂ) (x : F.obj.obj (op W)),
    F.obj.map (homOfLE h).op (c • x) = c • F.obj.map (homOfLE h).op x
  /-- The functionals on `F(W)`. -/
  S : ∀ W : Opens X, Set (F.obj.obj (op W) →ₗ[ℂ] ℂ)
  /-- The functionals separate sections. -/
  eq_zero_of_forall : ∀ {W : Opens X} (x : F.obj.obj (op W)), (∀ l ∈ S W, l x = 0) → x = 0
  /-- A functional on `F(W')` composed with the restriction `F(W) → F(W')` is a functional. -/
  comp_mem : ∀ {W W' : Opens X} (h : W' ≤ W), ∀ l ∈ S W', ∃ l' ∈ S W,
    ∀ x, l' x = l (F.obj.map (homOfLE h).op x)
  /-- Every functional on `F(W)` has a point `y ∈ W` such that it factors through the
  restriction to any open `W' ⊆ W` containing `y`. -/
  exists_mem_forall : ∀ {W : Opens X}, ∀ l ∈ S W, ∃ y ∈ W, ∀ (W' : Opens X) (h : W' ≤ W), y ∈ W' →
    ∃ l' ∈ S W', ∀ x, l x = l' (F.obj.map (homOfLE h).op x)

namespace SectionFunctionals

variable {F} (J : SectionFunctionals F)

/-- The restriction `F(W) → F(W')`, as a `ℂ`-linear map. -/
def resₗ {W W' : Opens X} (h : W' ≤ W) : F.obj.obj (op W) →ₗ[ℂ] F.obj.obj (op W') where
  toFun := F.obj.map (homOfLE h).op
  map_add' x y := map_add (F.obj.map (homOfLE h).op).hom x y
  map_smul' := J.map_smul h

@[simp] lemma resₗ_apply {W W' : Opens X} (h : W' ≤ W) (x : F.obj.obj (op W)) :
    J.resₗ h x = F.obj.map (homOfLE h).op x :=
  rfl

/-- A topology `t` on `F(W)` is **admissible** if it makes `F(W)` a complex Fréchet space
(complete, first countable, locally convex topological vector space) in which the functionals
`S W` are continuous. -/
structure IsAdmissible (W : Opens X) (t : TopologicalSpace (F.obj.obj (op W))) : Prop where
  isTopologicalAddGroup : @IsTopologicalAddGroup _ t _
  continuousSMul : @ContinuousSMul ℂ _ _ _ t
  firstCountableTopology : @FirstCountableTopology _ t
  locallyConvexSpace : @LocallyConvexSpace ℝ _ _ _ _ _ t
  completeSpace : @CompleteSpace _
    (@IsTopologicalAddGroup.rightUniformSpace (F.obj.obj (op W)) _ t isTopologicalAddGroup)
  continuous_of_mem : ∀ l ∈ J.S W, @Continuous _ ℂ t _ fun x : F.obj.obj (op W) ↦ l x

/-- `F(W)` has an admissible topology. -/
def HasAdmissible (W : Opens X) : Prop :=
  ∃ t : TopologicalSpace (F.obj.obj (op W)), J.IsAdmissible W t

/-- The sections `F(W)`, with the topology of `J`: an admissible topology if there is one, the
indiscrete topology otherwise. -/
@[nolint unusedArguments]
def Sec (_J : SectionFunctionals F) (W : Opens X) : Type u :=
  F.obj.obj (op W)

variable (W : Opens X)

instance : AddCommGroup (J.Sec W) :=
  inferInstanceAs (AddCommGroup (F.obj.obj (op W)))

instance : Module ℂ (J.Sec W) :=
  inferInstanceAs (Module ℂ (F.obj.obj (op W)))

/-- The topology of `J.Sec W`. -/
instance : TopologicalSpace (J.Sec W) :=
  @dite _ (J.HasAdmissible W) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ ⊤)

/-- The identity `F(W) ≃ J.Sec W`. -/
def toSec : F.obj.obj (op W) ≃ₗ[ℂ] J.Sec W :=
  LinearEquiv.refl ℂ _

@[simp] lemma toSec_apply (x : F.obj.obj (op W)) : J.toSec W x = x := rfl

@[simp] lemma toSec_symm_apply (x : J.Sec W) : (J.toSec W).symm x = x := rfl

/-- The restriction `J.Sec W → J.Sec W'`, as a `ℂ`-linear map. -/
def resSec {W W' : Opens X} (h : W' ≤ W) : J.Sec W →ₗ[ℂ] J.Sec W' :=
  J.resₗ h

@[simp] lemma resSec_apply {W W' : Opens X} (h : W' ≤ W) (x : J.Sec W) :
    J.resSec h x = F.obj.map (homOfLE h).op x :=
  rfl

variable {W}

lemma isAdmissible_sec (h : J.HasAdmissible W) :
    J.IsAdmissible W (inferInstance : TopologicalSpace (J.Sec W)) := by
  change J.IsAdmissible W
    (@dite _ (J.HasAdmissible W) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ ⊤))
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

lemma topologicalSpace_eq_top (h : ¬ J.HasAdmissible W) :
    (inferInstance : TopologicalSpace (J.Sec W)) = ⊤ := by
  change (@dite _ (J.HasAdmissible W) (Classical.propDecidable _) (fun h ↦ h.choose)
    (fun _ ↦ ⊤)) = ⊤
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Case analysis on the topology of `J.Sec W`. -/
lemma sec_cases (P : TopologicalSpace (F.obj.obj (op W)) → Prop)
    (h₁ : ∀ t, J.IsAdmissible W t → P t) (h₂ : P ⊤) :
    P (inferInstance : TopologicalSpace (J.Sec W)) := by
  by_cases h : J.HasAdmissible W
  · exact h₁ _ (J.isAdmissible_sec h)
  · rw [J.topologicalSpace_eq_top h]
    exact h₂

section Indiscrete

variable {E : Type*} [AddCommGroup E]

lemma isTopologicalAddGroup_top : @IsTopologicalAddGroup E ⊤ _ :=
  letI : TopologicalSpace E := ⊤
  { continuous_add := continuous_top
    continuous_neg := continuous_top }

lemma continuousSMul_top [Module ℂ E] : @ContinuousSMul ℂ E _ _ ⊤ :=
  letI : TopologicalSpace E := ⊤
  ⟨continuous_top⟩

omit [AddCommGroup E] in
lemma firstCountableTopology_top : @FirstCountableTopology E ⊤ :=
  letI : TopologicalSpace E := ⊤
  ⟨fun x ↦ by rw [nhds_top]; infer_instance⟩

lemma locallyConvexSpace_top [Module ℂ E] :
    letI : TopologicalSpace E := ⊤
    LocallyConvexSpace ℝ E := by
  let : TopologicalSpace E := ⊤
  refine ⟨fun x ↦ ⟨fun t ↦ ?_⟩⟩
  rw [nhds_top]
  refine ⟨fun ht ↦ ⟨univ, ⟨univ_mem, convex_univ⟩, by simpa using ht⟩, ?_⟩
  rintro ⟨s, ⟨hs, -⟩, hst⟩
  exact mem_of_superset hs hst

lemma completeSpace_top (htg : @IsTopologicalAddGroup E ⊤ _) :
    @CompleteSpace E (@IsTopologicalAddGroup.rightUniformSpace E _ ⊤ htg) :=
  letI : TopologicalSpace E := ⊤
  letI : UniformSpace E := @IsTopologicalAddGroup.rightUniformSpace E _ ⊤ htg
  ⟨fun {f} _ ↦ ⟨0, by
    change f ≤ @nhds E ⊤ 0
    rw [nhds_top]
    exact le_top⟩⟩

end Indiscrete

variable (W)

instance isTopologicalAddGroup : IsTopologicalAddGroup (J.Sec W) :=
  J.sec_cases (fun t ↦ @IsTopologicalAddGroup _ t _) (fun _ h ↦ h.isTopologicalAddGroup)
    isTopologicalAddGroup_top

instance continuousSMul : ContinuousSMul ℂ (J.Sec W) :=
  J.sec_cases (fun t ↦ @ContinuousSMul ℂ _ _ _ t) (fun _ h ↦ h.continuousSMul) continuousSMul_top

instance continuousSMul_real : ContinuousSMul ℝ (J.Sec W) :=
  IsScalarTower.continuousSMul ℂ

instance firstCountableTopology : FirstCountableTopology (J.Sec W) :=
  J.sec_cases (fun t ↦ @FirstCountableTopology _ t) (fun _ h ↦ h.firstCountableTopology)
    firstCountableTopology_top

instance locallyConvexSpace : LocallyConvexSpace ℝ (J.Sec W) :=
  J.sec_cases (fun t ↦ @LocallyConvexSpace ℝ (F.obj.obj (op W)) _ _ _ _ t)
    (fun _ h ↦ h.locallyConvexSpace) locallyConvexSpace_top

/-- The uniform structure of the topological additive group `J.Sec W`. -/
instance uniformSpace : UniformSpace (J.Sec W) :=
  IsTopologicalAddGroup.rightUniformSpace (J.Sec W)

instance isUniformAddGroup : IsUniformAddGroup (J.Sec W) :=
  isUniformAddGroup_of_addCommGroup

instance completeSpace : CompleteSpace (J.Sec W) :=
  J.sec_cases (fun t ↦ ∀ htg : @IsTopologicalAddGroup _ t _,
      @CompleteSpace _ (@IsTopologicalAddGroup.rightUniformSpace (F.obj.obj (op W)) _ t htg))
    (fun _ h _ ↦ h.completeSpace) (fun htg ↦ completeSpace_top htg) (J.isTopologicalAddGroup W)

variable {W}

/-- The functionals of `J` are continuous on `J.Sec W` when `F(W)` has an admissible topology. -/
lemma continuous_of_mem (h : J.HasAdmissible W) {l : F.obj.obj (op W) →ₗ[ℂ] ℂ} (hl : l ∈ J.S W) :
    Continuous fun x : J.Sec W ↦ l x := by
  have := (J.isAdmissible_sec h).continuous_of_mem l hl
  exact this

/-- A section all of whose functionals vanish is zero. -/
lemma eq_zero_of_forall_sec {x : J.Sec W} (hx : ∀ l ∈ J.S W, l x = 0) : x = 0 :=
  J.eq_zero_of_forall x hx

/-- An admissible topology is Hausdorff: the functionals separate points. -/
lemma t2Space (h : J.HasAdmissible W) : T2Space (J.Sec W) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have : ∃ l ∈ J.S W, l x ≠ l y := by
    by_contra! hc
    refine hxy (sub_eq_zero.mp (J.eq_zero_of_forall_sec fun l hl ↦ ?_))
    rw [show l (x - y) = l x - l y from l.map_sub x y, hc l hl, sub_self]
  obtain ⟨l, hl, hne⟩ := this
  exact separated_by_continuous (J.continuous_of_mem h hl) hne

/-- **Admissible topologies from Fréchet spaces**: if `E` is a complex Fréchet space and
`e : F(W) ≃ E` a `ℂ`-linear isomorphism along which the functionals of `J` are continuous, the
topology induced by `e` is admissible. -/
theorem hasAdmissible_of_linearEquiv {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [FirstCountableTopology E] [CompleteSpace E] [LocallyConvexSpace ℝ E]
    (e : F.obj.obj (op W) ≃ₗ[ℂ] E) (he : ∀ l ∈ J.S W, Continuous fun x : E ↦ l (e.symm x)) :
    J.HasAdmissible W := by
  let t : TopologicalSpace (F.obj.obj (op W)) := TopologicalSpace.induced e inferInstance
  have hind : Topology.IsInducing e := ⟨rfl⟩
  have htg : IsTopologicalAddGroup (F.obj.obj (op W)) :=
    isTopologicalAddGroup_induced (e : F.obj.obj (op W) →+ E)
  -- the uniform structure of the topological group is the one induced by `e`
  have hu : @IsTopologicalAddGroup.rightUniformSpace (F.obj.obj (op W)) _ t htg =
      UniformSpace.comap e inferInstance := by
    refine IsUniformAddGroup.ext (@isUniformAddGroup_of_addCommGroup _ _ t htg)
      (IsUniformAddGroup.comap (e : F.obj.obj (op W) →+ E)) ?_
    rfl
  refine ⟨t, htg, ContinuousSMul.induced e, firstCountableTopology_induced _ _ e, ?_, ?_, ?_⟩
  · exact LocallyConvexSpace.induced ((e : F.obj.obj (op W) →ₗ[ℂ] E).restrictScalars ℝ)
  · rw [hu]
    let : UniformSpace (F.obj.obj (op W)) := UniformSpace.comap e inferInstance
    have hui : IsUniformInducing e := ⟨rfl⟩
    rw [completeSpace_iff_isComplete_range hui, e.surjective.range_eq]
    exact isComplete_univ
  · intro l hl
    have : (fun x : F.obj.obj (op W) ↦ l x) = (fun y : E ↦ l (e.symm y)) ∘ e := by
      funext x
      simp
    rw [this]
    exact (he l hl).comp hind.continuous

end SectionFunctionals

end TopCat.Sheaf
