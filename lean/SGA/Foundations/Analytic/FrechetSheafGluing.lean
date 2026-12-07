/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Topology.Compactness.Lindelof
import SGA.Foundations.Analytic.FrechetClosedGraph
import SGA.Foundations.Analytic.FrechetCompactPerturbation
import SGA.Foundations.Analytic.FrechetQuotient
import SGA.Foundations.Analytic.FrechetSheafSections

/-!
# Gluing admissible Fréchet topologies on the sections of a sheaf

Let `J : TopCat.Sheaf.SectionFunctionals F` be a family of section functionals on a sheaf `F` of
complex vector spaces on a topological space `X` (`SGA.Foundations.Analytic.FrechetSheafSections`).
Admissible topologies on `F(W)` (complex Fréchet topologies making the functionals of `J`
continuous) behave like the Fréchet topologies on the sections of a coherent analytic sheaf:

* `SectionFunctionals.continuous_resSec`, `SectionFunctionals.resCLM`: restrictions between
  open sets with admissible topologies are continuous (closed graph theorem: the graph is cut out
  by the functionals, which are stable under restriction).
* `SectionFunctionals.topologicalSpace_eq_of_isAdmissible`: an admissible topology is unique, so
  it is the topology of `J.Sec W`.
* `SectionFunctionals.secEquivOfLinearEquiv`: a `ℂ`-linear isomorphism `F(W) ≃ E` with a Fréchet
  space `E` along which the functionals are continuous is a homeomorphism `J.Sec W ≃L[ℂ] E`.
* `SectionFunctionals.hasAdmissible_of_le_iSup`, `SectionFunctionals.isClosedEmbedding_resSec_pi`
  (**gluing**): if `W` is covered by countably many opens `V i` with admissible topologies, then
  `F(W)` has one, and `s ↦ (s|_{V i})ᵢ` is a closed embedding `J.Sec W → ∏ i, J.Sec (V i)` (its
  image is the closed subspace of compatible families).
* `SectionFunctionals.hasAdmissible_of_basis`: on a hereditarily Lindelöf space, if every point
  has arbitrarily small open neighbourhoods with admissible topologies, every open has one.
* `SectionFunctionals.isCompactOperator_resSec_of_closure_subset`: if every point has
  arbitrarily small pairs `P' ⊆ P` of opens with compact restriction `F(P) → F(P')` (Montel),
  then the restriction `F(U) → F(V)` is compact whenever `closure V` is a compact subset of `U`.

Two general facts are used: a linear map between Fréchet spaces is continuous as soon as its
compositions with a separating family of continuous functionals on the target are continuous
(`LinearMap.continuous_of_continuous_separating_comp`, from the closed graph theorem), and a map
whose composition with a closed embedding is a compact operator is a compact operator
(`IsCompactOperator.of_isClosedEmbedding_comp`).

Reference: H. Cartan, J.-P. Serre, *Un théorème de finitude concernant les variétés analytiques
compactes*, C. R. Acad. Sci. Paris 237 (1953); H. Grauert, R. Remmert, *Coherent analytic
sheaves*, Chapter V, §6.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology Filter Set Function

universe u

/-- A topological space carrying a family of continuous complex functions which separates points
is Hausdorff. -/
theorem T2Space.of_continuous_separating {E : Type*} [TopologicalSpace E] {κ : Type*}
    (L : κ → E → ℂ) (hsep : ∀ x y : E, (∀ k, L k x = L k y) → x = y)
    (hL : ∀ k, Continuous (L k)) : T2Space E :=
  T2Space.of_injective_continuous (f := fun x k ↦ L k x)
    (fun x y hxy ↦ hsep x y fun k ↦ congr_fun hxy k) (continuous_pi hL)

namespace LinearMap

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  [AddCommGroup E'] [Module ℂ E'] [UniformSpace E'] [IsUniformAddGroup E']
  [ContinuousSMul ℂ E'] [FirstCountableTopology E'] [CompleteSpace E']

/-- A linear map `g : E → E'` between complex Fréchet spaces is continuous as soon as there is a
family `L` of continuous functions on `E'` which separates points and such that every `L k ∘ g`
is continuous (closed graph theorem: the graph of `g` is the intersection of the closed sets
`{(x, y) | L k y = L k (g x)}`). -/
theorem continuous_of_continuous_separating_comp (g : E →ₗ[ℂ] E') {κ : Type*} (L : κ → E' → ℂ)
    (hsep : ∀ x y : E', (∀ k, L k x = L k y) → x = y) (hL : ∀ k, Continuous (L k))
    (hg : ∀ k, Continuous fun x ↦ L k (g x)) : Continuous g := by
  refine g.continuous_of_isClosed_graph_of_firstCountableTopology ?_
  have : (g.graph : Set (E × E')) = ⋂ k, {p | L k p.2 = L k (g p.1)} := by
    ext p
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h k ↦ by rw [h], fun h ↦ hsep _ _ h⟩
  rw [this]
  exact isClosed_iInter fun k ↦
    isClosed_eq ((hL k).comp continuous_snd) ((hg k).comp continuous_fst)

end LinearMap

/-- A map whose composition with a closed embedding is a compact operator is a compact
operator. -/
theorem IsCompactOperator.of_isClosedEmbedding_comp {M₁ M₂ M₃ : Type*} [Zero M₁]
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃] {f : M₁ → M₂}
    {g : M₂ → M₃} (hg : IsClosedEmbedding g) (hgf : IsCompactOperator (g ∘ f)) :
    IsCompactOperator f := by
  obtain ⟨K, hK, hKf⟩ := hgf
  exact ⟨g ⁻¹' K, hg.isCompact_preimage hK, hKf⟩

namespace TopCat.Sheaf.SectionFunctionals

variable {X : TopCat.{u}}
  {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  [∀ W : Opens X, Module ℂ (F.obj.obj (op W))] (J : SectionFunctionals F)

section Basic

variable {W W' W'' : Opens X}

/-- Two sections on which all the functionals of `J` agree are equal. -/
lemma eq_of_forall_eq {x y : F.obj.obj (op W)} (h : ∀ l : J.S W, l.1 x = l.1 y) : x = y := by
  refine sub_eq_zero.mp (J.eq_zero_of_forall _ fun l hl ↦ ?_)
  rw [show l (x - y) = l x - l y from l.map_sub x y, h ⟨l, hl⟩, sub_self]

lemma resSec_resSec (h : W' ≤ W) (h' : W'' ≤ W') (x : J.Sec W) :
    J.resSec h' (J.resSec h x) = J.resSec (h'.trans h) x := by
  change (ConcreteCategory.hom (F.obj.map (homOfLE h').op))
    ((ConcreteCategory.hom (F.obj.map (homOfLE h).op)) ((J.toSec W).symm x)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A functional of `J` on `F(W')` composed with the restriction `F(W) → F(W')` is continuous on
`J.Sec W` when `F(W)` has an admissible topology. -/
lemma continuous_comp_resSec (hW : J.HasAdmissible W) (h : W' ≤ W)
    {l : F.obj.obj (op W') →ₗ[ℂ] ℂ} (hl : l ∈ J.S W') :
    Continuous fun x : J.Sec W ↦ l (J.resSec h x) := by
  obtain ⟨l', hl', hl'l⟩ := J.comp_mem h l hl
  have : (fun x : J.Sec W ↦ l (J.resSec h x)) = fun x : J.Sec W ↦ l' x := by
    funext x
    exact (hl'l x).symm
  rw [this]
  exact J.continuous_of_mem hW hl'

/-- An admissible topology is Hausdorff. -/
lemma t2Space_of_isAdmissible {t : TopologicalSpace (F.obj.obj (op W))}
    (ht : J.IsAdmissible W t) : @T2Space (F.obj.obj (op W)) t :=
  @T2Space.of_continuous_separating _ t _ (fun (l : J.S W) x ↦ l.1 x)
    (fun _ _ h ↦ J.eq_of_forall_eq h) fun l ↦ ht.continuous_of_mem l.1 l.2

/-- **Continuity of restrictions**: the restriction `J.Sec W → J.Sec W'` is continuous when
`F(W)` and `F(W')` have admissible topologies (closed graph theorem). -/
theorem continuous_resSec (hW : J.HasAdmissible W) (hW' : J.HasAdmissible W') (h : W' ≤ W) :
    Continuous (J.resSec h) := by
  have := J.t2Space hW
  exact (J.resSec h).continuous_of_continuous_separating_comp
    (fun (l : J.S W') (x : J.Sec W') ↦ l.1 x) (fun _ _ hxy ↦ J.eq_of_forall_eq hxy)
    (fun l ↦ J.continuous_of_mem hW' l.2) fun l ↦ J.continuous_comp_resSec hW h l.2

/-- The restriction `J.Sec W → J.Sec W'` between open sets with admissible topologies, as a
continuous `ℂ`-linear map. -/
def resCLM (hW : J.HasAdmissible W) (hW' : J.HasAdmissible W') (h : W' ≤ W) :
    J.Sec W →L[ℂ] J.Sec W' :=
  ⟨J.resSec h, J.continuous_resSec hW hW' h⟩

@[simp] lemma resCLM_apply (hW : J.HasAdmissible W) (hW' : J.HasAdmissible W') (h : W' ≤ W)
    (x : J.Sec W) : J.resCLM hW hW' h x = J.resSec h x :=
  rfl

@[simp] lemma coe_resCLM (hW : J.HasAdmissible W) (hW' : J.HasAdmissible W') (h : W' ≤ W) :
    (J.resCLM hW hW' h : J.Sec W →ₗ[ℂ] J.Sec W') = J.resSec h :=
  rfl

/-- **Uniqueness of admissible topologies**: an admissible topology on `F(W)` is the topology of
`J.Sec W`. -/
theorem topologicalSpace_eq_of_isAdmissible {t : TopologicalSpace (F.obj.obj (op W))}
    (ht : J.IsAdmissible W t) : (inferInstance : TopologicalSpace (J.Sec W)) = t := by
  have hW : J.HasAdmissible W := ⟨t, ht⟩
  have := J.t2Space hW
  let : TopologicalSpace (F.obj.obj (op W)) := t
  have : IsTopologicalAddGroup (F.obj.obj (op W)) := ht.isTopologicalAddGroup
  let : UniformSpace (F.obj.obj (op W)) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (F.obj.obj (op W)) := isUniformAddGroup_of_addCommGroup
  have : ContinuousSMul ℂ (F.obj.obj (op W)) := ht.continuousSMul
  have : FirstCountableTopology (F.obj.obj (op W)) := ht.firstCountableTopology
  have : CompleteSpace (F.obj.obj (op W)) := ht.completeSpace
  have : T2Space (F.obj.obj (op W)) := J.t2Space_of_isAdmissible ht
  have h₁ : Continuous (J.toSec W) :=
    (J.toSec W).toLinearMap.continuous_of_continuous_separating_comp
      (fun (l : J.S W) (x : J.Sec W) ↦ l.1 x) (fun _ _ hxy ↦ J.eq_of_forall_eq hxy)
      (fun l ↦ J.continuous_of_mem hW l.2) fun l ↦ ht.continuous_of_mem l.1 l.2
  have h₂ : Continuous (J.toSec W).symm :=
    (J.toSec W).symm.toLinearMap.continuous_of_continuous_separating_comp
      (fun (l : J.S W) (x : F.obj.obj (op W)) ↦ l.1 x) (fun _ _ hxy ↦ J.eq_of_forall_eq hxy)
      (fun l ↦ ht.continuous_of_mem l.1 l.2) fun l ↦ J.continuous_of_mem hW l.2
  exact le_antisymm (continuous_id_iff_le.1 h₂) (continuous_id_iff_le.1 h₁)

end Basic

section Transport

variable {W : Opens X} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [FirstCountableTopology E] [CompleteSpace E] [LocallyConvexSpace ℝ E]
  (e : F.obj.obj (op W) ≃ₗ[ℂ] E) (he : ∀ l ∈ J.S W, Continuous fun x : E ↦ l (e.symm x))

/-- A `ℂ`-linear isomorphism `e : F(W) ≃ E` with a complex Fréchet space `E` along which the
functionals of `J` are continuous is a homeomorphism `J.Sec W ≃ E` (by
`SectionFunctionals.hasAdmissible_of_linearEquiv`, `F(W)` has an admissible topology, and both
`e` and its inverse are continuous by the closed graph theorem). -/
def secEquivOfLinearEquiv : J.Sec W ≃L[ℂ] E where
  toLinearEquiv := (J.toSec W).symm.trans e
  continuous_toFun := by
    have hW := J.hasAdmissible_of_linearEquiv e he
    have := J.t2Space hW
    exact ((J.toSec W).symm.trans e).toLinearMap.continuous_of_continuous_separating_comp
      (fun (l : J.S W) (x : E) ↦ l.1 (e.symm x))
      (fun _ _ hxy ↦ e.symm.injective (J.eq_of_forall_eq hxy)) (fun l ↦ he l.1 l.2)
      fun l ↦ (J.continuous_of_mem hW l.2).congr fun x ↦
        (congrArg l.1 (e.symm_apply_apply x)).symm
  continuous_invFun := by
    have hW := J.hasAdmissible_of_linearEquiv e he
    have : T2Space E := T2Space.of_continuous_separating
      (fun (l : J.S W) (x : E) ↦ l.1 (e.symm x))
      (fun _ _ hxy ↦ e.symm.injective (J.eq_of_forall_eq hxy)) fun l ↦ he l.1 l.2
    exact ((J.toSec W).symm.trans e).symm.toLinearMap.continuous_of_continuous_separating_comp
      (fun (l : J.S W) (x : J.Sec W) ↦ l.1 x) (fun _ _ hxy ↦ J.eq_of_forall_eq hxy)
      (fun l ↦ J.continuous_of_mem hW l.2) fun l ↦ he l.1 l.2

@[simp] lemma secEquivOfLinearEquiv_apply (x : J.Sec W) :
    J.secEquivOfLinearEquiv e he x = e x :=
  rfl

@[simp] lemma secEquivOfLinearEquiv_symm_apply (x : E) :
    (J.secEquivOfLinearEquiv e he).symm x = e.symm x :=
  rfl

end Transport

section Gluing

variable {W : Opens X} {ι : Type*} (V : ι → Opens X) (hV : ∀ i, V i ≤ W)

/-- The restrictions `J.Sec W → ∏ i, J.Sec (V i)`. -/
def resPi : J.Sec W →ₗ[ℂ] ∀ i, J.Sec (V i) :=
  LinearMap.pi fun i ↦ J.resSec (hV i)

@[simp] lemma resPi_apply (x : J.Sec W) (i : ι) : J.resPi V hV x i = J.resSec (hV i) x :=
  rfl

variable {V}

lemma resPi_injective (hcov : W ≤ ⨆ i, V i) : Injective (J.resPi V hV) := fun x y hxy ↦
  TopCat.Sheaf.eq_of_locally_eq' F V W (fun i ↦ homOfLE (hV i)) hcov x y fun i ↦
    congr_fun hxy i

/-- The image of the restrictions `J.Sec W → ∏ i, J.Sec (V i)` is the set of compatible
families (sheaf condition). -/
lemma range_resPi (hcov : W ≤ ⨆ i, V i) :
    (LinearMap.range (J.resPi V hV) : Set (∀ i, J.Sec (V i))) =
      {f | ∀ i j, J.resSec (inf_le_left : V i ⊓ V j ≤ V i) (f i) =
        J.resSec (inf_le_right : V i ⊓ V j ≤ V j) (f j)} := by
  ext f
  constructor
  · rintro ⟨s, rfl⟩ i j
    simp only [resPi_apply, resSec_resSec]
  · intro hf
    obtain ⟨s, hs, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' F V W (fun i ↦ homOfLE (hV i)) hcov f
        (by intro i j; exact hf i j)
    exact ⟨s, funext hs⟩

/-- The compatible families form a closed subspace of `∏ i, J.Sec (V i)`: compatibility on
`V i ⊓ V j` is tested by the functionals of `J`. -/
lemma isClosed_range_resPi (hcov : W ≤ ⨆ i, V i) (h : ∀ i, J.HasAdmissible (V i)) :
    IsClosed (LinearMap.range (J.resPi V hV) : Set (∀ i, J.Sec (V i))) := by
  rw [J.range_resPi hV hcov]
  have : {f : ∀ i, J.Sec (V i) | ∀ i j, J.resSec (inf_le_left : V i ⊓ V j ≤ V i) (f i) =
        J.resSec (inf_le_right : V i ⊓ V j ≤ V j) (f j)} =
      ⋂ i, ⋂ j, ⋂ l : J.S (V i ⊓ V j),
        {f | l.1 (J.resSec (inf_le_left : V i ⊓ V j ≤ V i) (f i)) =
          l.1 (J.resSec (inf_le_right : V i ⊓ V j ≤ V j) (f j))} := by
    ext f
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hf i j l ↦ by rw [hf i j], fun hf i j ↦ J.eq_of_forall_eq (hf i j)⟩
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun l ↦
    isClosed_eq ((J.continuous_comp_resSec (h i) _ l.2).comp (continuous_apply i))
      ((J.continuous_comp_resSec (h j) _ l.2).comp (continuous_apply j))

/-- `F(W)` is isomorphic to the space of compatible families on the cover `V`. -/
def resPiEquiv (hcov : W ≤ ⨆ i, V i) : F.obj.obj (op W) ≃ₗ[ℂ] LinearMap.range (J.resPi V hV) :=
  (J.toSec W).trans (LinearEquiv.ofInjective _ (J.resPi_injective hV hcov))

lemma resPi_resPiEquiv_symm (hcov : W ≤ ⨆ i, V i) (f : LinearMap.range (J.resPi V hV)) :
    J.resPi V hV ((J.resPiEquiv hV hcov).symm f) = f := by
  change J.resPi V hV
    ((LinearEquiv.ofInjective (J.resPi V hV) (J.resPi_injective hV hcov)).symm f) = f
  exact LinearEquiv.ofInjective_symm_apply _ f

/-- The functionals of `J` on `F(W)` are continuous on the space of compatible families: each one
factors through the restriction to some `V i` (`SectionFunctionals.exists_mem_forall`). -/
lemma continuous_resPiEquiv_symm (hcov : W ≤ ⨆ i, V i) (h : ∀ i, J.HasAdmissible (V i)) :
    ∀ l ∈ J.S W, Continuous fun x : LinearMap.range (J.resPi V hV) ↦
      l ((J.resPiEquiv hV hcov).symm x) := by
  intro l hl
  obtain ⟨y, hyW, hy⟩ := J.exists_mem_forall l hl
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov hyW)
  obtain ⟨l', hl', hll'⟩ := hy (V i) (hV i) hi
  have : (fun x : LinearMap.range (J.resPi V hV) ↦ l ((J.resPiEquiv hV hcov).symm x)) =
      fun x : LinearMap.range (J.resPi V hV) ↦ l' (x.1 i) := by
    funext x
    rw [hll']
    exact congrArg l' (congr_fun (J.resPi_resPiEquiv_symm hV hcov x) i)
  rw [this]
  exact (J.continuous_of_mem (h i) hl').comp ((continuous_apply i).comp continuous_subtype_val)

/-- **Gluing of admissible topologies**: if `W` is covered by countably many opens `V i ⊆ W`
with admissible topologies, then `F(W)` has an admissible topology. -/
theorem hasAdmissible_of_le_iSup [Countable ι] (V : ι → Opens X) (hV : ∀ i, V i ≤ W)
    (hcov : W ≤ ⨆ i, V i)
    (h : ∀ i, J.HasAdmissible (V i)) : J.HasAdmissible W := by
  have : CompleteSpace (LinearMap.range (J.resPi V hV)) :=
    (J.isClosed_range_resPi hV hcov h).completeSpace_coe
  exact J.hasAdmissible_of_linearEquiv (J.resPiEquiv hV hcov)
    (J.continuous_resPiEquiv_symm hV hcov h)

/-- If `W` is covered by countably many opens `V i ⊆ W` with admissible topologies, the
restrictions `s ↦ (s|_{V i})ᵢ` form a closed embedding `J.Sec W → ∏ i, J.Sec (V i)` (`F(W)` has
an admissible topology by `SectionFunctionals.hasAdmissible_of_le_iSup`). -/
theorem isClosedEmbedding_resSec_pi [Countable ι] (V : ι → Opens X) (hV : ∀ i, V i ≤ W)
    (hcov : W ≤ ⨆ i, V i)
    (h : ∀ i, J.HasAdmissible (V i)) :
    IsClosedEmbedding fun s : J.Sec W ↦ fun i ↦ J.resSec (hV i) s := by
  have : CompleteSpace (LinearMap.range (J.resPi V hV)) :=
    (J.isClosed_range_resPi hV hcov h).completeSpace_coe
  let Ψ := J.secEquivOfLinearEquiv (J.resPiEquiv hV hcov) (J.continuous_resPiEquiv_symm hV hcov h)
  have : (fun s : J.Sec W ↦ fun i ↦ J.resSec (hV i) s) = Subtype.val ∘ Ψ := rfl
  rw [this]
  exact (J.isClosed_range_resPi hV hcov h).isClosedEmbedding_subtypeVal.comp
    Ψ.toHomeomorph.isClosedEmbedding

/-- **Admissible topologies from a basis**: on a hereditarily Lindelöf space (e.g. a second
countable one), if every point has arbitrarily small open neighbourhoods `P` such that `F(P)` has
an admissible topology, then `F(W)` has an admissible topology for every open `W`. -/
theorem hasAdmissible_of_basis [HereditarilyLindelofSpace X]
    (hB : ∀ (x : X) (O : Opens X), x ∈ O → ∃ P : Opens X, x ∈ P ∧ P ≤ O ∧ J.HasAdmissible P)
    (W : Opens X) : J.HasAdmissible W := by
  choose P hxP hPW hP using fun x : W ↦ hB x.1 W x.2
  obtain ⟨t, htc, ht⟩ := eq_open_union_countable (fun x : W ↦ (P x : Set X)) fun x ↦ (P x).isOpen
  have : Countable t := htc.to_subtype
  refine J.hasAdmissible_of_le_iSup (fun x : t ↦ P x.1) (fun x ↦ hPW x.1) ?_ fun x ↦ hP x.1
  intro y hy
  have : y ∈ ⋃ x ∈ t, (P x : Set X) := by
    rw [ht]
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxP _⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 this
  exact Opens.mem_iSup.2 ⟨⟨x, hxt⟩, hyx⟩

end Gluing

/-- **Compactness of restrictions** (Cartan–Serre): assume that every `F(W)` has an admissible
topology and that every point has arbitrarily small pairs of open neighbourhoods `P' ⊆ P` with
compact restriction `J.Sec P → J.Sec P'`. Then the restriction `J.Sec U → J.Sec V` is a compact
operator whenever `closure V` is compact and contained in `U`. -/
theorem isCompactOperator_resSec_of_closure_subset (hall : ∀ W : Opens X, J.HasAdmissible W)
    (hpair : ∀ (x : X) (O : Opens X), x ∈ O → ∃ (P P' : Opens X) (h : P' ≤ P), x ∈ P' ∧ P ≤ O ∧
      IsCompactOperator (J.resSec h))
    {U V : Opens X} (h : V ≤ U) (hc : IsCompact (closure (V : Set X)))
    (hcl : closure (V : Set X) ⊆ U) : IsCompactOperator (J.resSec h) := by
  choose P P' hPP' hxP' hPU hcpt using fun x : closure (V : Set X) ↦ hpair x.1 U (hcl x.2)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x ↦ (P' x : Set X)) (fun x ↦ (P' x).isOpen)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hxP' _⟩
  let Vk : t → Opens X := fun k ↦ P' k.1 ⊓ V
  have hVk : ∀ k, Vk k ≤ V := fun k ↦ inf_le_right
  have hcov : V ≤ ⨆ k, Vk k := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (subset_closure hy))
    exact Opens.mem_iSup.2 ⟨⟨x, hxt⟩, ⟨hyx, hy⟩⟩
  refine IsCompactOperator.of_isClosedEmbedding_comp
    (J.isClosedEmbedding_resSec_pi Vk hVk hcov fun k ↦ hall _) ?_
  let C : J.Sec U →L[ℂ] ∀ k : t, J.Sec (P k.1) :=
    ContinuousLinearMap.pi fun k ↦ J.resCLM (hall _) (hall _) (hPU k.1)
  have hB : IsCompactOperator fun (s : ∀ k : t, J.Sec (P k.1)) k ↦ J.resSec (hPP' k.1) (s k) :=
    IsCompactOperator.piMap fun k ↦ hcpt k.1
  have hA : Continuous fun (s : ∀ k : t, J.Sec (P' k.1)) k ↦
      J.resSec (inf_le_left : Vk k ≤ P' k.1) (s k) :=
    continuous_pi fun k ↦ (J.continuous_resSec (hall _) (hall _) _).comp (continuous_apply k)
  have key : ((fun s : J.Sec V ↦ fun k ↦ J.resSec (hVk k) s) ∘ J.resSec h) =
      (fun (s : ∀ k : t, J.Sec (P' k.1)) k ↦ J.resSec (inf_le_left : Vk k ≤ P' k.1) (s k)) ∘
        ((fun (s : ∀ k : t, J.Sec (P k.1)) k ↦ J.resSec (hPP' k.1) (s k)) ∘ C) := by
    funext s k
    simp only [Function.comp_apply, C, ContinuousLinearMap.pi_apply, resCLM_apply,
      resSec_resSec]
  rw [key]
  exact (hB.comp_clm C).continuous_comp hA

end TopCat.Sheaf.SectionFunctionals
