/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentFrechet
import SGA.Foundations.Analytic.FrechetClosedGraph

/-!
# Fréchet spaces of sections of coherent sheaves over arbitrary opens

Let `M` be a module over the structure sheaf of the open subspace `Ω` of `ℂ^σ` and `W ⊆ ℂ^σ` an
open set. A *cover presentation* of `M(W)` (`AnalyticGeometry.CoverPresentation M W`) is a
countable family of opens `Pₙ ⊆ W` covering `W` (for a coherent `M`, e.g. small rational boxes)
with presentations of the `M(Pₙ)` (`AnalyticGeometry.SectionPresentation`). Then:

* the compatible families in `∏ₙ M(Pₙ)` form a closed subspace `c.Space` of the countable product
  of the Fréchet spaces of the presentations (`CoverPresentation.isClosed_compat`, from Cartan's
  closure theorem applied on the `Pₙ ∩ Pₘ`), so `c.Space` is a Fréchet space, and the sheaf
  property identifies it with `M(W)` (`CoverPresentation.equiv`);
* restriction `M(W) → M(W')` for `W' ⊆ W` is continuous for any cover presentations
  (`CoverPresentation.restrictCLM`, by the closed graph theorem
  `LinearMap.continuous_of_isClosed_graph_of_firstCountableTopology`); in particular the Fréchet
  structure does not depend on the cover presentation (`CoverPresentation.spaceEquiv`).

For a coherent `M` and `W` inside a neighbourhood on whose boxes `M` has presentations, cover
presentations by countably many boxes exist (`AnalyticGeometry.nonempty_coverPresentation`). A
presentation of `M(W)` is a cover presentation (the constant cover) with the same Fréchet space
(`SectionPresentation.toCoverPresentationEquiv`). The compactness of the restriction for
`W' ⋐ W` is proved here only when the closure of `W'` lies in one member of the cover and `M(W')`
has a presentation (`CoverPresentation.isCompactOperator_restrictToPresentation`); the general
case needs presentations on small boxes covering the closure of `W'`.

References: Grauert–Remmert, *Theory of Stein spaces*, Chapter V, §6; Gunning–Rossi, *Analytic
functions of several complex variables*, VIII.A.
-/

noncomputable section

-- as in `SGA.Foundations.Analytic.CoherentFrechet`: the sections of the restricted structure sheaf
-- are only defeq to `analyticSections` after unfolding
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry Topology Filter Set

namespace AnalyticGeometry

open LocallyRingedSpace Modules

variable {σ : Type} [Fintype σ] {Ω : Opens (TopCat.of (σ → ℂ))}
  {M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules}

lemma holomorphicRestrict_holomorphicConst {W W' : Opens (σ → ℂ)} (h : W' ≤ W) (c : ℂ) :
    holomorphicRestrict h (holomorphicConst W c) = holomorphicConst W' c :=
  rfl

/-- The germ of a restriction is the germ of the section. -/
lemma germ_sectionsRestrict {W W' : Opens (σ → ℂ)} (h : W' ≤ W) (s : sectionsOn M W) (y : Ω)
    (hy : y ∈ TopCat.Sheaf.openPreimage Ω W') :
    M.presheaf.germ _ y hy (sectionsRestrict M h s) =
      M.presheaf.germ (TopCat.Sheaf.openPreimage Ω W) y (h hy) s :=
  M.presheaf.germ_res_apply (homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone h)) y
    hy s

/-- The restriction of `∑ aᵢ gᵢ`. -/
lemma sectionsRestrict_sum_smul {W W' : Opens (σ → ℂ)} (h : W' ≤ W) {ι : Type*} [Fintype ι]
    (a : ι → holomorphicFunctions W) (g : ι → sectionsOn M W) :
    sectionsRestrict M h (∑ i, holomorphicSection Ω W (a i) • g i) =
      ∑ i, holomorphicSection Ω W' (holomorphicRestrict h (a i)) • sectionsRestrict M h (g i) := by
  simp only [map_sum, sectionsRestrict_smul]

namespace SectionPresentation

variable {A B U : Opens (σ → ℂ)} (p : SectionPresentation M A) (q : SectionPresentation M B)

/-- For presentations `p` of `M(A)` and `q` of `M(B)` and an open `U ⊆ A ∩ B`, the pairs of
sections over `A` and `B` which agree on `U` form a closed subset of `p.Space × q.Space`. -/
theorem isClosed_setOf_sectionsRestrict_eq (hA : U ≤ A) (hB : U ≤ B) :
    IsClosed {uv : p.Space × q.Space |
      sectionsRestrict M hA (p.equiv uv.1) = sectionsRestrict M hB (q.equiv uv.2)} := by
  have hq : IsQuotientMap (Prod.map p.mkQ q.mkQ) :=
    (p.isOpenQuotientMap_mkQ.prodMap q.isOpenQuotientMap_mkQ).isQuotientMap
  rw [← hq.isClosed_preimage]
  let G : Fin p.r ⊕ Fin q.r → sectionsOn M U :=
    Sum.elim (fun i ↦ sectionsRestrict M hA (p.gen i)) fun j ↦ sectionsRestrict M hB (q.gen j)
  let L : (Fin p.r → holomorphicFunctions A) × (Fin q.r → holomorphicFunctions B) →
      Fin p.r ⊕ Fin q.r → holomorphicFunctions U := fun ab ↦
    Sum.elim (fun i ↦ holomorphicRestrict hA (ab.1 i)) fun j ↦ -holomorphicRestrict hB (ab.2 j)
  have hL : Continuous L := by
    refine continuous_pi fun k ↦ ?_
    rcases k with i | j
    · exact (holomorphicRestrict hA).continuous.comp ((continuous_apply i).comp continuous_fst)
    · exact ((holomorphicRestrict hB).continuous.comp
        ((continuous_apply j).comp continuous_snd)).neg
  have : Prod.map p.mkQ q.mkQ ⁻¹' {uv : p.Space × q.Space |
      sectionsRestrict M hA (p.equiv uv.1) = sectionsRestrict M hB (q.equiv uv.2)} =
      L ⁻¹' {c | ∑ k, holomorphicSection Ω U (c k) • G k = 0} := by
    ext ⟨a, b⟩
    simp only [mem_preimage, Prod.map_apply, mem_ofPred_eq, equiv_mkQ, map_apply,
      sectionsRestrict_sum_smul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, L, G,
      map_neg, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
  rw [this]
  exact (isClosed_setOf_sum_smul_eq_zero G).preimage hL

end SectionPresentation

/-- A **cover presentation** of the sections of `M` over an open `W ⊆ ℂ^σ`: a countable family of
opens `Pₙ ⊆ W` covering `W`, with presentations of the `M(Pₙ)`. -/
structure CoverPresentation (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    (W : Opens (σ → ℂ)) where
  /-- The members of the cover. -/
  P : ℕ → Opens (σ → ℂ)
  le : ∀ n, P n ≤ W
  subset_iUnion : (W : Set (σ → ℂ)) ⊆ ⋃ n, (P n : Set (σ → ℂ))
  /-- Presentations of the sections over the members of the cover. -/
  pres : ∀ n, SectionPresentation M (P n)

namespace CoverPresentation

variable {W : Opens (σ → ℂ)} (c : CoverPresentation M W)

/-- The compatible families of sections over the members of the cover. -/
def compat : Submodule ℂ (∀ n, (c.pres n).Space) where
  carrier := {x | ∀ n m, sectionsRestrict M (inf_le_left : c.P n ⊓ c.P m ≤ c.P n)
    ((c.pres n).equiv (x n)) = sectionsRestrict M inf_le_right ((c.pres m).equiv (x m))}
  add_mem' {x y} hx hy n m := by
    simp only [Pi.add_apply, map_add]
    rw [hx n m, hy n m]
  zero_mem' n m := by simp only [Pi.zero_apply, map_zero]
  smul_mem' a x hx n m := by
    simp only [Pi.smul_apply, SectionPresentation.equiv_smul, sectionsRestrict_smul,
      holomorphicRestrict_holomorphicConst]
    rw [hx n m]

/-- The compatible families form a closed subspace. -/
theorem isClosed_compat : IsClosed (c.compat : Set (∀ n, (c.pres n).Space)) := by
  have : (c.compat : Set (∀ n, (c.pres n).Space)) = ⋂ n, ⋂ m,
      (fun x : ∀ n, (c.pres n).Space ↦ (x n, x m)) ⁻¹'
        {uv | sectionsRestrict M (inf_le_left : c.P n ⊓ c.P m ≤ c.P n) ((c.pres n).equiv uv.1) =
          sectionsRestrict M inf_le_right ((c.pres m).equiv uv.2)} := by
    ext x
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun m ↦
    ((c.pres n).isClosed_setOf_sectionsRestrict_eq (c.pres m) _ _).preimage
      ((continuous_apply n).prodMk (continuous_apply m))

/-- The Fréchet space of `M(W)` defined by a cover presentation: the closed subspace of compatible
families in `∏ₙ M(Pₙ)`. -/
abbrev Space : Type :=
  c.compat

instance : CompleteSpace c.Space :=
  c.isClosed_compat.completeSpace_coe

example : IsUniformAddGroup c.Space := inferInstance
example : FirstCountableTopology c.Space := inferInstance
example : T2Space c.Space := inferInstance
example : LocallyConvexSpace ℝ c.Space := inferInstance
example : ContinuousSMul ℂ c.Space := inferInstance
example : IsScalarTower ℝ ℂ c.Space := inferInstance

/-- The restriction maps `M(W) → M(Pₙ)` as a map to compatible families. -/
def toSpace : sectionsOn M W →+ c.Space where
  toFun s := ⟨fun n ↦ (c.pres n).equiv.symm (sectionsRestrict M (c.le n) s), fun n m ↦ by
    simp only [AddEquiv.apply_symm_apply, sectionsRestrict_sectionsRestrict]⟩
  map_zero' := Subtype.ext (funext fun n ↦ by
    change (c.pres n).equiv.symm (sectionsRestrict M (c.le n) 0) = 0
    rw [map_zero, map_zero])
  map_add' s t := Subtype.ext (funext fun n ↦ by
    change (c.pres n).equiv.symm (sectionsRestrict M (c.le n) (s + t)) =
      (c.pres n).equiv.symm (sectionsRestrict M (c.le n) s) +
        (c.pres n).equiv.symm (sectionsRestrict M (c.le n) t)
    rw [map_add, map_add])

@[simp] lemma equiv_toSpace (s : sectionsOn M W) (n : ℕ) :
    (c.pres n).equiv ((c.toSpace s : ∀ n, (c.pres n).Space) n) = sectionsRestrict M (c.le n) s :=
  AddEquiv.apply_symm_apply _ _

/-- The cover of `W ∩ Ω` by the `Pₙ ∩ Ω`. -/
lemma openPreimage_le_iSup :
    TopCat.Sheaf.openPreimage Ω W ≤ ⨆ n, TopCat.Sheaf.openPreimage Ω (c.P n) := by
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (c.subset_iUnion hy)
  rw [Opens.mem_iSup]
  exact ⟨n, hn⟩

lemma toSpace_injective : Function.Injective c.toSpace := by
  intro s t hst
  refine TopCat.Sheaf.eq_of_locally_eq' M.toAbSheaf
    (fun n ↦ TopCat.Sheaf.openPreimage Ω (c.P n)) _
    (fun n ↦ homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone (c.le n)))
    c.openPreimage_le_iSup s t fun n ↦ ?_
  have := congrArg (fun x : c.Space ↦ (c.pres n).equiv ((x : ∀ n, (c.pres n).Space) n)) hst
  simp only [equiv_toSpace] at this
  exact this

lemma toSpace_surjective : Function.Surjective c.toSpace := by
  intro x
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' M.toAbSheaf
    (fun n ↦ TopCat.Sheaf.openPreimage Ω (c.P n)) _
    (fun n ↦ homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone (c.le n)))
    c.openPreimage_le_iSup (fun n ↦ (c.pres n).equiv ((x : ∀ n, (c.pres n).Space) n))
    (fun n m ↦ x.2 n m)
  refine ⟨s, Subtype.ext (funext fun n ↦ (c.pres n).equiv.injective ?_)⟩
  rw [equiv_toSpace]
  exact hs n

/-- The identification of the Fréchet space `c.Space` with `M(W)`. -/
def equiv : c.Space ≃+ sectionsOn M W :=
  (AddEquiv.ofBijective c.toSpace ⟨c.toSpace_injective, c.toSpace_surjective⟩).symm

@[simp] lemma equiv_symm_apply (s : sectionsOn M W) : c.equiv.symm s = c.toSpace s :=
  rfl

/-- The restriction of `c.equiv x` to `Pₙ` is the `n`-th component of `x`. -/
lemma sectionsRestrict_equiv (x : c.Space) (n : ℕ) :
    sectionsRestrict M (c.le n) (c.equiv x) =
      (c.pres n).equiv ((x : ∀ n, (c.pres n).Space) n) := by
  rw [← equiv_toSpace, ← equiv_symm_apply, AddEquiv.symm_apply_apply]

/-- `c.equiv` is `ℂ`-linear for the action of `ℂ` on `M(W)` by constant functions. -/
lemma equiv_smul (a : ℂ) (x : c.Space) :
    c.equiv (a • x) = holomorphicSection Ω W (holomorphicConst W a) • c.equiv x := by
  apply c.toSpace_injective
  ext n
  apply (c.pres n).equiv.injective
  rw [← equiv_symm_apply, ← equiv_symm_apply, AddEquiv.symm_apply_apply, equiv_symm_apply,
    equiv_toSpace, sectionsRestrict_smul, holomorphicRestrict_holomorphicConst,
    sectionsRestrict_equiv]
  exact SectionPresentation.equiv_smul _ a _

/-! ### Restriction maps -/

/-- Sections over `W'` are determined by their restrictions to the `W' ∩ Pₙ` for a cover
presentation `c` of `M(W)`, `W' ⊆ W`. -/
lemma eq_of_sectionsRestrict_inf_eq {W' : Opens (σ → ℂ)} (h : W' ≤ W) {s t : sectionsOn M W'}
    (hst : ∀ n, sectionsRestrict M (inf_le_left : W' ⊓ c.P n ≤ W') s =
      sectionsRestrict M inf_le_left t) : s = t := by
  refine TopCat.Sheaf.eq_of_locally_eq' M.toAbSheaf
    (fun n ↦ TopCat.Sheaf.openPreimage Ω (W' ⊓ c.P n)) _
    (fun n ↦ homOfLE ((Opens.map (TopCat.Sheaf.openInclusion Ω)).monotone inf_le_left))
    (fun y hy ↦ ?_) s t hst
  obtain ⟨n, hn⟩ := mem_iUnion.mp (c.subset_iUnion (h hy))
  rw [Opens.mem_iSup]
  exact ⟨n, hy, hn⟩

variable {W' : Opens (σ → ℂ)} (c' : CoverPresentation M W') (h : W' ≤ W)

/-- The restriction `M(W) → M(W')` as a linear map between the spaces of cover presentations. -/
def restrictLinearMap : c.Space →ₗ[ℂ] c'.Space where
  toFun x := c'.toSpace (sectionsRestrict M h (c.equiv x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    apply c'.equiv.injective
    simp only [RingHom.id_apply, ← equiv_symm_apply, AddEquiv.apply_symm_apply, equiv_smul,
      sectionsRestrict_smul, holomorphicRestrict_holomorphicConst]

lemma equiv_restrictLinearMap (x : c.Space) :
    c'.equiv (c.restrictLinearMap c' h x) = sectionsRestrict M h (c.equiv x) := by
  change c'.equiv (c'.equiv.symm _) = _
  rw [AddEquiv.apply_symm_apply]

/-- The graph of the restriction is closed. -/
theorem isClosed_graph_restrictLinearMap :
    IsClosed ((c.restrictLinearMap c' h).graph : Set (c.Space × c'.Space)) := by
  have : ((c.restrictLinearMap c' h).graph : Set (c.Space × c'.Space)) = ⋂ m, ⋂ n,
      (fun xy : c.Space × c'.Space ↦
        (((xy.2 : ∀ m, (c'.pres m).Space) m), ((xy.1 : ∀ n, (c.pres n).Space) n))) ⁻¹'
        {uv | sectionsRestrict M (inf_le_left : c'.P m ⊓ c.P n ≤ c'.P m)
            ((c'.pres m).equiv uv.1) =
          sectionsRestrict M inf_le_right ((c.pres n).equiv uv.2)} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_preimage,
      mem_ofPred_eq]
    constructor
    · rintro rfl m n
      rw [← sectionsRestrict_equiv, equiv_restrictLinearMap, ← sectionsRestrict_equiv,
        sectionsRestrict_sectionsRestrict, sectionsRestrict_sectionsRestrict,
        sectionsRestrict_sectionsRestrict]
    · intro hxy
      apply c'.equiv.injective
      rw [equiv_restrictLinearMap]
      refine c'.eq_of_sectionsRestrict_inf_eq le_rfl fun m ↦ ?_
      rw [sectionsRestrict_sectionsRestrict]
      refine c.eq_of_sectionsRestrict_inf_eq (inf_le_left.trans h) fun n ↦ ?_
      simp only [sectionsRestrict_sectionsRestrict]
      have := congrArg (sectionsRestrict M (show (W' ⊓ c'.P m) ⊓ c.P n ≤ c'.P m ⊓ c.P n from
        inf_le_inf_right _ inf_le_right)) (hxy m n)
      rw [← sectionsRestrict_equiv, ← sectionsRestrict_equiv] at this
      simp only [sectionsRestrict_sectionsRestrict] at this
      exact this
  rw [this]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
    ((c'.pres m).isClosed_setOf_sectionsRestrict_eq (c.pres n) _ _).preimage
      (((continuous_apply m).comp (continuous_subtype_val.comp continuous_snd)).prodMk
        ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)))

/-- The **restriction** `M(W) → M(W')` for `W' ⊆ W`, a continuous linear map between the Fréchet
spaces of any cover presentations (closed graph theorem). -/
def restrictCLM : c.Space →L[ℂ] c'.Space where
  toLinearMap := c.restrictLinearMap c' h
  cont := (c.restrictLinearMap c' h).continuous_of_isClosed_graph_of_firstCountableTopology
    (c.isClosed_graph_restrictLinearMap c' h)

/-- `restrictCLM` is the restriction of sections. -/
theorem equiv_restrictCLM (x : c.Space) :
    c'.equiv (c.restrictCLM c' h x) = sectionsRestrict M h (c.equiv x) :=
  c.equiv_restrictLinearMap c' h x

/-- Two cover presentations of `M(W)` give the same Fréchet structure: the identity of `M(W)` is
a homeomorphism `c.Space ≃L[ℂ] c'.Space`. -/
def spaceEquiv (c' : CoverPresentation M W) : c.Space ≃L[ℂ] c'.Space :=
  ContinuousLinearEquiv.equivOfInverse (c.restrictCLM c' le_rfl) (c'.restrictCLM c le_rfl)
    (fun x ↦ c.equiv.injective (by simp only [equiv_restrictCLM, sectionsRestrict_refl]))
    (fun x ↦ c'.equiv.injective (by simp only [equiv_restrictCLM, sectionsRestrict_refl]))

@[simp] lemma equiv_spaceEquiv (c' : CoverPresentation M W) (x : c.Space) :
    c'.equiv (c.spaceEquiv c' x) = c.equiv x := by
  simp only [spaceEquiv, ContinuousLinearEquiv.equivOfInverse_apply, equiv_restrictCLM,
    sectionsRestrict_refl]

/-! ### Comparison with presentations -/

/-- The restriction `M(W) → M(W')` into the Fréchet space of a presentation `p` of `M(W')`, for
`W'` contained in a member `Pₙ` of the cover. -/
def restrictToPresentation {W' : Opens (σ → ℂ)} (p : SectionPresentation M W') (n : ℕ)
    (h : W' ≤ c.P n) : c.Space →L[ℂ] p.Space :=
  ((c.pres n).restrictCLM p h).comp ((ContinuousLinearMap.proj n).comp c.compat.subtypeL)

theorem equiv_restrictToPresentation {W' : Opens (σ → ℂ)} (p : SectionPresentation M W')
    (n : ℕ) (h : W' ≤ c.P n) (x : c.Space) :
    p.equiv (c.restrictToPresentation p n h x) =
      sectionsRestrict M (h.trans (c.le n)) (c.equiv x) := by
  simp only [restrictToPresentation, ContinuousLinearMap.comp_apply,
    SectionPresentation.equiv_restrictCLM, ContinuousLinearMap.proj_apply,
    Submodule.subtypeL_apply, ← sectionsRestrict_equiv, sectionsRestrict_sectionsRestrict]

/-- **Montel**: the restriction `M(W) → M(W')` is a compact operator if the closure of `W'` is a
compact subset of a member `Pₙ` of the cover. -/
theorem isCompactOperator_restrictToPresentation {W' : Opens (σ → ℂ)}
    (p : SectionPresentation M W') (n : ℕ) (h : W' ≤ c.P n)
    (hc : IsCompact (closure (W' : Set (σ → ℂ)))) (hcl : closure (W' : Set (σ → ℂ)) ⊆ c.P n) :
    IsCompactOperator (c.restrictToPresentation p n h) :=
  ((c.pres n).isCompactOperator_restrictCLM p h hc hcl).comp_clm _

end CoverPresentation

namespace SectionPresentation

variable {W : Opens (σ → ℂ)} (p : SectionPresentation M W)

/-- A presentation of `M(W)` as a cover presentation (the constant cover). -/
def toCoverPresentation : CoverPresentation M W where
  P _ := W
  le _ := le_rfl
  subset_iUnion _ hx := mem_iUnion.mpr ⟨0, hx⟩
  pres _ := p

/-- The Fréchet spaces of a presentation and of the corresponding cover presentation agree. -/
def toCoverPresentationEquiv : p.toCoverPresentation.Space ≃L[ℂ] p.Space :=
  ContinuousLinearEquiv.ofBijectiveOfFirstCountable
    (p.toCoverPresentation.restrictToPresentation p 0 le_rfl) (by
      have : ⇑(p.toCoverPresentation.restrictToPresentation p 0 le_rfl) =
          p.equiv.symm ∘ p.toCoverPresentation.equiv := by
        funext x
        apply p.equiv.injective
        rw [CoverPresentation.equiv_restrictToPresentation, Function.comp_apply,
          AddEquiv.apply_symm_apply]
        exact sectionsRestrict_refl M _
      rw [this]
      exact p.equiv.symm.bijective.comp p.toCoverPresentation.equiv.bijective)

@[simp] lemma equiv_toCoverPresentationEquiv (x : p.toCoverPresentation.Space) :
    p.equiv (p.toCoverPresentationEquiv x) = p.toCoverPresentation.equiv x := by
  change p.equiv (p.toCoverPresentation.restrictToPresentation p 0 le_rfl x) = _
  rw [CoverPresentation.equiv_restrictToPresentation]
  exact sectionsRestrict_refl M _

/-- Over an empty open, the empty family is a presentation (all sections vanish). -/
def ofIsEmpty {W : Opens (σ → ℂ)} (hW : (W : Set (σ → ℂ)) = ∅) : SectionPresentation M W where
  r := 0
  gen := Fin.elim0
  exists_eq_sum s := ⟨Fin.elim0, M.section_ext_germ fun y hy ↦ by
    have : (y : Ω).1 ∈ (W : Set (σ → ℂ)) := hy
    rw [hW] at this
    exact absurd this (notMem_empty _)⟩

end SectionPresentation

omit [Fintype σ] in
/-- Every point `x` of an open `W ⊆ ℂ^σ` lies in an open box contained in `W`. -/
lemma exists_openBox_mem_subset [Finite σ] {W : Set (σ → ℂ)} (hW : IsOpen W) {x : σ → ℂ}
    (hx : x ∈ W) :
    ∃ a b : σ → ℂ, x ∈ openBox a b ∧ openBox a b ⊆ W := by
  have hsub : univ.pi (fun i ↦ closedRect (x i) (x i)) ⊆ W := by
    intro z hz
    have : z = x := funext fun i ↦ by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz i (mem_univ i)
      exact Complex.ext (le_antisymm h2 h1) (le_antisymm h4 h3)
    rw [this]
    exact hx
  obtain ⟨ε, hε, hεW⟩ := exists_openBox_subset (fun i ↦ ⟨le_rfl, le_rfl⟩) hW hsub
  refine ⟨_, _, pi_closedRect_subset_openBox hε fun i _ ↦ ?_, hεW⟩
  exact ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩

/-- **Cover presentations by boxes**: if the sections of `M` over every open box contained in
`N` have a presentation (e.g. `N` from `exists_nhds_forall_openBox_sectionPresentation`), then
for every open `W ⊆ N`, `M(W)` has a cover presentation by countably many open boxes. -/
theorem nonempty_coverPresentation {N W : Opens (σ → ℂ)} (hWN : W ≤ N)
    (hN : ∀ a b : σ → ℂ, openBox a b ⊆ N →
      Nonempty (SectionPresentation M ⟨openBox a b, isOpen_openBox a b⟩)) :
    Nonempty (CoverPresentation M W) := by
  rcases (W : Set (σ → ℂ)).eq_empty_or_nonempty with hW | ⟨x₀, hx₀⟩
  · exact ⟨⟨fun _ ↦ W, fun _ ↦ le_rfl, fun x hx ↦ mem_iUnion.mpr ⟨0, hx⟩,
      fun _ ↦ SectionPresentation.ofIsEmpty hW⟩⟩
  let ι := {ab : (σ → ℂ) × (σ → ℂ) // openBox ab.1 ab.2 ⊆ W}
  have hU : ⋃ i : ι, openBox i.1.1 i.1.2 = W := by
    refine (iUnion_subset fun i ↦ i.2).antisymm fun x hx ↦ ?_
    obtain ⟨a, b, hxab, hab⟩ := exists_openBox_mem_subset W.2 hx
    exact mem_iUnion.mpr ⟨⟨(a, b), hab⟩, hxab⟩
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable (fun i : ι ↦ openBox i.1.1 i.1.2)
    fun i ↦ isOpen_openBox _ _
  have hTne : T.Nonempty := by
    have : x₀ ∈ ⋃ i ∈ T, openBox i.1.1 i.1.2 := by rw [hTU, hU]; exact hx₀
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.mp this
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := hT.exists_eq_range hTne
  refine ⟨⟨fun n ↦ ⟨openBox (f n).1.1 (f n).1.2, isOpen_openBox _ _⟩, fun n ↦ (f n).2,
    fun x hx ↦ ?_, fun n ↦ Classical.choice (hN _ _ ((f n).2.trans hWN))⟩⟩
  rw [← hU, ← hTU, hf] at hx
  obtain ⟨i, ⟨n, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨n, hxi⟩

end AnalyticGeometry
