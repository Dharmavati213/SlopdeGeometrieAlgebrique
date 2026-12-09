/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponentFlat
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Constructible
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LowerSemicontinuity
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Openness
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic

/-!
# SGA 3, Exposé VI_B, 4.1 and 4.3: the dimension of the fibres

Let `G` be a group scheme over `S`.

* `isOpen_setOf_dimension_le`: 4.1 (i), if `G` is locally of finite type, `s ↦ dim G_s` is upper
  semicontinuous; `isOpen_setOf_fiberDimension_le_of_section`: the same for a scheme with a section
  `ε` such that `dim X_s = dim_{ε(s)} X_s`, as SGA states it.
* `isLocallyConstructible_setOf_fiberDimension_eq_of_section`: 4.1 (ii) as SGA states it, for a
  scheme locally of finite presentation with such a section.
* `isLocallyConstructible_setOf_dimension_eq_of_locallyOfFinitePresentation`: 4.1 (ii), if `G` is
  locally of finite presentation, the level sets of `s ↦ dim G_s` are locally constructible
  (`isLocallyConstructible_setOf_dimension_eq`: the case of finite presentation, for any `G`).
* `isClopen_setOf_dimension_le`: 4.3, if `G` is flat and locally of finite presentation, then the points `s`
  with `dim G_s ≤ n` form an open and closed subset, for every `n`. So `s ↦ dim G_s` is locally constant.

SGA's 4.1 is about schemes with a section whose fibres have their full dimension at the section.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The dimension of a fibre is its dimension at any of its points, for instance at the unit. -/
lemma dimensionAt_eq [LocallyOfFiniteType G.hom] (x : G.left) :
    topologicalKrullDimAt (G.hom.fiber (G.hom x)) (G.hom.asFiber x) =
      topologicalKrullDim (fibre G (G.hom x)).left := by
  have hG : LocallyOfFiniteType (fibreGrp G (G.hom x)).X.hom := locallyOfFiniteType_fibre G (G.hom x)
  exact ExposeVIA.topologicalKrullDimAt_eq (fibreGrp G (G.hom x)) (G.hom.asFiber x)

/-- VI_B 4.1 (i), for group schemes: if `G` is locally of finite type over `S`, the function `s ↦ dim G_s` is
upper semicontinuous. -/
theorem isOpen_setOf_dimension_le [LocallyOfFiniteType G.hom] (n : ℕ) :
    IsOpen {s : S | topologicalKrullDim (fibre G s).left ≤ n} := by
  have h : {s : S | topologicalKrullDim (fibre G s).left ≤ n} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹'
        {x : G.left | topologicalKrullDimAt (G.hom.fiber (G.hom x)) (G.hom.asFiber x) ≤ n} := by
    ext s
    change _ ↔ topologicalKrullDimAt _ (G.hom.asFiber _) ≤ _
    rw [dimensionAt_eq, hom_one']
    rfl
  rw [h]
  exact (isOpen_setOf_fiberDimensionAt_le G.hom n).preimage
    (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

omit [GrpObj G] in
/-- VI_B 4.1 (ii), for `G` of finite presentation over `S` (SGA: locally of finite presentation):
the level sets of `s ↦ dim G_s` are locally constructible (Stacks 05F9, which needs no group
structure). -/
theorem isLocallyConstructible_setOf_dimension_eq [LocallyOfFinitePresentation G.hom]
    [QuasiCompact G.hom] [QuasiSeparated G.hom] (n : WithBot ℕ∞) :
    IsLocallyConstructible {s : S | topologicalKrullDim (fibre G s).left = n} :=
  isLocallyConstructible_fiberDimension_eq G.hom ⟨inferInstance, inferInstance, inferInstance⟩ n

/-- An open subset of `G` which contains the unit section has fibres of the same dimension as `G`. -/
lemma fiberDimension_comp_ι [LocallyOfFiniteType G.hom] (W : G.left.Opens)
    (hW : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ W) (s : S) :
    (W.ι ≫ G.hom).fiberDimension s = G.hom.fiberDimension s := by
  change topologicalKrullDim ((W.ι ≫ G.hom).fiber s) = topologicalKrullDim (fibre G s).left
  let φ : (W.ι ≫ G.hom).fiber s ⟶ (fibre G s).left :=
    (pullbackRightPullbackFstIso G.hom (S.fromSpecResidueField s) W.ι).inv ≫ pullback.snd _ _
  have hφo : IsOpenImmersion φ := inferInstance
  refine le_antisymm φ.isOpenEmbedding.isInducing.topologicalKrullDim_le ?_
  -- a point of the fibre
  have hs : (W.ι ≫ G.hom) ⟨_, hW s⟩ = s := hom_one' (G := G) s
  obtain ⟨z, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
    (f := W.ι ≫ G.hom) (g := S.fromSpecResidueField s) ⟨_, hW s⟩
    (⊥ : PrimeSpectrum (S.residueField s)) (hs.trans (S.fromSpecResidueField_apply _ _).symm)
  have hG : LocallyOfFiniteType (fibreGrp G s).X.hom := locallyOfFiniteType_fibre G s
  have h1 := ExposeVIA.topologicalKrullDimAt_eq (fibreGrp G s) (φ z)
  have h2 := (topologicalKrullDimAt_isLeast (fibreGrp G s).X.left (φ z)).2
    ⟨Set.range φ, ⟨z, rfl⟩, φ.isOpenEmbedding.isOpen_range, rfl⟩
  have h3 : topologicalKrullDim (Set.range φ) = topologicalKrullDim ((W.ι ≫ G.hom).fiber s) :=
    (IsHomeomorph.topologicalKrullDim_eq _
      (φ.isOpenEmbedding.isEmbedding.toHomeomorph).isHomeomorph).symm
  rw [h1] at h2
  exact h2.trans h3.le

/-- If `G` is flat and locally of finite presentation over `S`, the function `s ↦ dim G_s` is lower
semicontinuous. -/
theorem isOpen_setOf_lt_dimension [Flat G.hom] [LocallyOfFinitePresentation G.hom] (n : ℕ) :
    IsOpen {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left} := by
  rw [isOpen_iff_forall_mem_open]
  intro s₀ hs₀
  obtain ⟨T, W, hTa, hsT, hWa, -, hWT, hT⟩ := exists_chart G ⊤ s₀ trivial
  have : IsAffine T.toScheme := hTa
  let GT := (Over.pullback T.ι).obj G
  have hl : LocallyOfFinitePresentation GT.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.hom T.ι))
  have hf : Flat GT.hom := inferInstanceAs (Flat (pullback.snd G.hom T.ι))
  obtain ⟨h1, h2⟩ := chart_baseChange hWa hWT hT
  let W' : GT.left.Opens := pullback.fst G.hom T.ι ⁻¹ᵁ W
  have : IsAffine W'.toScheme := h1
  have hfp : FinitePresentation (W'.ι ≫ GT.hom) := ⟨inferInstance, inferInstance, inferInstance⟩
  have h3 := (lowerSemicontinuous_iff_isOpen_preimage.mp
    (lowerSemicontinuous_fiberDimension (W'.ι ≫ GT.hom) hfp)) (n : WithBot ℕ∞)
  have h4 : (W'.ι ≫ GT.hom).fiberDimension ⁻¹' Set.Ioi (n : WithBot ℕ∞) =
      T.ι ⁻¹' {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left} := by
    ext t
    have h5 : (W'.ι ≫ GT.hom).fiberDimension t = G.hom.fiberDimension (T.ι t) := by
      rw [fiberDimension_comp_ι GT W' h2 t]
      exact congrFun (Scheme.Hom.fiberDimension_pullback_snd G.hom T.ι) t
    change (n : WithBot ℕ∞) < _ ↔ _
    rw [h5]
    rfl
  rw [h4] at h3
  refine ⟨T.ι '' (T.ι ⁻¹' {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left}),
    Set.image_preimage_subset _ _, T.ι.isOpenEmbedding.isOpenMap _ h3, ⟨⟨s₀, hsT⟩, hs₀, rfl⟩⟩

/-- VI_B 4.3: if `G` is flat and locally of finite presentation over `S`, the function `s ↦ dim G_s` is locally
constant: the points with `dim G_s ≤ n` form an open and closed subset. -/
theorem isClopen_setOf_dimension_le [Flat G.hom] [LocallyOfFinitePresentation G.hom] (n : ℕ) :
    IsClopen {s : S | topologicalKrullDim (fibre G s).left ≤ n} := by
  refine ⟨?_, isOpen_setOf_dimension_le G n⟩
  rw [← isOpen_compl_iff]
  have h : {s : S | topologicalKrullDim (fibre G s).left ≤ n}ᶜ =
      {s : S | (n : WithBot ℕ∞) < topologicalKrullDim (fibre G s).left} := by
    ext s
    exact not_le (a := topologicalKrullDim (fibre G s).left) (b := (n : WithBot ℕ∞))
  rw [h]
  exact isOpen_setOf_lt_dimension G n

/-- VI_B 4.1 (ii): if `G` is locally of finite presentation over `S`, the level sets of
`s ↦ dim G_s` are locally constructible. Near a point `s₀`, the base change of `G` to an affine
neighbourhood `T` has an affine open `W` containing the unit section; `W → T` is of finite
presentation and has the fibre dimensions of `G` (`fiberDimension_comp_ι`), so Stacks 05F9
applies. -/
theorem isLocallyConstructible_setOf_dimension_eq_of_locallyOfFinitePresentation
    [LocallyOfFinitePresentation G.hom] (n : WithBot ℕ∞) :
    IsLocallyConstructible {s : S | topologicalKrullDim (fibre G s).left = n} := by
  choose T W hTa hsT hWa _ hWT hT using fun s₀ : S ↦ exists_chart G ⊤ s₀ trivial
  have hcover : TopologicalSpace.IsOpenCover T :=
    eq_top_iff.2 fun s _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨s, hsT s⟩
  refine IsLocallyConstructible.of_isOpenCover hcover fun s₀ ↦ ?_
  have : IsAffine (T s₀).toScheme := hTa s₀
  let GT := (Over.pullback (T s₀).ι).obj G
  have hl : LocallyOfFinitePresentation GT.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.hom (T s₀).ι))
  obtain ⟨h1, h2⟩ := chart_baseChange (hWa s₀) (hWT s₀) (hT s₀)
  let W' : GT.left.Opens := pullback.fst G.hom (T s₀).ι ⁻¹ᵁ W s₀
  have : IsAffine W'.toScheme := h1
  have hfp : FinitePresentation (W'.ι ≫ GT.hom) := ⟨inferInstance, inferInstance, inferInstance⟩
  have h3 := isLocallyConstructible_fiberDimension_eq (W'.ι ≫ GT.hom) hfp n
  suffices hset : (Subtype.val ⁻¹' {s : S | topologicalKrullDim (fibre G s).left = n} :
      Set (T s₀ : Set S)) =
      {t : (T s₀).toScheme | (W'.ι ≫ GT.hom).fiberDimension t = n} by
    rw [hset]; exact h3
  ext t
  have h5 : (W'.ι ≫ GT.hom).fiberDimension t = G.hom.fiberDimension ((T s₀).ι t) := by
    rw [fiberDimension_comp_ι GT W' h2 t]
    exact congrFun (Scheme.Hom.fiberDimension_pullback_snd G.hom (T s₀).ι) t
  change _ ↔ (W'.ι ≫ GT.hom).fiberDimension t = n
  rw [h5]
  rfl

/-- VI_B 4.1 (i), as stated: let `X → S` be locally of finite type with a section `ε`, such that
`dim X_s = dim_{ε(s)} X_s` for every `s`. Then `s ↦ dim X_s` is upper semicontinuous. -/
theorem isOpen_setOf_fiberDimension_le_of_section {S X : Scheme.{u}} (π : X ⟶ S)
    [LocallyOfFiniteType π] (ε : S ⟶ X) (hε : ε ≫ π = 𝟙 S)
    (hdim : ∀ s, topologicalKrullDimAt (π.fiber (π (ε s))) (π.asFiber (ε s)) =
      π.fiberDimension (π (ε s))) (n : ℕ) :
    IsOpen {s : S | π.fiberDimension s ≤ n} := by
  have hπε : ∀ s, π (ε s) = s := fun s ↦ by
    rw [← Scheme.Hom.comp_apply, hε]; rfl
  have h : {s : S | π.fiberDimension s ≤ n} =
      ε ⁻¹' {x : X | topologicalKrullDimAt (π.fiber (π x)) (π.asFiber x) ≤ n} := by
    ext s
    change _ ↔ topologicalKrullDimAt (π.fiber (π (ε s))) (π.asFiber (ε s)) ≤ n
    rw [hdim, hπε]
    rfl
  rw [h]
  exact (isOpen_setOf_fiberDimensionAt_le π n).preimage ε.continuous

/-- An open subset `W` of `X` containing `x` has the fibre dimension of `X` over `π x`, if the fibre
of `X` has its full dimension at `x`. -/
lemma fiberDimension_comp_ι_of_mem {X S : Scheme.{u}} (π : X ⟶ S) (W : X.Opens) (x : X)
    (hx : x ∈ W)
    (hdim : topologicalKrullDimAt (π.fiber (π x)) (π.asFiber x) = π.fiberDimension (π x)) :
    (W.ι ≫ π).fiberDimension (π x) = π.fiberDimension (π x) := by
  set s := π x with hs
  change topologicalKrullDim ↥(pullback (W.ι ≫ π) (S.fromSpecResidueField s) : Scheme) =
    topologicalKrullDim ↥(pullback π (S.fromSpecResidueField s) : Scheme)
  let φ : pullback (W.ι ≫ π) (S.fromSpecResidueField s) ⟶ pullback π (S.fromSpecResidueField s) :=
    (pullbackRightPullbackFstIso π (S.fromSpecResidueField s) W.ι).inv ≫ pullback.snd _ _
  have : IsOpenImmersion (pullback.snd W.ι (pullback.fst π (S.fromSpecResidueField s))) :=
    inferInstance
  have hφo : IsOpenImmersion φ := inferInstance
  refine le_antisymm φ.isOpenEmbedding.isInducing.topologicalKrullDim_le ?_
  have hφι : φ ≫ pullback.fst π (S.fromSpecResidueField s) =
      pullback.fst (W.ι ≫ π) (S.fromSpecResidueField s) ≫ W.ι := by
    simp only [φ, Category.assoc, ← pullback.condition]
    rw [← Category.assoc, pullbackRightPullbackFstIso_inv_fst]
  obtain ⟨z, hz⟩ : ⟨x, hx⟩ ∈ Set.range ((W.ι ≫ π).fiberι s) := by
    rw [Scheme.Hom.range_fiberι]
    rfl
  change pullback.fst (W.ι ≫ π) (S.fromSpecResidueField s) z = ⟨x, hx⟩ at hz
  have hφz : (φ z : π.fiber s) = π.asFiber x := by
    apply (π.fiberHomeo s).injective
    apply Subtype.ext
    simp only [Scheme.Hom.fiberHomeo_apply]
    have h := Scheme.Hom.fiberι_asFiber π x
    refine Eq.trans ?_ h.symm
    change pullback.fst π (S.fromSpecResidueField s) (φ z) = x
    rw [← Scheme.Hom.comp_apply, hφι, Scheme.Hom.comp_apply, hz]
    rfl
  have h2 :=
    (topologicalKrullDimAt_isLeast ↥(pullback π (S.fromSpecResidueField s) : Scheme) (φ z)).2
    ⟨Set.range φ, ⟨z, rfl⟩, φ.isOpenEmbedding.isOpen_range, rfl⟩
  have h3 : topologicalKrullDim (Set.range φ) =
      topologicalKrullDim ↥(pullback (W.ι ≫ π) (S.fromSpecResidueField s) : Scheme) :=
    (IsHomeomorph.topologicalKrullDim_eq _
      (φ.isOpenEmbedding.isEmbedding.toHomeomorph).isHomeomorph).symm
  have hdim' : topologicalKrullDimAt ↥(pullback π (S.fromSpecResidueField s) : Scheme) (φ z) =
      topologicalKrullDim ↥(pullback π (S.fromSpecResidueField s) : Scheme) := by
    rw [show (φ z : ↥(pullback π (S.fromSpecResidueField s) : Scheme)) = π.asFiber x from hφz]
    exact hdim
  rw [hdim'] at h2
  exact h2.trans h3.le

section Section

variable {S X : Scheme.{u}} (π : X ⟶ S) (ε : S ⟶ X) (hε : ε ≫ π = 𝟙 S)

include hε in
/-- Charts for a scheme with a section: every point of `S` has an affine neighbourhood `T` such that
`ε(T)` lies in an affine open `W ⊆ π⁻¹(T)`. -/
lemma exists_chart_of_section (s : S) :
    ∃ (T : S.Opens) (W : X.Opens), IsAffineOpen T ∧ s ∈ T ∧ IsAffineOpen W ∧ W ≤ π ⁻¹ᵁ T ∧
      ∀ t ∈ T, ε t ∈ W := by
  have hπε : ∀ t, π (ε t) = t := fun t ↦ by rw [← Scheme.Hom.comp_apply, hε]; rfl
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hsT, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  have hmem : ε s ∈ (π ⁻¹ᵁ T₀ : X.Opens) := by
    change π (ε s) ∈ T₀
    rw [hπε]
    exact hsT
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hmem (π ⁻¹ᵁ T₀).isOpen
  have hUT : U ≤ π ⁻¹ᵁ T₀ := hUV
  obtain ⟨f, hf, hsf⟩ := hT₀.exists_basicOpen_le (V := T₀ ⊓ ε ⁻¹ᵁ U) ⟨s, ⟨hsT, hsU⟩⟩ hsT
  refine ⟨S.basicOpen f, U ⊓ π ⁻¹ᵁ (S.basicOpen f), hT₀.basicOpen f, hsf, ?_, inf_le_right, ?_⟩
  · rw [← Scheme.basicOpen_appLE π U T₀ hUT f]
    exact hU.basicOpen _
  · intro t ht
    refine ⟨(hf ht).2, ?_⟩
    change π (ε t) ∈ S.basicOpen f
    rw [hπε]
    exact ht

include hε in
/-- **VI_B 4.1 (ii)**, as stated: let `π : X → S` be locally of finite presentation with a section
`ε`, such that `dim X_s = dim_{ε(s)} X_s` for every `s`. Then the level sets of `s ↦ dim X_s` are
locally constructible. -/
theorem isLocallyConstructible_setOf_fiberDimension_eq_of_section
    [LocallyOfFinitePresentation π]
    (hdim : ∀ s, topologicalKrullDimAt (π.fiber (π (ε s))) (π.asFiber (ε s)) =
      π.fiberDimension (π (ε s))) (n : WithBot ℕ∞) :
    IsLocallyConstructible {s : S | π.fiberDimension s = n} := by
  have hπε : ∀ t, π (ε t) = t := fun t ↦ by rw [← Scheme.Hom.comp_apply, hε]; rfl
  choose T W hTa hsT hWa hWT hT using fun s₀ : S ↦ exists_chart_of_section π ε hε s₀
  have hcover : TopologicalSpace.IsOpenCover T :=
    eq_top_iff.2 fun s _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨s, hsT s⟩
  refine IsLocallyConstructible.of_isOpenCover hcover fun s₀ ↦ ?_
  have : IsAffine (T s₀).toScheme := hTa s₀
  let πT := pullback.snd π (T s₀).ι
  have hsq : IsPullback (pullback.fst π (T s₀).ι) πT π (T s₀).ι := IsPullback.of_hasPullback _ _
  let εT : (T s₀).toScheme ⟶ pullback π (T s₀).ι :=
    pullback.lift ((T s₀).ι ≫ ε) (𝟙 _) (by rw [Category.assoc, hε, Category.comp_id,
      Category.id_comp])
  let W' : (pullback π (T s₀).ι).Opens := pullback.fst π (T s₀).ι ⁻¹ᵁ W s₀
  have hW'a : IsAffineOpen W' := (hWa s₀).preimage_of_isOpenImmersion _ (by
    intro x hx
    change x ∈ Set.range (pullback.fst π (T s₀).ι)
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hWT s₀ hx)
  have : IsAffine W'.toScheme := hW'a
  have hfp : FinitePresentation (W'.ι ≫ πT) := ⟨inferInstance, inferInstance, inferInstance⟩
  have h3 := isLocallyConstructible_fiberDimension_eq (W'.ι ≫ πT) hfp n
  suffices hset : (Subtype.val ⁻¹' {s : S | π.fiberDimension s = n} : Set (T s₀ : Set S)) =
      {t : (T s₀).toScheme | (W'.ι ≫ πT).fiberDimension t = n} by
    rw [hset]; exact h3
  ext t
  have hεT : πT (εT t) = t := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]; rfl
  have hεTf : pullback.fst π (T s₀).ι (εT t) = ε ((T s₀).ι t) := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
  have hmem : εT t ∈ W' := by
    change pullback.fst π (T s₀).ι (εT t) ∈ W s₀
    rw [hεTf]
    exact hT s₀ _ t.2
  have hdimT : topologicalKrullDimAt (πT.fiber (πT (εT t))) (πT.asFiber (εT t)) =
      πT.fiberDimension (πT (εT t)) := by
    rw [topologicalKrullDimAt_fiber_eq_of_isPullback hsq, hεTf, hdim,
      Scheme.Hom.fiberDimension_pullback_snd]
    simp only [Function.comp_apply, hπε, hεT]
  have h5 : (W'.ι ≫ πT).fiberDimension t = π.fiberDimension ((T s₀).ι t) := by
    have := fiberDimension_comp_ι_of_mem πT W' (εT t) hmem hdimT
    rw [hεT] at this
    rw [this, Scheme.Hom.fiberDimension_pullback_snd]
    rfl
  change _ ↔ (W'.ι ≫ πT).fiberDimension t = n
  rw [h5]
  rfl

end Section

end SGA.SGA3.ExposeVIB
