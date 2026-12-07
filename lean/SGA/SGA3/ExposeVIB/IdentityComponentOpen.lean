/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeII.Permanence
import SGA.SGA3.ExposeVIB.IdentityComponent
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Constructible

/-!
# SGA 3, Exposé VI_B, 3.5–3.10: the identity component is quasi-compact, constructible, open

Let `G` be a group scheme over `S`, and `neutralLocus G` the union of the connected components of the
neutral elements of the fibres.

* 3.5: if `S` is quasi-compact and quasi-separated, `neutralLocus G` is contained in a quasi-compact open
  subset of `G`.
* 3.6: if the fibres of `G` are connected, `G` is quasi-compact over `S`.
* 3.7 (iii): if `G` is locally of finite presentation and quasi-separated over `S`, `neutralLocus G` is
  locally constructible. (ii) follows.
* 3.10: `G` is smooth at the points of the unit section iff `neutralLocus G` is open in `G` and smooth
  over `S`.

3.5 and 3.6 need no finiteness for the fibres (SGA assumes that they are locally of finite type).
Missing: 3.7 (i) (ind-constructible), 3.8, 3.9.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology
open scoped Set.Notation

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

section Restrict

variable (W : G.left.Opens) (hW : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ W)

/-- The unit section, with values in an open subset `W` which contains it. -/
noncomputable def unitLift : S ⟶ W :=
  IsOpenImmersion.lift W.ι (η[G] : 𝟙_ (Over S) ⟶ G).left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    exact hW s)

lemma unitLift_ι : unitLift G W hW ≫ W.ι = (η[G] : 𝟙_ (Over S) ⟶ G).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- An open subset `W` of `G` which contains the unit section, as a scheme with a section. -/
noncomputable def openWithSection : ConnectedAlongSection.{u} where
  X := W
  Y := S
  f := W.ι ≫ G.hom
  s := unitLift G W hW
  section_fac := by
    rw [← Category.assoc, unitLift_ι]
    exact Over.w η[G]

/-- The fibres of `W` are open in the fibres of `G`. The connected component of the unit in a fibre of
`W` is the trace of `neutralLocus G`. -/
lemma locus_openWithSection : (openWithSection G W hW).locus = W.ι ⁻¹' neutralLocus G := by
  ext w
  let D := openWithSection G W hW
  let s : S := G.hom (W.ι w)
  let Gs := fibreGrp G s
  -- the fibre of `W`, as an open subscheme of the fibre of `G`
  let φ : D.f.fiber s ⟶ (fibre G s).left :=
    (pullbackRightPullbackFstIso G.hom (S.fromSpecResidueField s) W.ι).inv ≫ pullback.snd _ _
  have hφo : IsOpenImmersion φ := inferInstance
  have hφ : φ ≫ fibreFst G s = D.f.fiberι s ≫ W.ι := by
    change ((pullbackRightPullbackFstIso G.hom (S.fromSpecResidueField s) W.ι).inv ≫
      pullback.snd _ _) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ W.ι
    rw [Category.assoc, ← pullback.condition, pullbackRightPullbackFstIso_inv_fst_assoc]
  have hsec : φ (D.sectionPoint s) = identityPoint (S.residueField s) Gs := by
    refine (G.hom.fiberι s).isEmbedding.injective ?_
    have h1 : fibreFst G s (φ (D.sectionPoint s)) = (η[G] : 𝟙_ (Over S) ⟶ G).left s := by
      rw [← Scheme.Hom.comp_apply, hφ, Scheme.Hom.comp_apply, D.fiberι_sectionPoint,
        ← Scheme.Hom.comp_apply]
      change (unitLift G W hW ≫ W.ι) s = _
      rw [unitLift_ι]
    have h2 : fibreFst G s (identityPoint (S.residueField s) Gs) =
        (η[G] : 𝟙_ (Over S) ⟶ G).left s := by
      change pullback.fst G.hom (S.fromSpecResidueField s)
        ((η[fibre G s] : 𝟙_ _ ⟶ fibre G s).left (⊥ : PrimeSpectrum (S.residueField s))) = _
      rw [← Scheme.Hom.comp_apply, one_left_comp_fst, Scheme.Hom.comp_apply]
      congr 1
      exact S.fromSpecResidueField_apply _ _
    exact h1.trans h2.symm
  have hcomp : D.fiberComponent s =
      φ ⁻¹' connectedComponent (identityPoint (S.residueField s) Gs) := by
    refine subset_antisymm ?_ ?_
    · rw [← Set.image_subset_iff]
      refine (isPreconnected_connectedComponent.image _
        φ.continuous.continuousOn).subset_connectedComponent ⟨_, mem_connectedComponent, hsec⟩
    · have hirr : IsIrreducible (connectedComponent (identityPoint (S.residueField s) Gs)) := by
        rw [← ExposeVIA.range_neutralComponent,
          ExposeVIA.range_neutralComponent_eq_irreducibleComponent]
        exact isIrreducible_irreducibleComponent
      have hpre : _root_.IsPreconnected
          (φ ⁻¹' connectedComponent (identityPoint (S.residueField s) Gs)) :=
        (hirr.2.preimage φ.isOpenEmbedding).isPreconnected
      refine hpre.subset_connectedComponent ?_
      rw [Set.mem_preimage, hsec]
      exact mem_connectedComponent
  have hDf : D.f w = s := Scheme.Hom.comp_apply _ _ _
  have h1 : D.f.fiberι (D.f w) (D.f.asFiber w) = w := D.f.fiberι_asFiber w
  obtain ⟨z, hz⟩ : ∃ z : D.f.fiber s, D.f.fiberι s z = w := by
    rw [← hDf]
    exact ⟨_, h1⟩
  have h2 : w ∈ D.locus ↔ z ∈ D.fiberComponent s := by
    rw [← D.fiberι_preimage_locus s, Set.mem_preimage, hz]
  rw [h2, hcomp, Set.mem_preimage, ← fibreFst_mem_neutralLocus_iff, ← Scheme.Hom.comp_apply, hφ,
    Scheme.Hom.comp_apply, hz]
  rfl

end Restrict

section QuasiCompact

/-- VI_B 3.5: let `S` be quasi-compact and quasi-separated. There is a quasi-compact open subset of `G` which
contains `neutralLocus G`. (SGA assumes that the fibres of `G` are locally of finite type. This is not
needed.) -/
theorem exists_isCompact_neutralLocus_subset [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ U : G.left.Opens, IsCompact (U : Set G.left) ∧ neutralLocus G ⊆ U := by
  have hε : Continuous (η[G] : 𝟙_ (Over S) ⟶ G).left := (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous
  have hcompε : IsCompact (Set.range (η[G] : 𝟙_ (Over S) ⟶ G).left) :=
    @isCompact_range _ _ _ _ (inferInstanceAs (CompactSpace S)) _ hε
  -- every compact subset is contained in a compact open subset
  have hopen : ∀ K : Set G.left, IsCompact K → ∃ U : G.left.Opens, IsCompact (U : Set G.left) ∧
      K ⊆ U := by
    intro K hK
    obtain ⟨V, hV, hVo, hKV, -⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between hK isOpen_univ (Set.subset_univ K)
    exact ⟨⟨V, hVo⟩, hV, hKV⟩
  obtain ⟨V, hVc, hV⟩ := hopen _ hcompε
  have hVS : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V := fun s ↦ hV ⟨s, rfl⟩
  -- the product of `V` with itself
  have hVcs : CompactSpace V := isCompact_iff_compactSpace.mp hVc
  have hqc : QuasiCompact (V.ι ≫ G.hom) := inferInstance
  let T : Over S := Over.mk (V.ι ≫ G.hom)
  let a : T ⟶ G := Over.homMk V.ι
  have hTT : CompactSpace (T ⊗ T).left :=
    inferInstanceAs (CompactSpace ↥(pullback (V.ι ≫ G.hom) (V.ι ≫ G.hom)))
  obtain ⟨U, hU, hUV⟩ := hopen (Set.range ((fst T T ≫ a) * (snd T T ≫ a)).left)
    (isCompact_range ((fst T T ≫ a) * (snd T T ≫ a)).left.continuous)
  refine ⟨U, hU, fun x hx ↦ hUV ?_⟩
  obtain ⟨p, hp, h1, h2, -, -⟩ := exists_mul_eq_of_mem_neutralLocus G V x hx (hVS _)
  obtain ⟨q, hq, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (isPullback_whiskerLeft_snd_left G a) p ⟨_, h2⟩ rfl
  have hqa : (fst G G).left p = (fst G T).left q := by
    rw [← hq, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_fst]
  obtain ⟨r, -, hr⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (isPullback_fst_left a T) (⟨_, h1⟩ : V) q hqa
  refine ⟨r, ?_⟩
  rw [← hp, ← hq, ← hr, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left,
    ← Over.comp_left, MonObj.comp_mul, MonObj.comp_mul, whiskerLeft_fst, whiskerLeft_snd,
    whiskerRight_fst, whiskerRight_snd_assoc]

/-- VI_B 3.6: if the fibres of `G` are connected, then `G` is quasi-compact over `S`. (SGA assumes that
the fibres are also locally of finite type. This is not needed.) -/
theorem quasiCompact_of_connected_fibres (hG : ∀ s, ConnectedSpace (fibre G s).left) :
    QuasiCompact G.hom := by
  have hN : neutralLocus G = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
    have := hG (G.hom x)
    rw [← hy, fibreFst_mem_neutralLocus_iff]
    have h1 : ConnectedSpace (fibreGrp G (G.hom x)).X.left := this
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro T hT
  have : IsAffine T.toScheme := hT
  let GT := (Over.pullback T.ι).obj G
  obtain ⟨U, hU, hNU⟩ := exists_isCompact_neutralLocus_subset GT
  rw [neutralLocus_pullback, hN, Set.preimage_univ, Set.univ_subset_iff] at hNU
  rw [hNU] at hU
  have h1 : (G.hom ⁻¹ᵁ T : Set G.left) = pullback.fst G.hom T.ι '' Set.univ := by
    rw [Set.image_univ, AlgebraicGeometry.Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    rfl
  rw [h1]
  exact hU.image (pullback.fst G.hom T.ι).continuous

end QuasiCompact

section Product

variable (V : G.left.Opens)

/-- An open subset of `G`, as a scheme over `S`. -/
noncomputable abbrev openOver : Over S := Over.mk (V.ι ≫ G.hom)

/-- The inclusion of an open subset. -/
noncomputable abbrev openIncl : openOver G V ⟶ G := Over.homMk V.ι

/-- The multiplication `V × V ⟶ G`. -/
noncomputable abbrev openMul : openOver G V ⊗ openOver G V ⟶ G :=
  (fst _ _ ≫ openIncl G V) * (snd _ _ ≫ openIncl G V)

/-- If the open subset `V` contains the unit section, `neutralLocus G` is the image by the
multiplication of the product of `V ∩ neutralLocus G` with itself. -/
lemma image_openMul (hV : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V) :
    (openMul G V).left '' {r | (fst (openOver G V) (openOver G V)).left r ∈ V.ι ⁻¹' neutralLocus G ∧
      (snd (openOver G V) (openOver G V)).left r ∈ V.ι ⁻¹' neutralLocus G} = neutralLocus G := by
  ext x
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    refine mul_mem_neutralLocus _ _ r ?_ ?_
    · rw [Over.comp_left, Scheme.Hom.comp_apply]
      exact h1
    · rw [Over.comp_left, Scheme.Hom.comp_apply]
      exact h2
  · intro hx
    obtain ⟨p, hp, h1, h2, h3, h4⟩ := exists_mul_eq_of_mem_neutralLocus G V x hx (hV _)
    obtain ⟨q, hq, hq2⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
      (isPullback_whiskerLeft_snd_left G (openIncl G V)) p ⟨_, h2⟩ rfl
    have hqa : (fst G G).left p = (fst G (openOver G V)).left q := by
      rw [← hq, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_fst]
    obtain ⟨r, hr1, hr⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
      (isPullback_fst_left (openIncl G V) (openOver G V)) (⟨_, h1⟩ : V) q hqa
    have hr2 : (snd (openOver G V) (openOver G V)).left r = (⟨_, h2⟩ : V) := by
      rw [← hq2, ← hr, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerRight_snd]
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · rw [hr1]
      exact h3
    · rw [hr2]
      exact h4
    · rw [← hp, ← hq, ← hr, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        ← Over.comp_left, MonObj.comp_mul, MonObj.comp_mul, whiskerLeft_fst, whiskerLeft_snd,
        whiskerRight_fst, whiskerRight_snd_assoc]

/-- If `V` is universally open over `S`, the multiplication `V × V ⟶ G` is open. -/
lemma isOpenMap_openMul [UniversallyOpen (V.ι ≫ G.hom)] : IsOpenMap (openMul G V).left := by
  have h1 : openMul G V = openIncl G V ▷ openOver G V ≫ GroupScheme.translate (openIncl G V) := by
    rw [GroupScheme.translate, MonObj.comp_mul, whiskerRight_fst, whiskerRight_snd_assoc]
  have h2 : IsOpenImmersion (openIncl G V ▷ openOver G V).left :=
    MorphismProperty.of_isPullback (isPullback_fst_left (openIncl G V) (openOver G V))
      (inferInstanceAs (IsOpenImmersion V.ι))
  have h3 : UniversallyOpen (fst G (openOver G V)).left :=
    inferInstanceAs (UniversallyOpen (pullback.fst G.hom (V.ι ≫ G.hom)))
  have h4 : IsOpenMap (GroupScheme.translate (openIncl G V)).left := by
    rw [← shearRight_hom_fst, Over.comp_left]
    exact ((shearRight (openIncl G V)).hom.left ≫ (fst G (openOver G V)).left).isOpenMap
  rw [h1, Over.comp_left]
  exact h4.comp (openIncl G V ▷ openOver G V).left.isOpenEmbedding.isOpenMap

end Product

section Constructible

/-- Let `S` be affine, `G` quasi-separated and locally of finite presentation, and `W` an affine open
subset of `G` which contains the unit section. Then `neutralLocus G` is locally constructible. -/
lemma isLocallyConstructible_of_isAffineOpen [IsAffine S] [LocallyOfFinitePresentation G.hom]
    [QuasiSeparatedSpace G.left] (W : G.left.Opens) (hWa : IsAffineOpen W)
    (hW : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ W) :
    IsLocallyConstructible (neutralLocus G) := by
  have : IsAffine W.toScheme := hWa
  have hl : LocallyOfFinitePresentation (openWithSection G W hW).f :=
    inferInstanceAs (LocallyOfFinitePresentation (W.ι ≫ G.hom))
  have hq : QuasiCompact (openWithSection G W hW).f :=
    inferInstanceAs (QuasiCompact (W.ι ≫ G.hom))
  have hqs : QuasiSeparated (openWithSection G W hW).f :=
    inferInstanceAs (QuasiSeparated (W.ι ≫ G.hom))
  have h1 := ConnectedAlongSection.isLocallyConstructible_locus (openWithSection G W hW)
  rw [locus_openWithSection] at h1
  have hTT : IsAffine (openOver G W ⊗ openOver G W).left :=
    inferInstanceAs (IsAffine (pullback (W.ι ≫ G.hom) (W.ι ≫ G.hom)))
  have hqc : QuasiCompact (openMul G W).left := inferInstance
  have hlp : LocallyOfFinitePresentation (openMul G W).left := by
    have h2 : LocallyOfFinitePresentation ((openMul G W).left ≫ G.hom) := by
      rw [Over.w]
      exact inferInstanceAs (LocallyOfFinitePresentation
        (pullback.fst (W.ι ≫ G.hom) (W.ι ≫ G.hom) ≫ W.ι ≫ G.hom))
    exact locallyOfFinitePresentation_of_comp _ G.hom
  rw [← image_openMul G W hW]
  refine Scheme.Hom.isLocallyConstructible_image _ (IsLocallyConstructible.inter ?_ ?_)
  · exact isLocallyConstructible_preimage (fst (openOver G W) (openOver G W)).left h1
  · exact isLocallyConstructible_preimage (snd (openOver G W) (openOver G W)).left h1

/-- Let `W` be an open subset of `G` which contains the unit section, and which is smooth, quasi-compact
and quasi-separated over `S`. Then `neutralLocus G` is open. -/
lemma isOpen_of_smooth (W : G.left.Opens) (hW : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ W)
    [Smooth (W.ι ≫ G.hom)] [QuasiCompact (W.ι ≫ G.hom)] [QuasiSeparated (W.ι ≫ G.hom)] :
    IsOpen (neutralLocus G) := by
  have hf : Flat (openWithSection G W hW).f := inferInstanceAs (Flat (W.ι ≫ G.hom))
  have hr : GeometricallyReduced (openWithSection G W hW).f := by
    change GeometricallyReduced (W.ι ≫ G.hom)
    refine ⟨fun K _ y Z fst snd hp ↦ ?_⟩
    have h1 : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) hp ‹_›
    exact SGA1.ExposeII.isReduced_of_smooth_of_isReduced snd
  have h1 := ConnectedAlongSection.isOpen_locus (openWithSection G W hW)
    ⟨inferInstanceAs (LocallyOfFinitePresentation (W.ι ≫ G.hom)), ‹_›, ‹_›⟩
  rw [locus_openWithSection] at h1
  rw [← image_openMul G W hW]
  refine isOpenMap_openMul G W _ (IsOpen.inter ?_ ?_)
  · exact h1.preimage (fst (openOver G W) (openOver G W)).left.continuous
  · exact h1.preimage (snd (openOver G W) (openOver G W)).left.continuous

/-- Let `V` be an open subset of `G` which contains the unit point over `s`. There is an affine open
neighbourhood `T` of `s` and an affine open subset `W` of `V`, over `T`, which contains the unit points
over `T`. -/
lemma exists_chart (V : G.left.Opens) (s : S) (hs : (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V) :
    ∃ (T : S.Opens) (W : G.left.Opens), IsAffineOpen T ∧ s ∈ T ∧ IsAffineOpen W ∧ W ≤ V ∧
      W ≤ G.hom ⁻¹ᵁ T ∧ ∀ t ∈ T, (η[G] : 𝟙_ (Over S) ⟶ G).left t ∈ W := by
  obtain ⟨_, ⟨T₀, hT₀, rfl⟩, hsT, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  have hmem : (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ (V ⊓ G.hom ⁻¹ᵁ T₀ : G.left.Opens) := by
    refine ⟨hs, ?_⟩
    change G.hom _ ∈ T₀
    rw [hom_one']
    exact hsT
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, hUV⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open hmem (V ⊓ G.hom ⁻¹ᵁ T₀).isOpen
  have hUT : U ≤ G.hom ⁻¹ᵁ T₀ := fun x hx ↦ (hUV hx).2
  obtain ⟨f, hf, hsf⟩ := hT₀.exists_basicOpen_le
    (V := T₀ ⊓ (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹ᵁ U) ⟨s, ⟨hsT, hsU⟩⟩ hsT
  refine ⟨S.basicOpen f, U ⊓ G.hom ⁻¹ᵁ (S.basicOpen f), hT₀.basicOpen f, hsf, ?_, ?_, ?_, ?_⟩
  · rw [← Scheme.basicOpen_appLE G.hom U T₀ hUT f]
    exact hU.basicOpen _
  · exact fun x hx ↦ (hUV hx.1).1
  · exact inf_le_right
  · intro t ht
    refine ⟨(hf ht).2, ?_⟩
    change G.hom _ ∈ S.basicOpen f
    rw [hom_one']
    exact ht

variable {G} in
/-- The trace of `W` on the base change to `T` is affine and contains the unit section. -/
lemma chart_baseChange {T : S.Opens} {W : G.left.Opens} (hWa : IsAffineOpen W)
    (hWT : W ≤ G.hom ⁻¹ᵁ T) (hT : ∀ t ∈ T, (η[G] : 𝟙_ (Over S) ⟶ G).left t ∈ W) :
    IsAffineOpen (pullback.fst G.hom T.ι ⁻¹ᵁ W) ∧
      ∀ t : T.toScheme, (η[(Over.pullback T.ι).obj G] : 𝟙_ _ ⟶ (Over.pullback T.ι).obj G).left t ∈
        pullback.fst G.hom T.ι ⁻¹ᵁ W := by
  refine ⟨hWa.preimage_of_isOpenImmersion _ ?_, fun t ↦ ?_⟩
  · intro x hx
    change x ∈ Set.range (pullback.fst G.hom T.ι)
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hWT hx
  · change pullback.fst G.hom T.ι _ ∈ W
    rw [← Scheme.Hom.comp_apply, one_left_comp_fst, Scheme.Hom.comp_apply]
    exact hT _ t.2

/-- VI_B 3.7 (iii): if `G` is locally of finite presentation and quasi-separated over `S`,
`neutralLocus G` is locally constructible in `G`. -/
theorem isLocallyConstructible_neutralLocus [LocallyOfFinitePresentation G.hom]
    [QuasiSeparated G.hom] : IsLocallyConstructible (neutralLocus G) := by
  choose T W hTa hsT hWa hWV hWT hT using fun s : S ↦ exists_chart G ⊤ s trivial
  refine IsLocallyConstructible.of_isOpenCover (U := fun s ↦ G.hom ⁻¹ᵁ T s)
    (TopologicalSpace.IsOpenCover.mk (top_le_iff.mp fun x _ ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨G.hom x, hsT _⟩)) fun s ↦ ?_
  have : IsAffine (T s).toScheme := hTa s
  let GT := (Over.pullback (T s).ι).obj G
  have hl : LocallyOfFinitePresentation GT.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.hom (T s).ι))
  have hqs : QuasiSeparatedSpace GT.left := by
    have h1 : QuasiSeparated GT.hom := inferInstanceAs (QuasiSeparated (pullback.snd G.hom (T s).ι))
    exact quasiSeparatedSpace_of_quasiSeparated GT.hom
  obtain ⟨h1, h2⟩ := chart_baseChange (hWa s) (hWT s) (hT s)
  have h3 := isLocallyConstructible_of_isAffineOpen GT _ h1 h2
  rw [neutralLocus_pullback] at h3
  -- `GT` is the inverse image of `T`
  have hr : Set.range (pullback.fst G.hom (T s).ι) = (G.hom ⁻¹ᵁ T s : Set G.left) := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    rfl
  let e : GT.left ≃ₜ (G.hom ⁻¹ᵁ T s : Set G.left) :=
    (pullback.fst G.hom (T s).ι).isOpenEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hr)
  have h4 := h3.preimage_of_isOpenEmbedding e.symm.isOpenEmbedding
  convert h4 using 1
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
  rfl

/-- VI_B 3.7 (ii): if `G` is locally of finite presentation and quasi-separated over `S`, and `S` is
quasi-compact and quasi-separated, then `neutralLocus G` is constructible in `G`. -/
theorem isConstructible_neutralLocus [LocallyOfFinitePresentation G.hom] [QuasiSeparated G.hom]
    [CompactSpace S] [QuasiSeparatedSpace S] : IsConstructible (neutralLocus G) := by
  obtain ⟨U, hU, hNU⟩ := exists_isCompact_neutralLocus_subset G
  have : QuasiSeparatedSpace G.left := quasiSeparatedSpace_of_quasiSeparated G.hom
  exact (isLocallyConstructible_neutralLocus G).isConstructible_of_subset_of_isCompact hNU hU

end Constructible

section Smooth

/-- VI_B 3.10, (i) ⇒ (iv), first half: if `G` is smooth over `S` at the points of the unit section, then
`neutralLocus G` is open. -/
theorem isOpen_neutralLocus (h : ∀ s, HoldsAt @Smooth G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s)) :
    IsOpen (neutralLocus G) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨T, W, hTa, hxT, hWa, hWV, hWT, hT⟩ :=
    exists_chart G (locus @Smooth G.hom) (G.hom x) (h (G.hom x))
  have : IsAffine T.toScheme := hTa
  let GT := (Over.pullback T.ι).obj G
  obtain ⟨h1, h2⟩ := chart_baseChange hWa hWT hT
  have hsm : Smooth ((pullback.fst G.hom T.ι ⁻¹ᵁ W).ι ≫ GT.hom) := by
    have h3 : Smooth (W.ι ≫ G.hom) := by
      have h4 : Smooth ((locus @Smooth G.hom).ι ≫ G.hom) := locus_prop @Smooth G.hom
      rw [← Scheme.homOfLE_ι_assoc G.left hWV]
      infer_instance
    exact MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_morphismRestrict (pullback.fst G.hom T.ι) W).paste_vert
        (IsPullback.of_hasPullback G.hom T.ι)) h3
  have : IsAffine (pullback.fst G.hom T.ι ⁻¹ᵁ W).toScheme := h1
  have h5 := isOpen_of_smooth GT _ h2
  rw [neutralLocus_pullback] at h5
  refine ⟨pullback.fst G.hom T.ι '' (pullback.fst G.hom T.ι ⁻¹' neutralLocus G), ?_,
    (pullback.fst G.hom T.ι).isOpenEmbedding.isOpenMap _ h5, ?_⟩
  · exact Set.image_preimage_subset _ _
  · have hr : x ∈ Set.range (pullback.fst G.hom T.ι) := by
      rw [AlgebraicGeometry.Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
      exact hxT
    obtain ⟨y, rfl⟩ := hr
    exact ⟨y, hx, rfl⟩

/-- VI_B 3.10, (i) ⇔ (iii) ⇔ (iv): the following conditions are equivalent.

* (i) `G` is smooth over `S` at the points of the unit section;
* (iii) there is an open subgroup scheme of `G` which is smooth over `S`;
* (iv) `neutralLocus G` is open in `G` and smooth over `S`, so that `G⁰` is represented by a smooth open
  subscheme of `G`. -/
theorem smooth_tfae :
    [∀ s, HoldsAt @Smooth G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s),
      ∃ V : G.left.Opens, IsOpenSubgroup V ∧ G.hom '' V = Set.univ ∧ Smooth (V.ι ≫ G.hom),
      ∃ V : G.left.Opens, (V : Set G.left) = neutralLocus G ∧ Smooth (V.ι ≫ G.hom)].TFAE := by
  have hsub : IsOpenSubgroup (locus @Smooth G.hom) := isOpenSubgroup_smooth G
  tfae_have 1 → 2 := by
    intro h
    refine ⟨_, hsub, ?_, locus_prop @Smooth G.hom⟩
    refine Set.eq_univ_of_forall fun s ↦ ⟨_, h s, ?_⟩
    exact hom_one' s
  tfae_have 2 → 1 := by
    rintro ⟨V, hV, hVS, hVs⟩ s
    exact le_locus (P := @Smooth) hVs (hV.one_mem (hVS.ge (Set.mem_univ s)))
  tfae_have 1 → 3 := by
    intro h
    refine ⟨⟨neutralLocus G, isOpen_neutralLocus G h⟩, rfl, ?_⟩
    have hle : (⟨neutralLocus G, isOpen_neutralLocus G h⟩ : G.left.Opens) ≤
        locus @Smooth G.hom := by
      refine neutralLocus_subset G _ hsub (Set.eq_univ_of_forall fun s ↦ ⟨_, h s, hom_one' s⟩)
    have h4 : Smooth ((locus @Smooth G.hom).ι ≫ G.hom) := locus_prop @Smooth G.hom
    rw [← Scheme.homOfLE_ι_assoc G.left hle]
    infer_instance
  tfae_have 3 → 1 := by
    rintro ⟨V, hV, hVs⟩ s
    refine le_locus (P := @Smooth) hVs ?_
    change _ ∈ (V : Set G.left)
    rw [hV]
    exact one_left_mem_neutralLocus s
  tfae_finish

end Smooth

end SGA.SGA3.ExposeVIB
