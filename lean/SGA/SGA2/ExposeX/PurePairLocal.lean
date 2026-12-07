/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.PureDescent
import SGA.SGA2.ExposeX.PurityHypersurface
import SGA.Foundations.Etale.FiniteEtaleLimit
import StacksFrontier.AlgebraicGeometry.StalkAffineNhdsLimit.Basic

/-!
# SGA 2, Exposé X, 3.3: purity is local

SGA 2 X.3.3: for a locally noetherian scheme `X` and a closed subset `Z`, the pair `(X, Z)` is
pure if and only if `𝒪_{X,z}` is pure for every `z ∈ Z`.

The passage between `X` and its local rings is the description of `Spec 𝒪_{X,z}` as the limit of
the affine open neighbourhoods `W` of `z` (`AlgebraicGeometry.isLimitSpecStalkCone`), of its
punctured spectrum as the limit of the `W ∖ {z}‾`, and of the finite étale covers of a limit as
the colimit of those of the stages ([Stacks, Tag 0BTV];
`AlgebraicGeometry.essSurj_finiteEtaleBaseChange_of_isLimit`,
`AlgebraicGeometry.nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit`).

* `fromSpecStalk_preimage_compl_closure`, `fromSpecStalk_preimage_eq_puncturedSpectrum`: the
  inverse image of `X ∖ {z}‾` (of an open containing every proper generization of `z`) in
  `Spec 𝒪_{X,z}` is the punctured spectrum;
* `isPure_stalk_of_isPurePair`: X.3.3, "⇒", for `X` locally noetherian;
* `fullyFaithful_pullback_of_forall_isPure`: restriction of étale coverings to an open `U` of a
  noetherian scheme is fully faithful if the local rings off `U` are pure (no depth hypothesis);
* `isPurePair_of_isNoetherian_of_forall_isPure`, `isPurePair_iff_forall_isPure`: X.3.3, "⇐" and
  the equivalence, for `X` noetherian (effectivity from [Stacks, Tag 0EY7]).

Not formalized: X.3.3 "⇐" for `X` locally noetherian but not noetherian (it needs the gluing of
étale coverings over a non-quasi-compact open).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV

section Opens

variable {X : Scheme.{u}}

/-- `V ⊓ W` as an open of `X` and its inverse image in the open subscheme `V`. -/
private lemma range_homOfLE_inf_eq (V W : X.Opens) (W' : V.toScheme.Opens)
    (hW : (W' : Set V.toScheme) = V.ι.base ⁻¹' W) :
    Set.range (X.homOfLE (inf_le_left : V ⊓ W ≤ V)) = Set.range W'.ι := by
  have h1 : Set.range (X.homOfLE (inf_le_left : V ⊓ W ≤ V)) =
      ((X.homOfLE (inf_le_left : V ⊓ W ≤ V)).opensRange : Set V.toScheme) := rfl
  rw [h1, Scheme.opensRange_homOfLE, Scheme.Opens.range_ι, hW]
  ext y
  have hy : V.ι y ∈ V := by
    rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι V]
    exact ⟨y, rfl⟩
  simp [hy]

/-- Base change of étale coverings along `V ⊓ W ⟶ V` is an equivalence iff it is along
`W' ⟶ V`, `W'` the inverse image of `W` in `V`. -/
private lemma isEquivalence_pullback_homOfLE_inf_iff (V W : X.Opens) (W' : V.toScheme.Opens)
    (hW : (W' : Set V.toScheme) = V.ι.base ⁻¹' W) :
    (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ W ≤ V))).IsEquivalence ↔
      (FEt.pullback W'.ι).IsEquivalence :=
  isEquivalence_pullback_iff_of_fac _ _
    (IsOpenImmersion.isoOfRangeEq _ _ (range_homOfLE_inf_eq V W W' hW))
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)

/-- An open of an affine open of a locally noetherian scheme is quasi-compact. -/
private lemma compactSpace_opens_of_isAffineOpen [IsLocallyNoetherian X] (W : X.Opens)
    (hW : IsAffineOpen W) (V : W.toScheme.Opens) : CompactSpace V.toScheme := by
  have : IsAffine W.toScheme := hW
  exact QuasiCompact.compactSpace_of_compactSpace V.ι

end Opens

/-- The inverse image in `Spec 𝒪_{X,z}` of the complement of `{z}‾` is the punctured spectrum:
a point of `Spec 𝒪_{X,z}` maps to a generization of `z`, which lies in `{z}‾` only if it is `z`. -/
theorem fromSpecStalk_preimage_compl_closure (X : Scheme.{u}) (z : X) :
    X.fromSpecStalk z ⁻¹ᵁ (⟨(closure {z})ᶜ, isClosed_closure.isOpen_compl⟩ : X.Opens) =
      Stacks.puncturedSpectrum (X.presheaf.stalk z) := by
  refine SetLike.ext fun y ↦ ?_
  change X.fromSpecStalk z y ∉ closure {z} ↔ y ≠ closedPoint (X.presheaf.stalk z)
  constructor
  · rintro hy rfl
    exact hy (by rw [Scheme.fromSpecStalk_closedPoint]; exact subset_closure rfl)
  · intro hy hmem
    apply hy
    have h₁ : X.fromSpecStalk z y ⤳ z := by
      have := (IsLocalRing.specializes_closedPoint y).map (X.fromSpecStalk z).continuous
      rwa [Scheme.fromSpecStalk_closedPoint] at this
    have h₂ : z ⤳ X.fromSpecStalk z y := specializes_iff_mem_closure.mpr hmem
    refine (X.fromSpecStalk z).isEmbedding.injective ?_
    rw [(h₁.antisymm h₂).eq, Scheme.fromSpecStalk_closedPoint]

/-- **SGA 2 X.3.3, "⇒"**: if `X` is locally noetherian and the pair `(X, Z)` is pure, then the
local ring `𝒪_{X,z}` is pure for every `z ∈ Z`. The pair `(X, {z}‾)` is pure
(`IsPurePair.mono`), so restriction of étale coverings from every affine open neighbourhood `W`
of `z` to `W ∖ {z}‾` is an equivalence; `Spec 𝒪_{X,z}` and its punctured spectrum are the limits
of the `W` and of the `W ∖ {z}‾`, and equivalences pass to the limit ([Stacks, Tag 0BTV]). -/
theorem isPure_stalk_of_isPurePair {X : Scheme.{u}} [IsLocallyNoetherian X] {Z : Closeds X}
    (h : IsPurePair X Z) {z : X} (hz : z ∈ Z) : IsPure (X.presheaf.stalk z) := by
  let Z' : Closeds X := ⟨closure {z}, isClosed_closure⟩
  have h' : IsPurePair X Z' :=
    h.mono (closure_minimal (Set.singleton_subset_iff.mpr hz) Z.isClosed)
  let D := affineOpenNhdsDiagram X z
  let c := specStalkCone X z
  have hc : IsLimit c := isLimitSpecStalkCone X z
  let W₀ : AffineOpenNhds X z := Classical.arbitrary _
  let U : (D.obj W₀).Opens := Scheme.Opens.ι (X := X) W₀.obj.1 ⁻¹ᵁ Z'.compl
  -- the diagrams of the `W ⊆ W₀` and of the `W ∖ {z}‾`
  let D₁ := Over.forget W₀ ⋙ D
  let c₁ := c.whisker (Over.forget W₀)
  have hc₁ : IsLimit c₁ := (Functor.Initial.isLimitWhiskerEquiv (Over.forget W₀) c).symm hc
  let D₂ := opensDiagram D W₀ U
  let c₂ := opensCone D c W₀ U
  have hc₂ : IsLimit c₂ := isLimitOpensCone D c hc W₀ U
  let ι : D₂ ⟶ D₁ := opensDiagramι D W₀ U
  let φ : c₂.pt ⟶ c₁.pt := (c.π.app W₀ ⁻¹ᵁ U).ι
  have hφ : ∀ k, c₂.π.app k ≫ ι.app k = φ ≫ c₁.π.app k := fun k ↦
    Scheme.Hom.resLE_comp_ι _ _
  have : ∀ k : Over W₀, CompactSpace (D₁.obj k) := fun k ↦
    inferInstanceAs (CompactSpace (D.obj k.left))
  have : ∀ k : Over W₀, QuasiSeparatedSpace (D₁.obj k) := fun k ↦
    inferInstanceAs (QuasiSeparatedSpace (D.obj k.left))
  have : ∀ {k k' : Over W₀} (u : k ⟶ k'), IsAffineHom (D₁.map u) := fun u ↦
    inferInstanceAs (IsAffineHom (D.map u.left))
  have : ∀ {k k' : Over W₀} (u : k ⟶ k'), IsAffineHom (D₂.map u) := fun u ↦
    inferInstanceAs (IsAffineHom ((opensDiagram D W₀ U).map u))
  have hln : ∀ k : Over W₀, IsLocallyNoetherian (D.obj k.left) := fun k ↦
    inferInstanceAs (IsLocallyNoetherian (Scheme.Opens.toScheme (X := X) k.left.obj.1))
  have : ∀ k : Over W₀, CompactSpace (D₂.obj k) := fun k ↦
    compactSpace_opens_of_isAffineOpen k.left.obj.1 k.left.property (D.map k.hom ⁻¹ᵁ U)
  have : ∀ k : Over W₀, QuasiSeparatedSpace (D₂.obj k) := fun k ↦ by
    have := hln k
    exact inferInstanceAs (QuasiSeparatedSpace (D.map k.hom ⁻¹ᵁ U).toScheme)
  -- at each stage, restriction to `W ∖ {z}‾` is an equivalence
  have hstage : ∀ k : Over W₀, (FEt.pullback (ι.app k)).IsEquivalence := fun k ↦ by
    let W : X.Opens := k.left.obj.1
    have hW : ((D.map k.hom ⁻¹ᵁ U : W.toScheme.Opens) : Set W.toScheme) =
        W.ι.base ⁻¹' Z'.compl := by
      ext y
      change (D.map k.hom ≫ Scheme.Opens.ι (X := X) W₀.obj.1) y ∈ Z'.compl ↔ W.ι y ∈ Z'.compl
      rw [show D.map k.hom ≫ Scheme.Opens.ι (X := X) W₀.obj.1 = W.ι from
        Scheme.homOfLE_ι X (leOfHom ((affineOpenNhds X z).ι.map k.hom))]
      exact Iff.rfl
    exact (isEquivalence_pullback_homOfLE_inf_iff W Z'.compl _ hW).1 (h' W)
  have hess : (FEt.pullback φ).EssSurj :=
    essSurj_finiteEtaleBaseChange_of_isLimit hc₂ ι φ hφ fun k ↦
      have := hstage k
      inferInstanceAs (FEt.pullback (ι.app k)).EssSurj
  obtain ⟨F⟩ := nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit hc₁ hc₂ ι φ hφ fun k ↦
    have := hstage k
    ⟨Functor.FullyFaithful.ofFullyFaithful (FEt.pullback (ι.app k))⟩
  have : (FEt.pullback φ).Full := F.full
  have : (FEt.pullback φ).Faithful := F.faithful
  have key : (FEt.pullback φ).IsEquivalence := { }
  change (FEt.pullback (c.π.app W₀ ⁻¹ᵁ U).ι).IsEquivalence at key
  have hP : c.π.app W₀ ⁻¹ᵁ U = Stacks.puncturedSpectrum (X.presheaf.stalk z) :=
    (specStalkCone_π_preimage X z W₀ Z'.compl).trans (fromSpecStalk_preimage_compl_closure X z)
  rw [hP] at key
  exact (isPure_iff _).2 key

/-! ### X.3.3, "⇐": full faithfulness without depth -/

section Glue

variable {Y T : Scheme.{u}}

/-- Morphisms on a family of opens agreeing on the pairwise intersections glue to their union. -/
private lemma exists_glue {J : Type*} (U : J → Y.Opens) (f : ∀ j, (U j).toScheme ⟶ T)
    (h : ∀ i j, Y.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ f i =
      Y.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ f j) :
    ∃ k : (⨆ j, U j).toScheme ⟶ T, ∀ j, Y.homOfLE (le_iSup U j) ≫ k = f j := by
  refine ⟨(Scheme.Opens.iSupOpenCover U).glueMorphisms f fun (i j : J) ↦ ?_,
    fun j ↦ (Scheme.Opens.iSupOpenCover U).ι_glueMorphisms f _ j⟩
  change pullback.fst (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) ≫ f i =
    pullback.snd (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) ≫ f j
  have hp : pullback.fst (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) ≫ (U i).ι =
      pullback.snd (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) ≫ (U j).ι := by
    rw [← Scheme.homOfLE_ι Y (le_iSup U i), ← Scheme.homOfLE_ι Y (le_iSup U j),
      ← Category.assoc, ← Category.assoc, pullback.condition]
  let l := IsOpenImmersion.lift (U i ⊓ U j).ι
    (pullback.fst (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) ≫ (U i).ι) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨?_, ?_⟩
      · exact (pullback.fst (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) x).2
      · rw [hp]
        exact (pullback.snd (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) x).2)
  have hl₁ : l ≫ Y.homOfLE inf_le_left =
      pullback.fst (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) := by
    rw [← cancel_mono (U i).ι, Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.lift_fac _ _ _
  have hl₂ : l ≫ Y.homOfLE inf_le_right =
      pullback.snd (Y.homOfLE (le_iSup U i)) (Y.homOfLE (le_iSup U j)) := by
    rw [← cancel_mono (U j).ι, Category.assoc, Scheme.homOfLE_ι]
    exact (IsOpenImmersion.lift_fac _ _ _).trans hp
  rw [← hl₁, ← hl₂, Category.assoc, Category.assoc, h i j]

/-- Morphisms out of a union of opens agreeing on each of them are equal. -/
private lemma hom_ext_iSup {J : Type*} (U : J → Y.Opens) (k k' : (⨆ j, U j).toScheme ⟶ T)
    (h : ∀ j, Y.homOfLE (le_iSup U j) ≫ k = Y.homOfLE (le_iSup U j) ≫ k') : k = k' :=
  (Scheme.Opens.iSupOpenCover U).hom_ext k k' h

end Glue

/-- A nonempty closed subset `C` of a noetherian sober space has a point with no proper
generization in `C` (a generic point of an irreducible component of `C`). -/
private lemma exists_mem_forall_specializes_eq {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    [QuasiSober α] [T0Space α] {C : Set α} (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ z ∈ C, ∀ y ∈ C, y ⤳ z → y = z := by
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t₀, ht₀S, -⟩ := Set.mem_sUnion.mp hx
  obtain ⟨t, ⟨htS, htmax⟩⟩ := hSf.exists_maximal ⟨t₀, ht₀S⟩
  have hgen := (hSi t htS).isGenericPoint_genericPoint (hSc t htS)
  refine ⟨(hSi t htS).genericPoint, Set.mem_sUnion.mpr ⟨t, htS, hgen.mem⟩, fun y hy hyz ↦ ?_⟩
  obtain ⟨t', ht'S, hyt'⟩ := Set.mem_sUnion.mp hy
  have hcl : closure {y} ⊆ t' :=
    (hSc t' ht'S).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hyt')
  have htt' : t ⊆ t' := by
    rw [← hgen.def]
    exact (closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hyz))
      isClosed_closure).trans hcl
  have ht't : t' ⊆ t := htmax ht'S htt'
  have hy : IsGenericPoint y t := by
    rw [isGenericPoint_def]
    refine le_antisymm (hcl.trans ht't) ?_
    rw [← hgen.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hyz))
      isClosed_closure
  exact hy.eq hgen

/-- If `z ∉ O` and every generization of `z` outside `O` is `z` itself, the inverse image of `O`
in `Spec 𝒪_{X,z}` is the punctured spectrum. -/
theorem fromSpecStalk_preimage_eq_puncturedSpectrum {X : Scheme.{u}} {z : X} {O : X.Opens}
    (hz : z ∉ O) (h : ∀ y, y ∉ O → y ⤳ z → y = z) :
    X.fromSpecStalk z ⁻¹ᵁ O = Stacks.puncturedSpectrum (X.presheaf.stalk z) := by
  refine SetLike.ext fun y ↦ ?_
  change X.fromSpecStalk z y ∈ O ↔ y ≠ closedPoint (X.presheaf.stalk z)
  constructor
  · rintro hy rfl
    exact hz (by rwa [Scheme.fromSpecStalk_closedPoint] at hy)
  · intro hy
    by_contra hO
    apply hy
    have h₁ : X.fromSpecStalk z y ⤳ z := by
      have := (IsLocalRing.specializes_closedPoint y).map (X.fromSpecStalk z).continuous
      rwa [Scheme.fromSpecStalk_closedPoint] at this
    refine (X.fromSpecStalk z).isEmbedding.injective ?_
    rw [h _ hO h₁, Scheme.fromSpecStalk_closedPoint]

section Extend

variable {Y : Scheme.{u}} (W : FiniteEtaleOver Y) {z : Y} {O : Y.Opens}

/-- The natural transformation from the affine open neighbourhoods of `z` to `Y`. -/
private noncomputable def nhdsToBase (z : Y) :
    affineOpenNhdsDiagram Y z ⟶ (Functor.const (AffineOpenNhds Y z)).obj Y where
  app N := Scheme.Opens.ι (X := Y) N.obj.1
  naturality N N' f := by
    change (affineOpenNhdsDiagram Y z).map f ≫ Scheme.Opens.ι (X := Y) N'.obj.1 =
      Scheme.Opens.ι (X := Y) N.obj.1 ≫ 𝟙 Y
    rw [affineOpenNhdsDiagram_map]
    exact (Scheme.homOfLE_ι _ _).trans (Category.comp_id _).symm

/-- Two sections of a finite étale cover which agree on an open `O` agree near a point `z ∉ O`
whose local ring is pure and whose proper generizations all lie in `O`. -/
private lemma exists_eq_near (hpure : IsPure (Y.presheaf.stalk z))
    (hP : Y.fromSpecStalk z ⁻¹ᵁ O = Stacks.puncturedSpectrum (Y.presheaf.stalk z))
    (s₁ s₂ : Y ⟶ W.left) (hs₁ : s₁ ≫ W.hom = 𝟙 Y) (hs₂ : s₂ ≫ W.hom = 𝟙 Y)
    (h : O.ι ≫ s₁ = O.ι ≫ s₂) :
    ∃ N : Y.Opens, z ∈ N ∧ N.ι ≫ s₁ = N.ι ≫ s₂ := by
  have : Etale W.hom := W.prop.2
  let P := Y.fromSpecStalk z ⁻¹ᵁ O
  have hFF : (finiteEtaleBaseChange P.ι).FullyFaithful := by
    have h' := (isPure_iff _).1 hpure
    rw [← hP] at h'
    exact Functor.FullyFaithful.ofFullyFaithful (FEt.pullback P.ι)
  have hb := Stacks.FundamentalGroup.bijective_restrictSection_of_fullyFaithful
    (Y.fromSpecStalk z) P.ι _ rfl hFF W
  have hr : P.ι ≫ Y.fromSpecStalk z = (Y.fromSpecStalk z).resLE O P le_rfl ≫ O.ι :=
    (Scheme.Hom.resLE_comp_ι _ _).symm
  have hσ : Y.fromSpecStalk z ≫ s₁ = Y.fromSpecStalk z ≫ s₂ := by
    have := hb.1 (a₁ := ⟨Y.fromSpecStalk z ≫ s₁, by rw [Category.assoc, hs₁, Category.comp_id]⟩)
      (a₂ := ⟨Y.fromSpecStalk z ≫ s₂, by rw [Category.assoc, hs₂, Category.comp_id]⟩)
      (Subtype.ext (by
        change P.ι ≫ Y.fromSpecStalk z ≫ s₁ = P.ι ≫ Y.fromSpecStalk z ≫ s₂
        rw [← Category.assoc, ← Category.assoc, hr, Category.assoc, Category.assoc, h]))
    exact congrArg Subtype.val this
  let N₀ : AffineOpenNhds Y z := Classical.arbitrary _
  obtain ⟨N, v, hv⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (affineOpenNhdsDiagram Y z) (nhdsToBase z) W.hom (specStalkCone Y z)
    (isLimitSpecStalkCone Y z) (i := N₀) (Scheme.Opens.ι (X := Y) N₀.obj.1 ≫ s₁)
    (Scheme.Opens.ι (X := Y) N₀.obj.1 ≫ s₂)
    (by
      have := congrArg (Scheme.Opens.ι (X := Y) N₀.obj.1 ≫ ·) hs₁
      simp only [Category.comp_id] at this
      exact ((Category.assoc _ _ _).trans this).symm)
    (by
      have := congrArg (Scheme.Opens.ι (X := Y) N₀.obj.1 ≫ ·) hs₂
      simp only [Category.comp_id] at this
      exact ((Category.assoc _ _ _).trans this).symm)
    (by
      have e := Scheme.Opens.fromSpecStalkOfMem_ι (X := Y) N₀.obj.1 z N₀.obj.2
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s₁) e).trans
        (hσ.trans ((congrArg (· ≫ s₂) e).symm.trans (Category.assoc _ _ _)))))
  refine ⟨N.obj.1, N.obj.2, ?_⟩
  have e : (affineOpenNhdsDiagram Y z).map v ≫ Scheme.Opens.ι (X := Y) N₀.obj.1 =
      Scheme.Opens.ι (X := Y) N.obj.1 := by
    rw [affineOpenNhdsDiagram_map]
    exact Scheme.homOfLE_ι _ _
  exact (congrArg (· ≫ s₁) e).symm.trans ((Category.assoc _ _ _).trans
    (hv.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s₂) e))))

/-- A section over an open `O` of a finite étale cover extends near a point `z ∉ O` whose local
ring is pure and whose proper generizations all lie in `O`: it extends over `Spec 𝒪_{Y,z}`
(purity), spreads out to a neighbourhood `N` of `z` ([Stacks, Tag 01ZC]), and the spread-out
section agrees with the given one on some `N ∩ O`, both agreeing over the punctured spectrum, the
limit of the `N ∩ O`. -/
private lemma exists_extend_near [IsLocallyNoetherian Y] (hpure : IsPure (Y.presheaf.stalk z))
    (hP : Y.fromSpecStalk z ⁻¹ᵁ O = Stacks.puncturedSpectrum (Y.presheaf.stalk z))
    (s : O.toScheme ⟶ W.left) (hs : s ≫ W.hom = O.ι) :
    ∃ (N : Y.Opens) (sN : N.toScheme ⟶ W.left), z ∈ N ∧ sN ≫ W.hom = N.ι ∧
      Y.homOfLE (inf_le_left : N ⊓ O ≤ N) ≫ sN = Y.homOfLE (inf_le_right : N ⊓ O ≤ O) ≫ s := by
  have : Etale W.hom := W.prop.2
  let D := affineOpenNhdsDiagram Y z
  let c := specStalkCone Y z
  have hc : IsLimit c := isLimitSpecStalkCone Y z
  let N₀ : AffineOpenNhds Y z := Classical.arbitrary _
  let V₀ : (D.obj N₀).Opens := Scheme.Opens.ι (X := Y) N₀.obj.1 ⁻¹ᵁ O
  let P := c.π.app N₀ ⁻¹ᵁ V₀
  have hPO : P = Y.fromSpecStalk z ⁻¹ᵁ O := specStalkCone_π_preimage Y z N₀ O
  -- extend `s` over `Spec 𝒪_{Y,z}`
  have hFF₀ : (finiteEtaleBaseChange (Y.fromSpecStalk z ⁻¹ᵁ O).ι).FullyFaithful := by
    have h' := (isPure_iff _).1 hpure
    rw [← hP] at h'
    exact Functor.FullyFaithful.ofFullyFaithful (FEt.pullback _)
  have hFF : (finiteEtaleBaseChange P.ι).FullyFaithful := by rw [hPO]; exact hFF₀
  have hb := Stacks.FundamentalGroup.bijective_restrictSection_of_fullyFaithful
    (Y.fromSpecStalk z) P.ι _ rfl hFF W
  let r : P.toScheme ⟶ O.toScheme := (Y.fromSpecStalk z).resLE O P hPO.le
  have hr : r ≫ O.ι = P.ι ≫ Y.fromSpecStalk z := Scheme.Hom.resLE_comp_ι _ _
  obtain ⟨⟨σ, hσ⟩, hσ'⟩ := hb.2 ⟨r ≫ s, by rw [Category.assoc, hs]; exact hr⟩
  have hσP : P.ι ≫ σ = r ≫ s := congrArg Subtype.val hσ'
  -- the diagrams over `N₀`
  let E₁ := Over.forget N₀ ⋙ D
  have hc₁ : IsLimit (c.whisker (Over.forget N₀)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget N₀) c).symm hc
  let D₂ := opensDiagram D N₀ V₀
  have hc₂ : IsLimit (opensCone D c N₀ V₀) := isLimitOpensCone D c hc N₀ V₀
  have : ∀ k : Over N₀, CompactSpace (E₁.obj k) := fun k ↦
    inferInstanceAs (CompactSpace (D.obj k.left))
  have : ∀ k : Over N₀, QuasiSeparatedSpace (E₁.obj k) := fun k ↦
    inferInstanceAs (QuasiSeparatedSpace (D.obj k.left))
  have : ∀ {k k' : Over N₀} (u : k ⟶ k'), IsAffineHom (E₁.map u) := fun u ↦
    inferInstanceAs (IsAffineHom (D.map u.left))
  have : ∀ {k k' : Over N₀} (u : k ⟶ k'), IsAffineHom (D₂.map u) := fun u ↦
    inferInstanceAs (IsAffineHom ((opensDiagram D N₀ V₀).map u))
  have : ∀ k : Over N₀, CompactSpace (D₂.obj k) := fun k ↦
    compactSpace_opens_of_isAffineOpen k.left.obj.1 k.left.property (D.map k.hom ⁻¹ᵁ V₀)
  have hln : ∀ k : Over N₀, IsLocallyNoetherian (D.obj k.left) := fun k ↦
    inferInstanceAs (IsLocallyNoetherian (Scheme.Opens.toScheme (X := Y) k.left.obj.1))
  have : ∀ k : Over N₀, QuasiSeparatedSpace (D₂.obj k) := fun k ↦ by
    have := hln k
    exact inferInstanceAs (QuasiSeparatedSpace (D.map k.hom ⁻¹ᵁ V₀).toScheme)
  let ι₂ := opensDiagramι D N₀ V₀
  have hD : ∀ {k k' : AffineOpenNhds Y z} (f : k ⟶ k'),
      D.map f ≫ Scheme.Opens.ι (X := Y) k'.obj.1 = Scheme.Opens.ι (X := Y) k.obj.1 := by
    intro k k' f
    rw [affineOpenNhdsDiagram_map]
    exact Scheme.homOfLE_ι _ _
  let t₁ : E₁ ⟶ (Functor.const (Over N₀)).obj Y :=
    { app := fun k ↦ Scheme.Opens.ι (X := Y) k.left.obj.1
      naturality := fun k k' u ↦ (hD u.left).trans (Category.comp_id _).symm }
  let t₂ : D₂ ⟶ (Functor.const (Over N₀)).obj Y :=
    { app := fun k ↦ ι₂.app k ≫ Scheme.Opens.ι (X := Y) k.left.obj.1
      naturality := fun k k' u ↦ (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Scheme.Opens.ι (X := Y) k'.left.obj.1) (ι₂.naturality u)).trans
          ((Category.assoc _ _ _).trans ((congrArg (ι₂.app k ≫ ·) (hD u.left)).trans
            (Category.comp_id _).symm))) }
  -- spread `σ` out to a stage `k₁`
  obtain ⟨k₁, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation E₁ t₁
    W.hom (c.whisker (Over.forget N₀)) hc₁ σ (by
      ext k
      exact (Scheme.Opens.fromSpecStalkOfMem_ι (X := Y) k.left.obj.1 z k.left.obj.2).trans hσ.symm)
  -- the restrictions to `D₂`
  let ρ : ∀ k : Over N₀, D₂.obj k ⟶ O.toScheme := fun k ↦
    (Scheme.Opens.ι (X := Y) k.left.obj.1).resLE O (D.map k.hom ⁻¹ᵁ V₀)
      ((Scheme.Hom.comp_preimage (D.map k.hom) _ O).symm.trans
        (congrArg (fun f ↦ f ⁻¹ᵁ O) (hD k.hom))).le
  have hρ : ∀ k, ρ k ≫ O.ι = ι₂.app k ≫ Scheme.Opens.ι (X := Y) k.left.obj.1 := fun k ↦
    Scheme.Hom.resLE_comp_ι _ _
  have hπι : ∀ k, (opensCone D c N₀ V₀).π.app k ≫ ι₂.app k = P.ι ≫ c.π.app k.left := fun k ↦
    Scheme.Hom.resLE_comp_ι _ _
  have hcι : ∀ k : AffineOpenNhds Y z, c.π.app k ≫ Scheme.Opens.ι (X := Y) k.obj.1 =
      Y.fromSpecStalk z := fun k ↦ Scheme.Opens.fromSpecStalkOfMem_ι (X := Y) k.obj.1 z k.obj.2
  have hπρ : (opensCone D c N₀ V₀).π.app k₁ ≫ ρ k₁ = r := by
    apply (cancel_mono O.ι).1
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hρ k₁))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hπι k₁))).trans
        (((Category.assoc _ _ _).trans (congrArg (P.ι ≫ ·) (hcι k₁.left))).trans hr.symm))
  obtain ⟨m, v, hv⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D₂ t₂ W.hom
    (opensCone D c N₀ V₀) hc₂ (i := k₁) (ι₂.app k₁ ≫ g) (ρ k₁ ≫ s)
    ((congrArg (ι₂.app k₁ ≫ ·) hg'.symm).trans (Category.assoc _ _ _).symm)
    ((hρ k₁).symm.trans ((congrArg (ρ k₁ ≫ ·) hs.symm).trans (Category.assoc _ _ _).symm))
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (hπι k₁))).trans
      (((Category.assoc _ _ _).trans (congrArg (P.ι ≫ ·) hg)).trans
        (hσP.trans ((congrArg (· ≫ s) hπρ.symm).trans (Category.assoc _ _ _)))))
  -- the neighbourhood `N` and the extension
  let N : Y.Opens := m.left.obj.1
  have hm : D₂.map v ≫ ρ k₁ = ρ m := by
    apply (cancel_mono O.ι).1
    exact ((Category.assoc _ _ _).trans ((congrArg (D₂.map v ≫ ·) (hρ k₁)).trans
      (Category.assoc _ _ _).symm)).trans
      (((congrArg (· ≫ _) (ι₂.naturality v)).trans (Category.assoc _ _ _)).trans
        ((congrArg (ι₂.app m ≫ ·) (hD v.left)).trans (hρ m).symm))
  have hv' : ι₂.app m ≫ D.map v.left ≫ g = ρ m ≫ s :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (ι₂.naturality v).symm)).trans
      (((Category.assoc _ _ _).trans hv).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) hm)))
  have hW : ((D.map m.hom ⁻¹ᵁ V₀ : N.toScheme.Opens) : Set N.toScheme) = N.ι.base ⁻¹' O := by
    ext y
    change (D.map m.hom ≫ Scheme.Opens.ι (X := Y) N₀.obj.1) y ∈ O ↔ N.ι y ∈ O
    rw [hD]
    exact Iff.rfl
  have : @IsOpenImmersion (D₂.obj m) N.toScheme (ι₂.app m) :=
    inferInstanceAs (IsOpenImmersion (D.map m.hom ⁻¹ᵁ V₀).ι)
  let e := IsOpenImmersion.isoOfRangeEq (Y.homOfLE (inf_le_left : N ⊓ O ≤ N)) (ι₂.app m)
    (range_homOfLE_inf_eq N O _ hW)
  have he : e.hom ≫ ι₂.app m = Y.homOfLE (inf_le_left : N ⊓ O ≤ N) :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (Y.homOfLE (inf_le_left : N ⊓ O ≤ N)) (ι₂.app m)
      (range_homOfLE_inf_eq N O _ hW)
  have he' : e.hom ≫ ρ m = Y.homOfLE (inf_le_right : N ⊓ O ≤ O) := by
    apply (cancel_mono O.ι).1
    exact ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (hρ m)).trans
      (Category.assoc _ _ _).symm)).trans
      (((congrArg (· ≫ N.ι) he).trans (Scheme.homOfLE_ι _ _)).trans (Scheme.homOfLE_ι _ _).symm)
  refine ⟨N, D.map v.left ≫ g, m.left.obj.2,
    (Category.assoc _ _ _).trans ((congrArg (D.map v.left ≫ ·) hg').trans (hD v.left)), ?_⟩
  exact ((congrArg (· ≫ D.map v.left ≫ g) he.symm).trans (Category.assoc _ _ _)).trans
    (((congrArg (e.hom ≫ ·) hv').trans (Category.assoc _ _ _).symm).trans
      (congrArg (· ≫ s) he'))

end Extend

/-- If `O ≠ Y` for a noetherian scheme `Y`, some `z ∉ O` has all its proper generizations in `O`,
i.e. the inverse image of `O` in `Spec 𝒪_{Y,z}` is the punctured spectrum. -/
private lemma exists_fromSpecStalk_preimage_eq {Y : Scheme.{u}} [IsNoetherian Y] {O : Y.Opens}
    (hO : O ≠ ⊤) : ∃ z, z ∉ O ∧
      Y.fromSpecStalk z ⁻¹ᵁ O = Stacks.puncturedSpectrum (Y.presheaf.stalk z) := by
  obtain ⟨z, hzC, hz⟩ := exists_mem_forall_specializes_eq (C := (O : Set Y)ᶜ)
    O.isOpen.isClosed_compl (by
      rw [Set.nonempty_compl]
      exact fun h' ↦ hO (SetLike.coe_injective h'))
  exact ⟨z, hzC, fromSpecStalk_preimage_eq_puncturedSpectrum hzC fun y hy hyz ↦ hz y hy hyz⟩

/-- **SGA 2 X.3.3, "⇐", full faithfulness** (for a noetherian scheme): if `𝒪_{Y,y}` is pure at
every `y` outside an open `U` of a noetherian scheme `Y`, restriction of étale coverings from `Y`
to `U` is fully faithful. Sections of an étale covering over `U` extend, and sections over `Y`
agreeing on `U` agree, on a maximal open `O ⊇ U`; if `O ≠ Y`, at a point `z ∉ O` all of whose
proper generizations lie in `O` the purity of `𝒪_{Y,z}` extends them over `Spec 𝒪_{Y,z}` and they
spread out to a neighbourhood of `z` ([Stacks, Tag 01ZC]), contradicting maximality. No depth
hypothesis is needed. -/
theorem fullyFaithful_pullback_of_forall_isPure {Y : Scheme.{u}} [IsNoetherian Y] (U : Y.Opens)
    (h : ∀ y : Y, y ∉ U → IsPure (Y.presheaf.stalk y)) :
    Nonempty (FEt.pullback U.ι).FullyFaithful := by
  refine Stacks.FundamentalGroup.fullyFaithful_finiteEtaleBaseChange_of_bijective_restrictSection
    U.ι fun W ↦ ⟨?_, ?_⟩
  · -- sections over `Y` agreeing on `U` agree
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hs
    have hs' : U.ι ≫ s₁ = U.ι ≫ s₂ := congrArg Subtype.val hs
    obtain ⟨O, ⟨hUO, hO⟩, hmax⟩ := (wellFounded_gt (α := Y.Opens)).has_min
      {O | U ≤ O ∧ O.ι ≫ s₁ = O.ι ≫ s₂} ⟨U, le_rfl, hs'⟩
    by_cases hOt : O = ⊤
    · subst hOt
      apply Subtype.ext
      change s₁ = s₂
      rw [← Category.id_comp s₁, ← Category.id_comp s₂, ← Scheme.toIso_inv_ι, Category.assoc,
        Category.assoc, hO]
    · exfalso
      obtain ⟨z, hz, hP⟩ := exists_fromSpecStalk_preimage_eq hOt
      obtain ⟨N, hzN, hN⟩ := exists_eq_near W (h z fun hzU ↦ hz (hUO hzU)) hP s₁ s₂ hs₁ hs₂ hO
      let V : Bool → Y.Opens := fun b ↦ cond b O N
      refine hmax (⨆ b, V b) ⟨hUO.trans (le_iSup V true), ?_⟩
        (lt_of_le_of_ne (le_iSup V true) fun he ↦ hz (he ▸ (le_iSup V false) hzN))
      refine hom_ext_iSup V _ _ fun b ↦ ?_
      rw [← Category.assoc, ← Category.assoc, Scheme.homOfLE_ι]
      cases b
      · exact hN
      · exact hO
  · -- sections over `U` extend
    rintro ⟨t, ht⟩
    obtain ⟨O, ⟨hUO, s, hs, hst⟩, hmax⟩ := (wellFounded_gt (α := Y.Opens)).has_min
      {O | ∃ (hUO : U ≤ O) (s : O.toScheme ⟶ W.left), s ≫ W.hom = O.ι ∧
        Y.homOfLE hUO ≫ s = t} ⟨U, le_rfl, t, ht, by rw [Scheme.homOfLE_rfl, Category.id_comp]⟩
    by_cases hOt : O = ⊤
    · subst hOt
      refine ⟨⟨Y.topIso.inv ≫ s, by rw [Category.assoc, hs, Scheme.toIso_inv_ι]⟩, Subtype.ext ?_⟩
      change U.ι ≫ Y.topIso.inv ≫ s = t
      have : U.ι ≫ Y.topIso.inv = Y.homOfLE hUO := by
        rw [← cancel_mono (⊤ : Y.Opens).ι, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id,
          Scheme.homOfLE_ι]
      rw [← Category.assoc, this, hst]
    · exfalso
      obtain ⟨z, hz, hP⟩ := exists_fromSpecStalk_preimage_eq hOt
      obtain ⟨N, sN, hzN, hsN, hagree⟩ :=
        exists_extend_near W (h z fun hzU ↦ hz (hUO hzU)) hP s hs
      let V : Bool → Y.Opens := fun b ↦ cond b O N
      let f : ∀ b, (V b).toScheme ⟶ W.left := fun b ↦ Bool.rec sN s b
      have hON : Y.homOfLE (inf_le_left : O ⊓ N ≤ O) ≫ s =
          Y.homOfLE (inf_le_right : O ⊓ N ≤ N) ≫ sN := by
        rw [← Scheme.homOfLE_homOfLE Y (le_of_eq (inf_comm O N)) (inf_le_right : N ⊓ O ≤ O),
          ← Scheme.homOfLE_homOfLE Y (le_of_eq (inf_comm O N)) (inf_le_left : N ⊓ O ≤ N),
          Category.assoc, Category.assoc, hagree]
      obtain ⟨s', hs'⟩ := exists_glue V f fun i j ↦ by
        cases i <;> cases j
        · rfl
        · exact hagree
        · exact hON
        · rfl
      refine hmax (⨆ b, V b) ⟨hUO.trans (le_iSup V true), s', ?_, ?_⟩
        (lt_of_le_of_ne (le_iSup V true) fun he ↦ hz (he ▸ (le_iSup V false) hzN))
      · refine hom_ext_iSup V _ _ fun b ↦ ?_
        rw [← Category.assoc, hs' b]
        refine Eq.trans ?_ (Scheme.homOfLE_ι _ _).symm
        cases b
        · exact hsN
        · exact hs
      · rw [← Scheme.homOfLE_homOfLE Y hUO (le_iSup V true), Category.assoc, hs' true]
        exact hst

/-- Full faithfulness of `FÉt(V) ⥤ FÉt(V ∩ U)`, stated with `X.homOfLE`, from the one for the
inverse image of `U` in `V`. -/
private lemma nonempty_fullyFaithful_pullback_homOfLE_inf_iff {X : Scheme.{u}} (V W : X.Opens)
    (W' : V.toScheme.Opens) (hW : (W' : Set V.toScheme) = V.ι.base ⁻¹' W) :
    Nonempty (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ W ≤ V))).FullyFaithful ↔
      Nonempty (FEt.pullback W'.ι).FullyFaithful :=
  nonempty_fullyFaithful_pullback_iff_of_fac _ _
    (IsOpenImmersion.isoOfRangeEq _ _ (range_homOfLE_inf_eq V W W' hW))
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)

/-- **SGA 2 X.3.3, "⇐"**, for a noetherian scheme: if `𝒪_{X,z}` is pure for every `z ∈ Z`, the
pair `(X, Z)` is pure. Full faithfulness on every open is
`fullyFaithful_pullback_of_forall_isPure`; effectivity is [Stacks, Tag 0EY7].

Compared with SGA: `X` is noetherian (SGA: locally noetherian). Unlike
`isPurePair_of_forall_isPure`, no depth hypothesis is made. -/
theorem isPurePair_of_isNoetherian_of_forall_isPure {X : Scheme.{u}} [IsNoetherian X]
    (Z : Closeds X) (hpure : ∀ z ∈ Z, IsPure (X.presheaf.stalk z)) : IsPurePair X Z := by
  intro V
  have : IsNoetherian V.toScheme :=
    { toIsLocallyNoetherian := inferInstance
      toCompactSpace := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _) }
  have hW : ((V.ι ⁻¹ᵁ Z.compl : V.toScheme.Opens) : Set V.toScheme) = V.ι.base ⁻¹' Z.compl :=
    rfl
  have hloc : ∀ x : V.toScheme, x ∉ V.ι ⁻¹ᵁ Z.compl → V.ι x ∈ Z := fun x hx ↦ by
    by_contra hxZ
    exact hx hxZ
  obtain ⟨F⟩ := (nonempty_fullyFaithful_pullback_homOfLE_inf_iff V Z.compl _ hW).2
    (fullyFaithful_pullback_of_forall_isPure (V.ι ⁻¹ᵁ Z.compl) fun x hx ↦
      IsPure.of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
        (hpure _ (hloc x hx)))
  have := F.full
  have := F.faithful
  have : (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).EssSurj := by
    rw [essSurj_pullback_iff_of_fac _ _
      (IsOpenImmersion.isoOfRangeEq _ _ (range_homOfLE_inf_eq V Z.compl _ hW))
      (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _)]
    exact essSurj_finiteEtaleBaseChange_of_hasPurity (V.ι ⁻¹ᵁ Z.compl).ι fun x hx ↦
      hasPurity_of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
        (hpure _ (hloc x (by simpa using hx))).hasPurity
  exact { }

/-- **SGA 2 X.3.3**, for a noetherian scheme `X` (SGA: locally noetherian): the pair `(X, Z)` is
pure if and only if `𝒪_{X,z}` is pure for every `z ∈ Z` (`isPure_stalk_of_isPurePair`,
`isPurePair_of_isNoetherian_of_forall_isPure`). -/
theorem isPurePair_iff_forall_isPure {X : Scheme.{u}} [IsNoetherian X] (Z : Closeds X) :
    IsPurePair X Z ↔ ∀ z ∈ Z, IsPure (X.presheaf.stalk z) :=
  ⟨fun h _ hz ↦ isPure_stalk_of_isPurePair h hz, isPurePair_of_isNoetherian_of_forall_isPure Z⟩

end SGA.SGA2.ExposeX
