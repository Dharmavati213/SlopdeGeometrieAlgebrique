/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsRestrict
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantOpenBetween

/-!
# SGA 4, Exposé XVI, 3.2: open sets dense in the fibres of a smooth morphism

Let `p : X → S` be smooth and `U ⊂ X` a retrocompact open set whose fibres `U_s` are dense in `X_s`.
For a sheaf of sets `F` on `S`, the map `p^* F → j_* j^* p^* F` is bijective
(`isIso_unit_of_dense_fibres`). Here `j : U → X` is the inclusion.

As in SGA, it is enough to look at the strict localization `X₁` of `X` at a geometric point, and at
the part `U₁` of it over `U`. The fibres of `X₁` over the strict localization of `S` are connected and
their local rings are domains. So a dense open part of such a fibre is connected
(`connectedSpace_of_dense`). Hence sections of `F` do not change from `X₁` to `U₁`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap
  RestrictsBijectively etalePullbackComp etaleAdjunction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1.ExposeXIII

/-- The inclusion of an open and closed part is quasi-compact. -/
theorem quasiCompact_ι_of_isClosed {V : Scheme.{u}} (A : V.Opens) (hA : IsClosed (A : Set V)) :
    QuasiCompact A.ι := by
  refine ⟨fun K _ hK => ?_⟩
  rw [A.ι.isOpenEmbedding.isInducing.isCompact_iff, Set.image_preimage_eq_inter_range,
    Scheme.Opens.range_ι]
  exact hK.inter_right hA

/-- Let `Z` be a connected scheme all of whose local rings are domains. A quasi-compact open
immersion with dense image in `Z` has a connected source. -/
theorem connectedSpace_of_dense {Z V : Scheme.{u}} [ConnectedSpace Z]
    (hZ : ∀ z : Z, IsDomain (Z.presheaf.stalk z)) (j : V ⟶ Z) [IsOpenImmersion j] [QuasiCompact j]
    (hj : DenseRange j) : ConnectedSpace V := by
  -- every point `z` has a generization `η` which specializes to all generizations of `z`
  have hη : ∀ z : Z, ∃ η : Z, ∀ y : Z, y ⤳ z → η ⤳ y := by
    intro z
    have := hZ z
    refine ⟨Z.fromSpecStalk z ⟨⊥, Ideal.isPrime_bot⟩, fun y hy => ?_⟩
    obtain ⟨q, rfl⟩ : y ∈ Set.range (Z.fromSpecStalk z) := by
      rw [Scheme.range_fromSpecStalk]; exact hy
    exact ((PrimeSpectrum.le_iff_specializes _ _).1
      (bot_le : (⊥ : Ideal (Z.presheaf.stalk z)) ≤ q.asIdeal)).map
        (Z.fromSpecStalk z).continuous
  -- points of the closure of an open and closed part `A` are specializations of points of `A`
  have hcl : ∀ A : V.Opens, IsClosed (A : Set V) → ∀ z ∈ closure (j '' (A : Set V)),
      ∃ a ∈ A, j a ⤳ z := by
    intro A hA z hz
    have := quasiCompact_ι_of_isClosed A hA
    have hr : j '' (A : Set V) = Set.range (fun x => (A.ι ≫ j).base x) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
    rw [hr] at hz
    obtain ⟨x, hx⟩ := exists_specializes_of_mem_closure_range (A.ι ≫ j) hz
    exact ⟨x.1, x.2, hx⟩
  have hne : Nonempty V := hj.nonempty_iff.2 inferInstance
  have hpre : PreconnectedSpace V := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    let A : V.Opens := ⟨s, hs.isOpen⟩
    let B : V.Opens := ⟨sᶜ, hs.compl.isOpen⟩
    have hunion : closure (j '' s) ∪ closure (j '' sᶜ) = Set.univ := by
      rw [← closure_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]
      exact hj.closure_range
    have hdisj : closure (j '' s) ∩ closure (j '' sᶜ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨h1, h2⟩
      obtain ⟨a, ha, haz⟩ := hcl A hs.isClosed z h1
      obtain ⟨b, hb, hbz⟩ := hcl B hs.compl.isClosed z h2
      obtain ⟨η, hη⟩ := hη z
      have hAo : IsOpen (j '' s) := j.isOpenEmbedding.isOpenMap s hs.isOpen
      have hBo : IsOpen (j '' sᶜ) := j.isOpenEmbedding.isOpenMap _ hs.compl.isOpen
      obtain ⟨x, hx, hxη⟩ := (hη _ haz).mem_open hAo ⟨a, ha, rfl⟩
      obtain ⟨y, hy, hyη⟩ := (hη _ hbz).mem_open hBo ⟨b, hb, rfl⟩
      exact hy (j.isOpenEmbedding.injective (hxη.trans hyη.symm) ▸ hx)
    have hclopen : IsClopen (closure (j '' s)) := by
      refine ⟨isClosed_closure, ?_⟩
      have : closure (j '' s) = (closure (j '' sᶜ))ᶜ := by
        refine Set.Subset.antisymm (fun z hz hz' => ?_) fun z hz => ?_
        · exact (hdisj ▸ (⟨hz, hz'⟩ : z ∈ closure (j '' s) ∩ closure (j '' sᶜ)) : z ∈ (∅ : Set Z))
        · exact ((hunion ▸ Set.mem_univ z : z ∈ closure (j '' s) ∪ closure (j '' sᶜ))).resolve_right
            hz
      rw [this]
      exact isClosed_closure.isOpen_compl
    rcases isClopen_iff.1 hclopen with h | h
    · left
      exact Set.image_eq_empty.1 (Set.subset_eq_empty subset_closure h)
    · right
      have h' : closure (j '' sᶜ) = ∅ := by rw [h, Set.univ_inter] at hdisj; exact hdisj
      have := Set.image_eq_empty.1 (Set.subset_eq_empty subset_closure h')
      exact Set.compl_empty_iff.1 this
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

section Local

variable {X S U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  (p : X ⟶ S) [Smooth p] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

section Fibre

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (ξ ≫ p).strictLocalization)

omit [IsSepClosed Ω] in
/-- The local rings of the fibres of `X₁ → S₁` are domains, if `p` is smooth. -/
theorem isDomain_stalk_milnorFibre_of_smooth (z : milnorFibre (p := p) t) :
    IsDomain ((milnorFibre (p := p) t).presheaf.stalk z) := by
  have hs : Smooth (pullback.snd (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t) :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_fibreOver t) ‹Smooth p›
  have := SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field K
    (pullback.snd (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t)
    (milnorFibreToFibre (p := p) t z)
  have := weaklyEtale_SpecMap_stalkMap (milnorFibreToFibre (p := p) t) z
  exact isDomain_of_weaklyEtale_SpecMap ((milnorFibreToFibre (p := p) t).stalkMap z)

omit [IsSepClosed Ω] [Smooth p] [IsOpenImmersion j] in
/-- If the fibres of `U` are dense in those of `X`, every point of the fibre of `X₁ → S₁` has a
generization over `U`. -/
theorem exists_specializes_milnorFibre
    (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) (z : milnorFibre (p := p) t) :
    ∃ z' : milnorFibre (p := p) t, z' ⤳ z ∧
      ξ.fromSpecStrictLocalization (pullback.fst (p.strictLocalizationMap ξ) t z') ∈
        Set.range j := by
  obtain ⟨⟨s, φ⟩, hφ⟩ := (Scheme.SpecToEquivOfField K S).symm.surjective
    (t ≫ (ξ ≫ p).fromSpecStrictLocalization)
  have hφ' : Spec.map φ ≫ S.fromSpecResidueField s = t ≫ (ξ ≫ p).fromSpecStrictLocalization := hφ
  have hw : fibreOverFst (p := p) t ≫ p = (pullback.snd (pullback.snd p
      (ξ ≫ p).fromSpecStrictLocalization) t ≫ Spec.map φ) ≫ S.fromSpecResidueField s :=
    (isPullback_fibreOver (p := p) t).w.trans
      ((congrArg (_ ≫ ·) hφ'.symm).trans (Category.assoc _ _ _).symm)
  let r : fibreOver (p := p) t ⟶ p.fiber s := pullback.lift _ _ hw
  have hr1 : r ≫ p.fiberι s = fibreOverFst t := pullback.lift_fst _ _ _
  have hr : IsPullback r (pullback.snd (pullback.snd p (ξ ≫ p).fromSpecStrictLocalization) t)
      (p.fiberToSpecResidueField s) (Spec.map φ) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p (S.fromSpecResidueField s))
    have e : r ≫ pullback.fst p (S.fromSpecResidueField s) = fibreOverFst t := hr1
    rw [hφ', e]
    exact isPullback_fibreOver t
  have hflat : Flat (Spec.map φ) := inferInstance
  have hrflat : Flat r := MorphismProperty.of_isPullback (P := @Flat) hr.flip hflat
  have hmflat : Flat (milnorFibreToFibre (p := p) t) := inferInstance
  let q : milnorFibre (p := p) t ⟶ p.fiber s := milnorFibreToFibre t ≫ r
  have hq : q ≫ p.fiberι s = pullback.fst _ _ ≫ ξ.fromSpecStrictLocalization := by
    rw [Category.assoc, hr1, milnorFibreToFibre_fibreOverFst]
  -- the inclusion of `U_s` in `X_s`
  let js : pullback (p.fiberι s) j ⟶ p.fiber s := pullback.fst _ _
  have hjs : Set.range js = p.fiberι s ⁻¹' Set.range j := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨pullback.snd (p.fiberι s) j y, by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      exact ⟨w, hw⟩
  have hz : q z ∈ closure (Set.range (fun x => js.base x)) := by
    have : Dense (Set.range js) := hjs ▸ hU s
    exact this _
  obtain ⟨x, hx⟩ := exists_specializes_of_mem_closure_range js hz
  obtain ⟨z', hz', hzx⟩ := Flat.generalizingMap q hx
  refine ⟨z', hz', ?_⟩
  have : js x ∈ p.fiberι s ⁻¹' Set.range j := hjs ▸ ⟨x, rfl⟩
  rw [← Scheme.Hom.comp_apply, ← hq, Scheme.Hom.comp_apply, hzx]
  exact this

end Fibre

/-- The part `U₁` of the strict localization `X₁` over `U` has geometrically connected fibres over
`S₁`. -/
theorem geometricallyConnected_fst_strictLocalizationMap
    (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) :
    GeometricallyConnected (pullback.fst ξ.fromSpecStrictLocalization j ≫
      p.strictLocalizationMap ξ) := by
  refine geometricallyConnected_of_forall_isSepClosed _ fun K _ _ t => ?_
  let a := pullback.fst ξ.fromSpecStrictLocalization j
  let m : pullback (a ≫ p.strictLocalizationMap ξ) t ⟶ milnorFibre (p := p) t :=
    pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm1 : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a := pullback.lift_fst _ _ _
  have hm : IsPullback m (pullback.fst _ _) (pullback.fst (p.strictLocalizationMap ξ) t) a := by
    refine IsPullback.of_right ?_ hm1
      (IsPullback.of_hasPullback (p.strictLocalizationMap ξ) t).flip
    have e : m ≫ pullback.snd _ _ = pullback.snd _ _ :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [e]
    exact (IsPullback.of_hasPullback _ _).flip
  have hao : IsOpenImmersion a := inferInstance
  have haq : QuasiCompact a := inferInstance
  have : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hm.flip hao
  have : QuasiCompact m := MorphismProperty.of_isPullback (P := @QuasiCompact) hm.flip haq
  have hZ : ConnectedSpace (milnorFibre (p := p) t) :=
    p.connectedSpace_milnorFibre_of_smooth_opens (W := ⊤) ξ trivial t
  refine connectedSpace_of_dense (isDomain_stalk_milnorFibre_of_smooth ξ p t) m fun z => ?_
  obtain ⟨z', hz', u, hu⟩ := exists_specializes_milnorFibre ξ p j t hU z
  refine hz'.mem_closed isClosed_closure (subset_closure ?_)
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ξ.fromSpecStrictLocalization) (g := j)
    (pullback.fst (p.strictLocalizationMap ξ) t z') u hu.symm
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hm z' y hy.symm
  exact ⟨w, hw⟩

/-- XVI.3.2 on stalks: for a sheaf of sets `F` on `S`, the sections of `p^* F` over `X₁` and over `U₁`
agree. -/
theorem restrictsBijectively_fst_of_dense_fibres
    (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) (F : Sheaf S.smallEtaleTopology (Type u)) :
    RestrictsBijectively (pullback.fst ξ.fromSpecStrictLocalization j)
      ((etalePullback ξ.fromSpecStrictLocalization).obj ((etalePullback p).obj F)) := by
  let a := pullback.fst ξ.fromSpecStrictLocalization j
  have hflat : Flat (p.strictLocalizationMap ξ) :=
    flat_strictLocalizationMap_of_smooth_opens (W := ⊤) ξ p trivial
  have hconn : GeometricallyConnected (p.strictLocalizationMap ξ) :=
    geometricallyConnected_strictLocalizationMap_of_smooth_opens (W := ⊤) ξ p trivial
  have hconn' := geometricallyConnected_fst_strictLocalizationMap ξ p j hU
  have hqc : QuasiCompact a := inferInstance
  let F₁ := (etalePullback (ξ ≫ p).fromSpecStrictLocalization).obj F
  have h₁ : RestrictsBijectively (p.strictLocalizationMap ξ) F₁ := .of_geometricallyConnected _ _
  have h₂ : RestrictsBijectively (a ≫ p.strictLocalizationMap ξ) F₁ :=
    .of_geometricallyConnected _ _
  have h₃ : RestrictsBijectively a ((etalePullback (p.strictLocalizationMap ξ)).obj F₁) :=
    h₁.comp_iff_left.1 h₂
  rw [RestrictsBijectively.comp_sheaf_iff] at h₃ ⊢
  rwa [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization] at h₃

end Local

section Global

variable {X S U : Scheme.{u}} (p : X ⟶ S) [Smooth p] (j : U ⟶ X) [IsOpenImmersion j]
  [QuasiCompact j]

/-- The base change map of the square `(j, 𝟙, j, 𝟙)` is an isomorphism for `p^* F`. This is the
unit `p^* F → j_* j^* p^* F`, up to the identifications `𝟙_* = 𝟙` and `𝟙^* = 𝟙`. -/
theorem isIso_etaleBaseChangeMap_of_dense_fibres
    (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) (F : Sheaf S.smallEtaleTopology (Type u)) :
    IsIso ((etaleBaseChangeMap (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j) (by simp)).app
      ((etalePullback p).obj F)) := by
  have w : j ≫ 𝟙 X = j ≫ 𝟙 X := rfl
  have hcons := Scheme.isConservative_pointSmallEtale (fun y : X ↦ X.fromSpecAlgClosure y) (by
    refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨y, _, X.fromSpecAlgClosure_apply y⟩)
  rw [hcons.jointlyReflectIsomorphisms_type.isIso_iff]
  rintro ⟨Ψ, hΨ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hΨ
  rw [isIso_iff_bijective]
  let y := X.fromSpecAlgClosure x
  let H := (etalePullback p).obj F
  refine Scheme.bijective_sheafFiber_etaleBaseChangeMap_of_bijective w H y
    ((𝟙 X : X ⟶ X).bijective_pushforwardStalkToStrictLocalization _ _).2 ?_
  rw [Scheme.bijective_etaleSquareRestrict_iff]
  let z := y ≫ 𝟙 X
  let a : pullback z.fromSpecStrictLocalization (𝟙 X) ⟶ Spec z.strictLocalization :=
    pullback.fst _ _
  let a' : pullback y.fromSpecStrictLocalization j ⟶ Spec y.strictLocalization := pullback.fst _ _
  let q := Scheme.strictLocalizationPullbackMap w y
  have hq : q ≫ a = a' ≫ (𝟙 X : X ⟶ X).strictLocalizationMap y :=
    Scheme.strictLocalizationPullbackMap_fst w y
  have ha : RestrictsBijectively a ((etalePullback z.fromSpecStrictLocalization).obj H) :=
    .of_isIso _ _
  have ha' : RestrictsBijectively a' ((etalePullback y.fromSpecStrictLocalization).obj H) :=
    restrictsBijectively_fst_of_dense_fibres y p j hU F
  have hslm : RestrictsBijectively ((𝟙 X : X ⟶ X).strictLocalizationMap y)
      ((etalePullback z.fromSpecStrictLocalization).obj H) :=
    Scheme.restrictsBijectively_strictLocalizationMap (𝟙 X) y H
  have h₁ : RestrictsBijectively a' ((etalePullback ((𝟙 X : X ⟶ X).strictLocalizationMap y)).obj
      ((etalePullback z.fromSpecStrictLocalization).obj H)) := by
    rw [RestrictsBijectively.comp_sheaf_iff,
      Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Category.comp_id]
    exact ha'
  have h₂ : RestrictsBijectively (q ≫ a) ((etalePullback z.fromSpecStrictLocalization).obj H) :=
    (hslm.comp_iff_left.2 h₁).of_eq hq.symm
  have h₃ := ha.comp_iff_left.1 h₂
  rw [RestrictsBijectively.comp_sheaf_iff] at h₃
  rw [pullback.condition] at h₃
  exact h₃

end Global

section Unit

variable {X U : Scheme.{u}}

/-- Pulling back étale schemes along the identity does nothing. -/
noncomputable def etalePullbackFunctorIdIso (X : Scheme.{u}) :
    Scheme.Etale.pullback (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun W => MorphismProperty.Over.isoMk (asIso (pullback.fst W.hom (𝟙 X)))
    ((pullback.condition (f := W.hom) (g := 𝟙 X)).trans (Category.comp_id _))) fun {V W} φ => by
      apply MorphismProperty.Over.Hom.ext
      rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
      exact pullback.lift_fst _ _ _

/-- The direct image along the identity is the identity. -/
noncomputable def etalePushforwardIdIso (X : Scheme.{u}) :
    etalePushforward (𝟙 X) ≅ 𝟭 (Sheaf X.smallEtaleTopology (Type u)) :=
  Functor.sheafPushforwardContinuousId' (etalePullbackFunctorIdIso X) (Type u) X.smallEtaleTopology

theorem baseChangeComparison_id (j : U ⟶ X) :
    Scheme.Etale.baseChangeComparison (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j) rfl = 𝟙 _ := by
  ext W : 2
  apply MorphismProperty.Over.Hom.ext
  change Scheme.Etale.baseChangeComparisonHom (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j) rfl W.hom =
    𝟙 _
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · rw [Category.assoc, Scheme.Etale.baseChangeComparisonHom_fst_fst, Category.id_comp]
    · rw [Category.assoc, Scheme.Etale.baseChangeComparisonHom_fst_snd, Category.id_comp,
        pullback.condition]
  · rw [Scheme.Etale.baseChangeComparisonHom_snd, Category.id_comp]

/-- If the base change map of the square `(j, 𝟙, j, 𝟙)` is an isomorphism for `G`, then so is the
unit `G → j_* j^* G`. -/
theorem isIso_unit_of_isIso_etaleBaseChangeMap (j : U ⟶ X) (G : Sheaf X.smallEtaleTopology (Type u))
    (h : IsIso ((etaleBaseChangeMap (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j) rfl).app G)) :
    IsIso ((etaleAdjunction j).unit.app G) := by
  have : (etalePushforward (𝟙 X)).IsEquivalence :=
    Functor.isEquivalence_of_iso (etalePushforwardIdIso X).symm
  have : (etalePullback (𝟙 X)).IsEquivalence :=
    (etaleAdjunction (𝟙 X)).isEquivalence_left_of_isEquivalence_right
  have h1 := unit_mateEquiv (etaleAdjunction j) (etaleAdjunction (𝟙 X))
    (etaleBaseChangeMap (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j) rfl) G
  rw [Scheme.mateEquiv_etaleBaseChangeMap] at h1
  have h2 : IsIso ((Scheme.etalePushforwardComparison (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j)
      rfl).app ((etalePullback j).obj G)) := by
    refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf X.smallEtaleTopology (Type u)) ?_ _
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W => ?_
    change IsIso (((etalePullback j).obj G).obj.map ((Scheme.Etale.baseChangeComparison (f := 𝟙 X)
      (g := 𝟙 X) (h := j) (f' := j) rfl).app W.unop).op)
    rw [baseChangeComparison_id]
    infer_instance
  have h3 : IsIso ((etalePushforward (𝟙 X)).map ((etaleAdjunction j).unit.app G) ≫
      (Scheme.etalePushforwardComparison (f := 𝟙 X) (g := 𝟙 X) (h := j) (f' := j)
        rfl).app ((etalePullback j).obj G)) := by
    rw [h1]
    refine IsIso.comp_isIso' inferInstance ?_
    have := h
    exact Functor.map_isIso (etalePushforward (𝟙 X)) ((etaleBaseChangeMap (f := 𝟙 X) (g := 𝟙 X)
      (h := j) (f' := j) rfl).app G)
  have h4 : IsIso ((etalePushforward (𝟙 X)).map ((etaleAdjunction j).unit.app G)) :=
    IsIso.of_isIso_comp_right _ ((Scheme.etalePushforwardComparison (f := 𝟙 X) (g := 𝟙 X) (h := j)
      (f' := j) rfl).app ((etalePullback j).obj G))
  exact isIso_of_reflects_iso _ (etalePushforward (𝟙 X))

/-- XVI.3.2: let `p : X → S` be smooth and `j : U → X` an open immersion such that the fibre `U_s` is
dense in `X_s` for every `s ∈ S`. Then `p^* F → j_* j^* p^* F` is an isomorphism, for every sheaf of
sets `F` on `S`.

Difference with SGA: `j` is quasi-compact. SGA says that the general case is easily reduced to this
one. -/
theorem isIso_unit_of_dense_fibres {S : Scheme.{u}} (p : X ⟶ S) [Smooth p] (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j))
    (F : Sheaf S.smallEtaleTopology (Type u)) :
    IsIso ((etaleAdjunction j).unit.app ((etalePullback p).obj F)) :=
  isIso_unit_of_isIso_etaleBaseChangeMap j _ (isIso_etaleBaseChangeMap_of_dense_fibres p j hU F)

end Unit

end SGA.SGA4.ExposeXVI
