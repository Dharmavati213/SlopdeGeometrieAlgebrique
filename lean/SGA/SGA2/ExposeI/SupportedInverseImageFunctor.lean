/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.ClosedSupportAdjunction
import SGA.SGA2.ExposeI.SupportedInverseImage

/-!
# SGA 2, Exposé I, 1.1: the functor `i^!` and the subsheaf `i^!(F)` of `i^*(F)`

`SupportedInverseImage` constructs the subsheaf `i^!(F)` of `i^*(F)` by its sections. The adjunction
1.3 uses the functors `iUpperShriek_closed` and `iUpperShriek_locallyClosed`. Here we show that the two
agree: there is an injective map of functors `i^! ⟶ i^*`, and its image on sections is the subsheaf of
I.1.1.

* `closedSupportToPullback`, `range_closedSupportToPullback`: `Z` closed;
* `locallyClosedSupportToPullback`, `range_locallyClosedSupportToPullback`: `Z` locally closed.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology Set
open scoped ConcreteCategory

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeI

variable {X : TopCat.{u}}

/-! ### Closed subsets -/

theorem isInducing_closedInclusion (Z : Closeds X) : IsInducing (closedInclusion Z) :=
  IsInducing.subtypeVal

theorem range_closedInclusion (Z : Closeds X) : range (closedInclusion Z) = Z :=
  Subtype.range_val

/-- The map `i^!(F) ⟶ i^*(F)` on sections over `W`: a section of `F` with support in `Z` is sent to its
inverse image. -/
def closedSupportToPullbackApp (Z : Closeds X) (F : Sheaf AddCommGrpCat.{u} X)
    (W : Opens (TopCat.of (Z : Set X))) :
    ((iUpperShriek_closed Z).obj F).presheaf.obj (op W) ⟶
      ((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj F).presheaf.obj (op W) :=
  (underlineGammaZ_ι F Z).hom.app (op ((closedOpenExtension Z).obj W)) ≫
    toInverseImage (closedInclusion Z) F ((closedOpenExtension Z).obj W) ≫
      ((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj F).presheaf.map
        (eqToHom (closedOpenExtension_preimage Z W).symm).op

/-- The germ at `z` of the image in `i^*(F)`. -/
theorem germ_closedSupportToPullbackApp (Z : Closeds X) (F : Sheaf AddCommGrpCat.{u} X)
    (W : Opens (TopCat.of (Z : Set X))) (z : TopCat.of (Z : Set X)) (hz : z ∈ W)
    (hz' : closedInclusion Z z ∈ (closedOpenExtension Z).obj W)
    (s : ((iUpperShriek_closed Z).obj F).presheaf.obj (op W)) :
    ((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj F).presheaf.germ W z hz
        (closedSupportToPullbackApp Z F W s) =
      Stacks.Topology.ambientStalkHom (closedInclusion Z) F z
        (F.presheaf.germ ((closedOpenExtension Z).obj W) (closedInclusion Z z) hz'
          ((underlineGammaZ_ι F Z).hom.app (op ((closedOpenExtension Z).obj W)) s)) := by
  rw [← Stacks.Topology.germ_unit_app (closedInclusion Z) F ((closedOpenExtension Z).obj W) z hz']
  exact TopCat.Presheaf.germ_res_apply _ (eqToHom (closedOpenExtension_preimage Z W).symm) z hz _

/-- The map of functors `i^! ⟶ i^*`, for a closed subset. -/
def closedSupportToPullback (Z : Closeds X) :
    iUpperShriek_closed Z ⟶ Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z) where
  app F := ⟨
    { app W := closedSupportToPullbackApp Z F W.unop
      naturality W W' f := by
        ext s
        refine TopCat.Presheaf.section_ext _ _ _ _ fun z hz => ?_
        have hz' : closedInclusion Z z ∈ (closedOpenExtension Z).obj W'.unop :=
          (closedOpenExtension_mem Z _ _ z.2).mpr hz
        have hzW : z ∈ W.unop := f.unop.le hz
        have hzW' : closedInclusion Z z ∈ (closedOpenExtension Z).obj W.unop :=
          (closedOpenExtension_mem Z _ _ z.2).mpr hzW
        refine (germ_closedSupportToPullbackApp Z F W'.unop z hz hz' _).trans ?_
        refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply _ f.unop z hz _).symm
        refine Eq.trans ?_ (germ_closedSupportToPullbackApp Z F W.unop z hzW hzW' s).symm
        refine congrArg _ ?_
        refine Eq.trans (congrArg _ (ConcreteCategory.congr_hom
          ((underlineGammaZ_ι F Z).hom.naturality ((closedOpenExtension Z).map f.unop).op) s)) ?_
        exact TopCat.Presheaf.germ_res_apply F.presheaf ((closedOpenExtension Z).map f.unop) _ hz' _ }⟩
  naturality F G φ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext W s
    change closedSupportToPullbackApp Z G W.unop
        ((underlineGammaZMap φ Z).hom.app (op ((closedOpenExtension Z).obj W.unop)) s) =
      ((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).map φ).hom.app W
        (closedSupportToPullbackApp Z F W.unop s)
    have h₁ := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app
      (op ((closedOpenExtension Z).obj W.unop))) (underlineGammaZMap_comp_ι φ Z)) s
    have h₂ := fun t => ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app
      (op ((closedOpenExtension Z).obj W.unop)))
      ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (closedInclusion Z)).unit.naturality φ)) t
    have h₃ := fun t => ConcreteCategory.congr_hom
      (((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).map φ).hom.naturality
        (eqToHom (closedOpenExtension_preimage Z W.unop).symm).op) t
    refine (congrArg (fun t => ((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj G).presheaf.map
      (eqToHom (closedOpenExtension_preimage Z W.unop).symm).op
        (toInverseImage (closedInclusion Z) G ((closedOpenExtension Z).obj W.unop) t)) h₁).trans ?_
    refine (congrArg (fun t => ((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj G).presheaf.map
      (eqToHom (closedOpenExtension_preimage Z W.unop).symm).op t) (h₂ _)).trans ?_
    exact (h₃ _).symm

/-- The sections of `Γ_Z(F)` over `U` are the sections of `F` over `U` with support in `Z`. -/
theorem range_underlineGammaZ_ι (Z : Closeds X) (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    range ((underlineGammaZ_ι F Z).hom.app (op U)) =
      (sectionsSupportedOn (closedInclusion Z) F U : Set (F.presheaf.obj (op U))) := by
  have hiff : ∀ t : F.presheaf.obj (op U),
      t ∈ gammaZSections F Z U ↔ t ∈ sectionsSupportedOn (closedInclusion Z) F U := by
    intro t
    rw [mem_gammaZSections_iff, mem_sectionsSupportedOn]
    constructor
    · intro h x hx hxZ
      have hxZ' : x ∈ U ⊓ Z.compl :=
        ⟨hx, fun h' => hxZ ((range_closedInclusion Z).symm ▸ h')⟩
      rw [← F.presheaf.germ_res_apply (homOfLE inf_le_left : U ⊓ Z.compl ⟶ U) x hxZ' t]
      exact (congrArg _ h).trans (map_zero _)
    · intro h
      refine TopCat.Presheaf.section_ext F _ _ _ fun x hx => ?_
      rw [map_zero]
      refine (F.presheaf.germ_res_apply (homOfLE inf_le_left : U ⊓ Z.compl ⟶ U) x hx t).trans ?_
      exact h x hx.1 fun h' => hx.2 ((range_closedInclusion Z) ▸ h')
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    rw [← underlineGammaZSectionsEquiv_val]
    exact (hiff _).mp (underlineGammaZSectionsEquiv F Z U s).2
  · intro ht
    refine ⟨(underlineGammaZSectionsEquiv F Z U).symm ⟨t, (hiff t).mpr ht⟩, ?_⟩
    rw [← underlineGammaZSectionsEquiv_val, AddEquiv.apply_symm_apply]

/-- I.1.1, `Z` closed: the image of `i^!(F) ⟶ i^*(F)` on sections over `W` consists of the sections of
the subsheaf of I.1.1. -/
theorem range_closedSupportToPullback (Z : Closeds X) (F : Sheaf AddCommGrpCat.{u} X)
    (hZ : IsLocallyClosed (range (closedInclusion Z))) (W : Opens (TopCat.of (Z : Set X))) :
    range (((closedSupportToPullback Z).app F).hom.app (op W)) =
      (supportedInverseImage (closedInclusion Z) F hZ W : Set _) := by
  have hU : IsOpen (((closedOpenExtension Z).obj W : Set X) \ range (closedInclusion Z)) := by
    rw [range_closedInclusion]
    exact ((closedOpenExtension Z).obj W).2.sdiff Z.isClosed
  have hbij := (bijOn_toInverseImage (F := F) hZ ((closedOpenExtension Z).obj W) hU).image_eq
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    refine map_mem_supportedInverseImage (closedOpenExtension_preimage Z W).ge ?_
    refine hbij.le (mem_image_of_mem _ ?_)
    exact (range_underlineGammaZ_ι Z F _).le (mem_range_self t)
  · intro hs
    have hs' := hbij.ge (map_mem_supportedInverseImage (closedOpenExtension_preimage Z W).le hs)
    obtain ⟨f, hf, hfs⟩ := hs'
    obtain ⟨t, rfl⟩ := (range_underlineGammaZ_ι Z F _).ge hf
    refine ⟨t, ?_⟩
    refine (congrArg (((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj F).presheaf.map
        (eqToHom (closedOpenExtension_preimage Z W).symm).op) hfs).trans ?_
    refine TopCat.Presheaf.section_ext _ _ _ _ fun z hz => ?_
    refine (TopCat.Presheaf.germ_res_apply _ _ z hz _).trans ?_
    exact TopCat.Presheaf.germ_res_apply _ _ z _ _

/-- I.1.1, `Z` closed: `i^!(F) ⟶ i^*(F)` is injective. -/
theorem closedSupportToPullback_injective (Z : Closeds X) (F : Sheaf AddCommGrpCat.{u} X)
    (W : Opens (TopCat.of (Z : Set X))) :
    Function.Injective (((closedSupportToPullback Z).app F).hom.app (op W)) := by
  have hι : Function.Injective
      ((underlineGammaZ_ι F Z).hom.app (op ((closedOpenExtension Z).obj W))) := by
    intro s t hst
    apply (underlineGammaZSectionsEquiv F Z _).injective
    apply Subtype.ext
    rw [underlineGammaZSectionsEquiv_val, underlineGammaZSectionsEquiv_val, hst]
  intro s t hst
  apply hι
  refine injOn_toInverseImage (i := closedInclusion Z) (F := F) _
    ((range_underlineGammaZ_ι Z F _).le (mem_range_self s))
    ((range_underlineGammaZ_ι Z F _).le (mem_range_self t)) ?_
  refine TopCat.Presheaf.section_ext _ _ _ _ fun z hz => ?_
  have hzW : z ∈ W := (closedOpenExtension_preimage Z W).le hz
  have h := congrArg (((Sheaf.pullback AddCommGrpCat.{u} (closedInclusion Z)).obj F).presheaf.germ
    W z hzW) hst
  refine (Stacks.Topology.germ_unit_app _ F _ z hz _).trans ?_
  refine Eq.trans ?_ (Stacks.Topology.germ_unit_app _ F _ z hz _).symm
  exact ((germ_closedSupportToPullbackApp Z F W z hzW hz s).symm.trans h).trans
    (germ_closedSupportToPullbackApp Z F W z hzW hz t)

/-! ### Locally closed subsets -/

/-- The inclusion of a locally closed subset. -/
abbrev locallyClosedInclusionHom (W : LocallyClosedIn X) : TopCat.of (W.ZV : Set W.V) ⟶ X :=
  closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV ≫ Opens.inclusion' W.V

theorem isLocallyClosed_range_locallyClosedInclusionHom (W : LocallyClosedIn X) :
    IsLocallyClosed (range (locallyClosedInclusionHom W)) := by
  have : range (locallyClosedInclusionHom W) = W.asSet := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  exact this ▸ W.isLocallyClosed_asSet

/-- Inverse images along a composite `Z → V → X`. -/
def pullbackCompositeIso {Z V : TopCat.{u}} (k : Z ⟶ V) (j : V ⟶ X) :
    Sheaf.pullback AddCommGrpCat.{u} j ⋙ Sheaf.pullback AddCommGrpCat.{u} k ≅
      Sheaf.pullback AddCommGrpCat.{u} (k ≫ j) :=
  ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).comp
    (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} k)).leftAdjointUniq
      (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (k ≫ j))

/-- The inverse image of a section along a composite. -/
theorem pullbackCompositeIso_toInverseImage {Z V : TopCat.{u}} (k : Z ⟶ V) (j : V ⟶ X)
    (F : Sheaf AddCommGrpCat.{u} X) (U : Opens X) (f : F.presheaf.obj (op U)) :
    ((pullbackCompositeIso k j).hom.app F).hom.app (op ((Opens.map (k ≫ j)).obj U))
        (toInverseImage k ((Sheaf.pullback AddCommGrpCat.{u} j).obj F) ((Opens.map j).obj U)
          (toInverseImage j F U f)) =
      toInverseImage (k ≫ j) F U f := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} j).comp
      (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} k))
    (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (k ≫ j)) F
  have h' := ConcreteCategory.congr_hom (congrArg (fun m => m.hom.app (op U)) h) f
  exact h'

/-- On stalks, `k^* j^* F ≅ (k ≫ j)^* F` is the identity of the stalk of `F`. -/
theorem stalk_pullbackCompositeIso {Z V : TopCat.{u}} (k : Z ⟶ V) (j : V ⟶ X)
    (F : Sheaf AddCommGrpCat.{u} X) (z : Z) (g : F.presheaf.stalk ((k ≫ j) z)) :
    (Presheaf.stalkFunctor AddCommGrpCat.{u} z).map ((pullbackCompositeIso k j).hom.app F).hom
        (Stacks.Topology.ambientStalkHom k ((Sheaf.pullback AddCommGrpCat.{u} j).obj F) z
          (Stacks.Topology.ambientStalkHom j F (k z) g)) =
      Stacks.Topology.ambientStalkHom (k ≫ j) F z g := by
  obtain ⟨U, hU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf g
  rw [← Stacks.Topology.germ_unit_app (k ≫ j) F U z hU f]
  have h₁ := Stacks.Topology.germ_unit_app j F U (k z) hU f
  have h₂ := Stacks.Topology.germ_unit_app k ((Sheaf.pullback AddCommGrpCat.{u} j).obj F)
    ((Opens.map j).obj U) z hU (toInverseImage j F U f)
  refine (congrArg _ ((congrArg _ h₁.symm).trans h₂.symm)).trans ?_
  refine Eq.trans ?_ (congrArg _ (pullbackCompositeIso_toInverseImage k j F U f))
  exact Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _

/-- A section of `F|V` over an open set `U` of `V` comes from a section of `F` over `U`. -/
theorem toInverseImage_inclusion_surjective (V : Opens X) (F : Sheaf AddCommGrpCat.{u} X)
    (U : Opens ((Opens.toTopCat X).obj V)) :
    Function.Surjective
      (toInverseImage (Opens.inclusion' V) F (V.isOpenEmbedding.isOpenMap.functor.obj U)) := by
  have h := openPullbackUnitIso_unit_app V (V.isOpenEmbedding.isOpenMap.functor.obj U) F
  have : IsIso ((openPullbackUnitIso V).hom.app F).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map ((openPullbackUnitIso V).hom.app F)))
  have hc : V.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map V.inclusion').obj
      (V.isOpenEmbedding.isOpenMap.functor.obj U)) = V.isOpenEmbedding.isOpenMap.functor.obj U :=
    congrArg _ (Opens.map_functor_eq U)
  have : IsIso (V.isOpenEmbedding.isOpenMap.adjunction.counit.app
      (V.isOpenEmbedding.isOpenMap.functor.obj U)) := by
    have : V.isOpenEmbedding.isOpenMap.adjunction.counit.app
      (V.isOpenEmbedding.isOpenMap.functor.obj U) = eqToHom hc := Subsingleton.elim _ _
    rw [this]
    infer_instance
  have hiso : IsIso (toInverseImage (Opens.inclusion' V) F
      (V.isOpenEmbedding.isOpenMap.functor.obj U)) := by
    have h₂ : IsIso (toInverseImage (Opens.inclusion' V) F
      (V.isOpenEmbedding.isOpenMap.functor.obj U) ≫
        ((openPullbackUnitIso V).hom.app F).hom.app
          (op ((Opens.map V.inclusion').obj (V.isOpenEmbedding.isOpenMap.functor.obj U)))) := by
      refine h ▸ ?_
      infer_instance
    exact IsIso.of_isIso_comp_right _ (((openPullbackUnitIso V).hom.app F).hom.app
          (op ((Opens.map V.inclusion').obj (V.isOpenEmbedding.isOpenMap.functor.obj U))))
  exact (ConcreteCategory.bijective_of_isIso _).2

/-- The subsheaf of I.1.1, computed in two steps. -/
theorem comesFromSupported_iff (W : LocallyClosedIn X) (F : Sheaf AddCommGrpCat.{u} X)
    {T : Opens (TopCat.of (W.ZV : Set W.V))}
    (s : ((Sheaf.pullback AddCommGrpCat.{u}
      (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV)).obj
        ((iShriek_open W.V).obj F)).presheaf.obj (op T)) (z : TopCat.of (W.ZV : Set W.V)) :
    ComesFromSupported (locallyClosedInclusionHom W) F
        (((pullbackCompositeIso _ _).hom.app F).hom.app (op T) s) z ↔
      ComesFromSupported (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV)
        ((iShriek_open W.V).obj F) s z := by
  let k := closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV
  let j := Opens.inclusion' W.V
  let e := (pullbackCompositeIso k j).app F
  have he : ∀ z' : TopCat.of (W.ZV : Set W.V), Function.Injective
      ((Presheaf.stalkFunctor AddCommGrpCat.{u} z').map ((pullbackCompositeIso k j).hom.app F).hom) := by
    intro z'
    have : IsIso ((pullbackCompositeIso k j).hom.app F).hom :=
      inferInstanceAs (IsIso ((sheafToPresheaf _ _).map ((pullbackCompositeIso k j).hom.app F)))
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hgerm : ∀ (z' : TopCat.of (W.ZV : Set W.V)) (hz' : z' ∈ T),
      ((Sheaf.pullback AddCommGrpCat.{u} (k ≫ j)).obj F).presheaf.germ T z' hz'
        (((pullbackCompositeIso k j).hom.app F).hom.app (op T) s) =
      (Presheaf.stalkFunctor AddCommGrpCat.{u} z').map ((pullbackCompositeIso k j).hom.app F).hom
        (((Sheaf.pullback AddCommGrpCat.{u} k).obj
          ((Sheaf.pullback AddCommGrpCat.{u} j).obj F)).presheaf.germ T z' hz' s) := fun z' hz' =>
    (Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _).symm
  constructor
  · rintro ⟨U, hzU, hU, f, hf, hfs⟩
    refine ⟨(Opens.map j).obj U, hzU, ?_, toInverseImage j F U f, ?_, ?_⟩
    · have : (((Opens.map j).obj U : Opens ((Opens.toTopCat X).obj W.V)) :
          Set ((Opens.toTopCat X).obj W.V)) \ range k =
          Subtype.val ⁻¹' ((U : Set X) \ range (locallyClosedInclusionHom W)) := by
        ext v
        refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
        · rintro ⟨z', rfl⟩
          exact ⟨z', rfl⟩
        · rintro ⟨z', hz'⟩
          exact ⟨z', Subtype.ext hz'⟩
      exact this ▸ hU.preimage continuous_subtype_val
    · intro v hv hvZ
      refine (Stacks.Topology.germ_unit_app j F U v hv f).trans ?_
      have : j v ∉ range (locallyClosedInclusionHom W) := by
        rintro ⟨z', hz'⟩
        exact hvZ ⟨z', Subtype.ext hz'⟩
      rw [hf (j v) hv this, map_zero]
    · intro z' hz' hT
      apply he z'
      refine Eq.trans ?_ (hgerm z' hT)
      refine Eq.trans ?_ (hfs z' hz' hT)
      rw [← stalk_pullbackCompositeIso]
      exact congrArg _ (congrArg _ (Stacks.Topology.germ_unit_app j F U (k z') hz' f))
  · rintro ⟨U, hzU, hU, f, hf, hfs⟩
    let U' : Opens X := W.V.isOpenEmbedding.isOpenMap.functor.obj U
    have hU' : (Opens.map j).obj U' = U := Opens.map_functor_eq U
    obtain ⟨f', hf'⟩ := toInverseImage_inclusion_surjective W.V F U
      (((iShriek_open W.V).obj F).presheaf.map (eqToHom hU').op f)
    have hgf : ∀ (v : W.V) (hv : v ∈ U) (hv' : j v ∈ U'),
        Stacks.Topology.ambientStalkHom j F v (F.presheaf.germ U' (j v) hv' f') =
          ((iShriek_open W.V).obj F).presheaf.germ U v hv f := by
      intro v hv hv'
      refine (Stacks.Topology.germ_unit_app j F U' v hv' f').symm.trans ?_
      refine (congrArg _ hf').trans ?_
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    refine ⟨U', ⟨k z, hzU, rfl⟩, ?_, f', ?_, ?_⟩
    · have : (U' : Set X) \ range (locallyClosedInclusionHom W) =
          Subtype.val '' ((U : Set ((Opens.toTopCat X).obj W.V)) \ range k) := by
        ext x
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hx⟩
          refine ⟨v, ⟨hv, ?_⟩, rfl⟩
          rintro ⟨z', rfl⟩
          exact hx ⟨z', rfl⟩
        · rintro ⟨v, ⟨hv, hvZ⟩, rfl⟩
          refine ⟨⟨v, hv, rfl⟩, ?_⟩
          rintro ⟨z', hz'⟩
          exact hvZ ⟨z', Subtype.ext hz'⟩
      exact this ▸ W.V.isOpenEmbedding.isOpenMap _ hU
    · rintro x ⟨v, hv, rfl⟩ hx
      apply Stacks.Topology.ambientStalkHom_injective j F v
      refine (hgf v hv ⟨v, hv, rfl⟩).trans ((hf v hv ?_).trans (map_zero _).symm)
      rintro ⟨z', rfl⟩
      exact hx ⟨z', rfl⟩
    · intro z' hz' hT
      obtain ⟨v, hv, hvz⟩ := id hz'
      have hzU' : k z' ∈ U := by
        have : v = k z' := Subtype.ext hvz
        exact this ▸ hv
      refine Eq.trans ?_ (hgerm z' hT).symm
      refine Eq.trans ?_ (congrArg _ (hfs z' hzU' hT))
      rw [← stalk_pullbackCompositeIso]
      exact congrArg _ (congrArg _ (hgf (k z') hzU' hz'))

/-- The map of functors `i^! ⟶ i^*`, for a locally closed subset. -/
def locallyClosedSupportToPullback (W : LocallyClosedIn X) :
    iUpperShriek_locallyClosed W ⟶ Sheaf.pullback AddCommGrpCat.{u} (locallyClosedInclusionHom W) :=
  Functor.whiskerLeft (iShriek_open W.V)
      (closedSupportToPullback (X := (Opens.toTopCat X).obj W.V) W.ZV) ≫
    (pullbackCompositeIso _ _).hom

private theorem bijective_pullbackCompositeIso_app (W : LocallyClosedIn X)
    (F : Sheaf AddCommGrpCat.{u} X) (T : Opens (TopCat.of (W.ZV : Set W.V))) :
    Function.Bijective (((pullbackCompositeIso
      (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV)
        (Opens.inclusion' W.V)).hom.app F).hom.app (op T)) := by
  have : IsIso ((pullbackCompositeIso (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV)
      (Opens.inclusion' W.V)).hom.app F).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map ((pullbackCompositeIso _ _).hom.app F)))
  exact ConcreteCategory.bijective_of_isIso _

/-- I.1.1: the functor `i^!` of the adjunction 1.3 is the subsheaf `i^!(F)` of `i^*(F)`. The image of
`i^!(F) ⟶ i^*(F)` on sections over `T` consists of the sections of the subsheaf of I.1.1. -/
theorem range_locallyClosedSupportToPullback (W : LocallyClosedIn X) (F : Sheaf AddCommGrpCat.{u} X)
    (T : Opens (TopCat.of (W.ZV : Set W.V))) :
    range (((locallyClosedSupportToPullback W).app F).hom.app (op T)) =
      (supportedInverseImage (locallyClosedInclusionHom W) F
        (isLocallyClosed_range_locallyClosedInclusionHom W) T : Set _) := by
  have hZ : IsLocallyClosed (range (closedInclusion (X := (Opens.toTopCat X).obj W.V) W.ZV)) := by
    rw [range_closedInclusion]
    exact W.ZV.isClosed.isLocallyClosed
  have h := range_closedSupportToPullback (X := (Opens.toTopCat X).obj W.V) W.ZV
    ((iShriek_open W.V).obj F) hZ T
  ext s
  constructor
  · rintro ⟨t, rfl⟩ z hz
    exact (comesFromSupported_iff W F _ z).mpr (h.le (mem_range_self t) z hz)
  · intro hs
    obtain ⟨s', rfl⟩ := (bijective_pullbackCompositeIso_app W F T).2 s
    obtain ⟨t, rfl⟩ := h.ge fun z hz => (comesFromSupported_iff W F s' z).mp (hs z hz)
    exact ⟨t, rfl⟩

/-- I.1.1: `i^!(F) ⟶ i^*(F)` is injective. -/
theorem locallyClosedSupportToPullback_injective (W : LocallyClosedIn X)
    (F : Sheaf AddCommGrpCat.{u} X) (T : Opens (TopCat.of (W.ZV : Set W.V))) :
    Function.Injective (((locallyClosedSupportToPullback W).app F).hom.app (op T)) :=
  (bijective_pullbackCompositeIso_app W F T).1.comp
    (closedSupportToPullback_injective (X := (Opens.toTopCat X).obj W.V) W.ZV
      ((iShriek_open W.V).obj F) T)

end SGA.SGA2.ExposeI
