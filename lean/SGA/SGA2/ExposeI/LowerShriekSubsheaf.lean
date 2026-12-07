/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.ClosedSupportSubsheaf
import SGA.SGA2.ExposeI.LocallyClosedComposition
import SGA.SGA2.ExposeI.OpenExtensionCounit
import StacksFrontier.Topology.Sheaves.ClosedImmersion.Pushforward

/-!
# SGA 2, Exposé I, 1.2: the functor `i_!` is the subsheaf of sections with closed support

Let `Z` be a locally closed subset of a topological space `X`, with inclusion `i`. In 1.3 the functor `i_!` is
the left adjoint of `i^!`. In 1.2 it is the subsheaf of `i_*(G)` of the sections with closed support
(`ClosedSupportSubsheaf`). This file shows that the two are the same.

* `lowerShriekToPushforward`: the map `i_!(G) → i_*(G)`, natural in `G`;
* `lowerShriekToPushforward_injective`: it is injective on sections;
* `range_lowerShriekToPushforward`: its image over `U` consists of the sections whose support is closed in `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat Topology

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeI

variable {X : TopCat.{u}}

/-! ### Open sets -/

section Open

variable (V : Opens X) (F : Sheaf AddCommGrpCat.{u} X)

/-- The extension by zero of `F|V`, before one takes the associated sheaf. -/
abbrev openLan : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  V.isOpenEmbedding.functor.op.lan.obj (V.isOpenEmbedding.functor.op ⋙ F.obj)

/-- The map from this presheaf to `F`. -/
abbrev openLanCounit : openLan V F ⟶ F.obj :=
  (V.isOpenEmbedding.functor.op.lanAdjunction AddCommGrpCat.{u}).counit.app F.obj

theorem toSheafify_openExtensionNaiveAdjunction_counit :
    toSheafify (Opens.grothendieckTopology X) (openLan V F) ≫
        ((openExtensionNaiveAdjunction V).counit.app F).hom = openLanCounit V F := by
  rw [openExtensionNaiveAdjunction_counit]
  have h := ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
    (openLan V F) F).apply_symm_apply (openLanCounit V F)
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at h
  exact h

/-- Over an open set that is not contained in `V`, the presheaf is zero. -/
theorem subsingleton_openLan {U : Opens X} (hU : ¬ U ≤ V) :
    Subsingleton ((openLan V F).obj (op U)) := by
  let L := V.isOpenEmbedding.functor.op
  have : IsEmpty (CostructuredArrow L (op U)) := ⟨fun A => hU
    (A.hom.unop.le.trans (by rintro x ⟨y, hy, rfl⟩; exact y.property))⟩
  have hF : IsZero (CostructuredArrow.proj L (op U) ⋙ (L ⋙ F.obj)) :=
    Functor.isZero _ (fun A => isEmptyElim A)
  exact AddCommGrpCat.subsingleton_of_isZero
    (((colimit.isColimit _).isZero_pt hF).of_iso (L.leftKanExtensionObjIsoColimit (L ⋙ F.obj) (op U)))

/-- Over an open set contained in `V`, every section of `F` comes from the presheaf. -/
theorem openLanCounit_surjective {U : Opens X} (hU : U ≤ V) :
    Function.Surjective ((openLanCounit V F).app (op U)) := by
  let L := V.isOpenEmbedding.functor.op
  have : Mono V.inclusion' := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  have he : V.isOpenEmbedding.functor.obj ((Opens.map V.inclusion').obj U) = U :=
    (Opens.functor_map_eq_inf V U).trans (inf_eq_left.mpr hU)
  have key : ∀ W : Opens ((Opens.toTopCat X).obj V),
      Function.Surjective ((openLanCounit V F).app (op (V.isOpenEmbedding.functor.obj W))) := by
    intro W
    have hc := L.lanUnit_app_app_lanAdjunction_counit_app_app F.obj (op W)
    intro s
    exact ⟨((L.lanUnit.app (L ⋙ F.obj)).app (op W)) s, ConcreteCategory.congr_hom hc s⟩
  have := key ((Opens.map V.inclusion').obj U)
  rwa [he] at this

/-- A section of `F` over `U` comes from the extension by zero of `F|V` exactly when it is zero on an
open set that covers `U` together with `V`. -/
theorem mem_range_openExtensionNaiveAdjunction_counit {U : Opens X} (s : F.presheaf.obj (op U)) :
    s ∈ Set.range (((openExtensionNaiveAdjunction V).counit.app F).hom.app (op U)) ↔
      ∃ (O : Opens X) (hO : O ≤ U), U ≤ V ⊔ O ∧ F.presheaf.map (homOfLE hO).op s = 0 := by
  let ε := (openExtensionNaiveAdjunction V).counit.app F
  let E : Sheaf AddCommGrpCat.{u} X := (iBang_open V).obj (V.sheafRestrict.obj F)
  have hfac : ∀ (N : Opens X) (a : (openLan V F).obj (op N)),
      ε.hom.app (op N) ((toSheafify (Opens.grothendieckTopology X) (openLan V F)).app (op N) a) =
        (openLanCounit V F).app (op N) a := fun N a =>
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.app (op N)) (toSheafify_openExtensionNaiveAdjunction_counit V F)) a
  have hmono : Mono ε := openExtensionNaiveAdjunction_counit_mono V F
  have hinj : ∀ N : Opens X, Function.Injective (ε.hom.app (op N)) := by
    intro N
    have : Mono ε.hom := (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_mono ε
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  constructor
  · rintro ⟨t, rfl⟩
    let S : Set (Opens X) := {N | ∃ h : N ≤ U, E.presheaf.map (homOfLE h).op t = 0}
    have hle : sSup S ≤ U := sSup_le fun N hN => hN.1
    refine ⟨sSup S, hle, fun x hx => ?_, ?_⟩
    · by_cases hxV : x ∈ V
      · exact Or.inl hxV
      · refine Or.inr ?_
        obtain ⟨N, hN, ⟨a, ha⟩, hxN⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
          (toSheafify (Opens.grothendieckTopology X) (openLan V F)) t x hx
        have hNV : ¬ N ≤ V := fun h => hxV (h hxN)
        have : Subsingleton ((openLan V F).obj (op N)) := subsingleton_openLan V F hNV
        refine Opens.mem_sSup.mpr ⟨N, ⟨hN.le, ?_⟩, hxN⟩
        have h0 : a = 0 := Subsingleton.elim _ _
        rw [h0, map_zero] at ha
        exact ha.symm
    · have h1 : F.presheaf.map (homOfLE hle).op (ε.hom.app (op U) t) =
          ε.hom.app (op (sSup S)) (E.presheaf.map (homOfLE hle).op t) :=
        (ConcreteCategory.congr_hom (ε.hom.naturality (homOfLE hle).op) t).symm
      refine h1.trans ?_
      have h2 : E.presheaf.map (homOfLE hle).op t = 0 := by
        refine TopCat.Sheaf.eq_of_locally_eq' E (fun N : S => N.1) (sSup S)
          (fun N => homOfLE (le_sSup N.2)) (by rw [sSup_eq_iSup']) _ _ fun N => ?_
        obtain ⟨h, hN⟩ := N.2
        rw [map_zero]
        refine Eq.trans ?_ hN
        rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]
        rfl
      rw [h2, map_zero]
  · rintro ⟨O, hO, hcov, hs⟩
    obtain ⟨a, ha⟩ := openLanCounit_surjective V F (inf_le_right : U ⊓ V ≤ V)
      (F.presheaf.map (homOfLE inf_le_left).op s)
    let b : E.presheaf.obj (op (U ⊓ V)) :=
      (toSheafify (Opens.grothendieckTopology X) (openLan V F)).app (op (U ⊓ V)) a
    have hb : ε.hom.app (op (U ⊓ V)) b = F.presheaf.map (homOfLE inf_le_left).op s :=
      (hfac _ a).trans ha
    have hnat : ∀ {N N' : Opens X} (h : N' ≤ N) (x : E.presheaf.obj (op N)),
        ε.hom.app (op N') (E.presheaf.map (homOfLE h).op x) =
          F.presheaf.map (homOfLE h).op (ε.hom.app (op N) x) := fun h x =>
      ConcreteCategory.congr_hom (ε.hom.naturality (homOfLE h).op) x
    have hcov' : U ≤ (U ⊓ V) ⊔ O := fun x hx => (hcov hx).imp (fun h => ⟨hx, h⟩) id
    let N : Bool → Opens X
      | true => U ⊓ V
      | false => O
    have hN : ∀ k, N k ≤ U
      | true => inf_le_left
      | false => hO
    let sf : ∀ k, E.presheaf.obj (op (N k))
      | true => b
      | false => 0
    have hsf : ∀ k, ε.hom.app (op (N k)) (sf k) = F.presheaf.map (homOfLE (hN k)).op s
      | true => hb
      | false => (map_zero _).trans hs.symm
    have hsup : U ≤ iSup N := fun x hx => by
      rcases hcov' hx with h | h
      · exact Opens.mem_iSup.mpr ⟨true, h⟩
      · exact Opens.mem_iSup.mpr ⟨false, h⟩
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' E N U (fun k => homOfLE (hN k)) hsup sf
      (fun k l => by
        apply hinj
        refine (hnat inf_le_left (sf k)).trans (Eq.trans ?_ (hnat inf_le_right (sf l)).symm)
        rw [hsf, hsf, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← F.presheaf.map_comp, ← F.presheaf.map_comp]
        rfl)
    refine ⟨t, TopCat.Sheaf.eq_of_locally_eq' F N U (fun k => homOfLE (hN k)) hsup _ _ fun k => ?_⟩
    refine Eq.trans ?_ (hsf k)
    exact (hnat (hN k) t).symm.trans (congrArg _ (ht k))

/-- The same for the map `j_! j^*(F) → F`, where `j : V → X` is the inclusion. -/
theorem mem_range_openExtensionByZeroAdjunction_counit {U : Opens X} (s : F.presheaf.obj (op U)) :
    s ∈ Set.range (((openExtensionByZeroAdjunction V).counit.app F).hom.app (op U)) ↔
      ∃ (O : Opens X) (hO : O ≤ U), U ≤ V ⊔ O ∧ F.presheaf.map (homOfLE hO).op s = 0 := by
  rw [← mem_range_openExtensionNaiveAdjunction_counit]
  let e := (iBang_open V).mapIso ((openPullbackSheafRestrictIso V).app F)
  have h : (openExtensionByZeroAdjunction V).counit.app F =
      e.hom ≫ (openExtensionNaiveAdjunction V).counit.app F := rfl
  rw [h]
  have hsurj : Function.Surjective (e.hom.hom.app (op U)) := by
    have : IsIso (e.hom.hom.app (op U)) :=
      inferInstanceAs (IsIso ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (evaluation _ _).obj (op U)).map e.hom))
    exact (ConcreteCategory.bijective_of_isIso _).2
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e.hom.hom.app (op U) t, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj t
    exact ⟨t, rfl⟩

/-- `j^* j_* A = A`, for the inclusion `j` of an open set. -/
instance isIso_openPullbackPushforward_counit :
    IsIso (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion').counit :=
  ClosedImmersionSheaves.sheaf_pullback_pushforward_counit_isIso AddCommGrpCat.{u}
    V.isOpenEmbedding.isInducing

/-- The map `j_! A → j_* A`, for the inclusion `j` of an open set. -/
def openLowerShriekToPushforward :
    iBang_open V ⟶ Sheaf.pushforward AddCommGrpCat.{u} V.inclusion' :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight
      (inv (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} V.inclusion').counit) (iBang_open V) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (Sheaf.pushforward AddCommGrpCat.{u} V.inclusion')
      (openExtensionByZeroAdjunction V).counit ≫
    (Functor.rightUnitor _).hom

variable (A : Sheaf AddCommGrpCat.{u} ((Opens.toTopCat X).obj V))

theorem openLowerShriekToPushforward_app :
    (openLowerShriekToPushforward V).app A =
      (iBang_open V).map (inv ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
        V.inclusion').counit.app A)) ≫
      (openExtensionByZeroAdjunction V).counit.app
        ((Sheaf.pushforward AddCommGrpCat.{u} V.inclusion').obj A) := by
  simp [openLowerShriekToPushforward]

/-- The map `j_! A → j_* A` is injective. -/
theorem openLowerShriekToPushforward_mono : Mono ((openLowerShriekToPushforward V).app A) := by
  rw [openLowerShriekToPushforward_app]
  have := openExtensionByZero_counit_mono V ((Sheaf.pushforward AddCommGrpCat.{u} V.inclusion').obj A)
  infer_instance

/-- A section of `j_* A` over `U` comes from `j_! A` exactly when it is zero on an open set that covers
`U` together with `V`. -/
theorem mem_range_openLowerShriekToPushforward {U : Opens X}
    (s : ((Sheaf.pushforward AddCommGrpCat.{u} V.inclusion').obj A).presheaf.obj (op U)) :
    s ∈ Set.range (((openLowerShriekToPushforward V).app A).hom.app (op U)) ↔
      ∃ (O : Opens X) (hO : O ≤ U), U ≤ V ⊔ O ∧
        ((Sheaf.pushforward AddCommGrpCat.{u} V.inclusion').obj A).presheaf.map (homOfLE hO).op s = 0 := by
  rw [← mem_range_openExtensionByZeroAdjunction_counit, openLowerShriekToPushforward_app]
  let e := (iBang_open V).map (inv ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
        V.inclusion').counit.app A))
  have hsurj : Function.Surjective (e.hom.app (op U)) := by
    have : IsIso (e.hom.app (op U)) :=
      inferInstanceAs (IsIso ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (evaluation _ _).obj (op U)).map e))
    exact (ConcreteCategory.bijective_of_isIso _).2
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e.hom.app (op U) t, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := hsurj t
    exact ⟨t, rfl⟩

end Open

/-! ### Locally closed sets -/

variable (W : LocallyClosedIn X)

/-- The map `i_!(G) → i_*(G)`, natural in `G`, for the inclusion `i` of a locally closed subset. -/
def lowerShriekToPushforward :
    iBang_locallyClosed W ⟶ Sheaf.pushforward AddCommGrpCat.{u} (locallyClosedExtensionInclusion W) :=
  Functor.whiskerLeft (iBang_closed (X := (Opens.toTopCat X).obj W.V) W.ZV)
    (openLowerShriekToPushforward W.V)

/-- The inclusion of a locally closed subset is an embedding. -/
theorem isInducing_locallyClosedExtensionInclusion :
    IsInducing (locallyClosedExtensionInclusion W) :=
  (IsInducing.subtypeVal (t := (W.V : Set X))).comp (IsInducing.subtypeVal (t := (W.ZV : Set W.V)))

variable (G : Sheaf AddCommGrpCat.{u} (TopCat.of (W.ZV : Set W.V)))

/-- I.1.2: the map `i_!(G) → i_*(G)` is injective on sections. -/
theorem lowerShriekToPushforward_injective (U : Opens X) :
    Function.Injective (((lowerShriekToPushforward W).app G).hom.app (op U)) := by
  have : Mono ((lowerShriekToPushforward W).app G) :=
    openLowerShriekToPushforward_mono W.V ((iBang_closed (X := (Opens.toTopCat X).obj W.V) W.ZV).obj G)
  have : Mono ((lowerShriekToPushforward W).app G).hom :=
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_mono
      ((lowerShriekToPushforward W).app G)
  exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance

/-- I.1.2: the sections of `i_!(G)` over `U` are the sections of `i_*(G)` over `U` whose support is closed
in `U`. Here `i_!` is the functor of 1.3, the left adjoint of `i^!`. -/
theorem range_lowerShriekToPushforward (U : Opens X)
    (s : G.presheaf.obj (op ((Opens.map (locallyClosedExtensionInclusion W)).obj U))) :
    s ∈ Set.range (((lowerShriekToPushforward W).app G).hom.app (op U)) ↔
      s ∈ closedSupportSubgroup (isInducing_locallyClosedExtensionInclusion W) G U := by
  let i := locallyClosedExtensionInclusion W
  refine (mem_range_openLowerShriekToPushforward W.V
    ((iBang_closed (X := (Opens.toTopCat X).obj W.V) W.ZV).obj G) s).trans ?_
  change _ ↔ IsOpen ((U : Set X) \ supportIn i G U s)
  constructor
  · rintro ⟨O, hO, hcov, hs⟩
    have hOs : ∀ x ∈ O, x ∉ supportIn i G U s := by
      rintro x hx ⟨z, hz, rfl, hne⟩
      refine hne ?_
      have hzO : z ∈ (Opens.map i).obj O := hx
      rw [← TopCat.Presheaf.germ_res_apply _ ((Opens.map i).map (homOfLE hO)) z hzO s]
      exact (congrArg _ hs).trans (map_zero _)
    obtain ⟨W', hW', hWe⟩ := exists_isOpen_preimage_eq
      (isInducing_locallyClosedExtensionInclusion W) U s
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hx⟩
    rcases hcov hxU with hxV | hxO
    · by_cases hxZ : x ∈ W.asSet
      · obtain ⟨z, hz, rfl⟩ := hxZ
        have hzU : (⟨z, hz⟩ : (W.ZV : Set W.V)) ∈ (Opens.map i).obj U := hxU
        have hzW : z.1 ∈ W' := (hWe ⟨z, hz⟩ hzU).mpr (by
          by_contra hne
          exact hx ⟨⟨z, hz⟩, hzU, rfl, hne⟩)
        refine Filter.mem_of_superset ((U.2.inter hW').mem_nhds ⟨hxU, hzW⟩) ?_
        rintro y ⟨hyU, hyW⟩
        refine ⟨hyU, ?_⟩
        rintro ⟨z', hz', rfl, hne⟩
        exact hne ((hWe z' hz').mp hyW)
      · have hxc : x ∈ W.closedHull.compl := fun h =>
          hxZ (by rw [← W.inter_closedHull]; exact ⟨hxV, h⟩)
        refine Filter.mem_of_superset ((U ⊓ W.closedHull.compl).2.mem_nhds ⟨hxU, hxc⟩) ?_
        rintro y ⟨hyU, hyc⟩
        refine ⟨hyU, ?_⟩
        rintro ⟨z', hz', rfl, hne⟩
        exact hyc (subset_closure ⟨z'.1, z'.2, rfl⟩)
    · exact Filter.mem_of_superset (O.2.mem_nhds hxO) fun y hy => ⟨hO hy, hOs y hy⟩
  · intro hs
    refine ⟨⟨_, hs⟩, fun x hx => hx.1, fun x hx => ?_, ?_⟩
    · by_cases h : x ∈ supportIn i G U s
      · obtain ⟨z, hz, rfl, -⟩ := h
        exact Or.inl z.1.2
      · exact Or.inr ⟨hx, h⟩
    · refine TopCat.Presheaf.section_ext G _ _ _ fun z hz => ?_
      rw [map_zero]
      have hzU : z ∈ (Opens.map i).obj U := hz.1
      refine (TopCat.Presheaf.germ_res_apply _ ((Opens.map i).map
        (homOfLE (show (⟨_, hs⟩ : Opens X) ≤ U from fun x hx => hx.1))) z hz s).trans ?_
      by_contra hne
      exact hz.2 ⟨z, hzU, rfl, hne⟩

end SGA.SGA2.ExposeI
