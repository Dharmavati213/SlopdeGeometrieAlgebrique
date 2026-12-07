/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SheafLocalHomeomorph
import StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections

/-!
# SGA 2, Exposé I, 1.1: the subsheaf `i^!(F)` of `i^*(F)`

Let `Z` be a locally closed subspace of `X`, `i : Z → X` the inclusion and `F` an abelian sheaf on `X`.
SGA 2 I.1.1 says that there is exactly one subsheaf `i^!(F)` of `i^*(F)` such that, for every open set
`U` of `X` in which `U ∩ Z` is closed, the map `Γ(U, F) → Γ(U ∩ Z, i^*F)` is a bijection from the
sections with support in `Z` to `Γ(U ∩ Z, i^!(F))`.

* `sectionsSupportedOn i F U`: the sections of `F` over `U` with support in `Z`;
* `supportedInverseImage i F W`: the sections over `W` of the subsheaf `i^!(F)`;
* `existsUnique_supportedInverseImage`: I.1.1.

A subsheaf is given by its groups of sections, which are stable under restriction and described by a
local condition.
-/

universe u

open CategoryTheory TopCat TopologicalSpace Opposite Topology Set

namespace SGA.SGA2.ExposeI

variable {X Z : TopCat.{u}} (i : Z ⟶ X) (F : Sheaf AddCommGrpCat.{u} X)

/-- The canonical map `Γ(U, F) → Γ(U ∩ Z, i^*F)`. -/
noncomputable abbrev toInverseImage (U : Opens X) :
    F.presheaf.obj (op U) ⟶
      ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op ((Opens.map i).obj U)) :=
  ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app F).hom.app (op U)

/-- The sections of `F` over `U` whose support is contained in `Z`. -/
def sectionsSupportedOn (U : Opens X) : AddSubgroup (F.presheaf.obj (op U)) where
  carrier := {f | ∀ x (hx : x ∈ U), x ∉ range i → F.presheaf.germ U x hx f = 0}
  zero_mem' x hx _ := map_zero _
  add_mem' {f g} hf hg x hx hxZ := by rw [map_add, hf x hx hxZ, hg x hx hxZ, add_zero]
  neg_mem' {f} hf x hx hxZ := by rw [map_neg, hf x hx hxZ, neg_zero]

variable {i F}

theorem mem_sectionsSupportedOn {U : Opens X} {f : F.presheaf.obj (op U)} :
    f ∈ sectionsSupportedOn i F U ↔
      ∀ x (hx : x ∈ U), x ∉ range i → F.presheaf.germ U x hx f = 0 :=
  Iff.rfl

theorem map_mem_sectionsSupportedOn {U V : Opens X} (h : V ≤ U) {f : F.presheaf.obj (op U)}
    (hf : f ∈ sectionsSupportedOn i F U) :
    F.presheaf.map (homOfLE h).op f ∈ sectionsSupportedOn i F V := fun x hx hxZ =>
  (F.presheaf.germ_res_apply (homOfLE h) x hx f).trans (hf x (h hx) hxZ)

/-- A section with support in `Z` is determined by its image in `i^*(F)`. -/
theorem injOn_toInverseImage (U : Opens X) :
    InjOn (toInverseImage i F U) (sectionsSupportedOn i F U) := by
  intro f hf g hg hfg
  refine TopCat.Presheaf.section_ext F _ _ _ fun x hx => ?_
  by_cases hxZ : x ∈ range i
  · obtain ⟨z, rfl⟩ := hxZ
    apply Stacks.Topology.ambientStalkHom_injective i F z
    rw [← Stacks.Topology.germ_unit_app i F U z hx f, ← Stacks.Topology.germ_unit_app i F U z hx g]
    exact congrArg _ hfg
  · rw [hf x hx hxZ, hg x hx hxZ]

variable (i F)

/-- The section `s` of `i^*(F)` over `W` comes, near the point `z`, from a section of `F` over an open
set in which `Z` is closed, with support in `Z`. -/
def ComesFromSupported {W : Opens Z}
    (s : ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)) (z : Z) : Prop :=
  ∃ (U : Opens X) (_ : i z ∈ U) (_ : IsOpen ((U : Set X) \ range i))
    (f : F.presheaf.obj (op U)) (_ : f ∈ sectionsSupportedOn i F U),
    ∀ (z' : Z) (hz' : i z' ∈ U) (hW : z' ∈ W),
      Stacks.Topology.ambientStalkHom i F z' (F.presheaf.germ U (i z') hz' f) =
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.germ W z' hW s

variable {i F}

private theorem isOpen_inf_diff {U V : Opens X} (hU : IsOpen ((U : Set X) \ range i)) :
    IsOpen (((U ⊓ V : Opens X) : Set X) \ range i) := by
  have : ((U ⊓ V : Opens X) : Set X) \ range i = ((U : Set X) \ range i) ∩ V := by
    ext x; simp only [Opens.coe_inf, mem_sdiff, mem_inter_iff]; tauto
  rw [this]
  exact hU.inter V.2

variable (i F)

/-- The sections over `W` of the subsheaf `i^!(F)` of `i^*(F)`. -/
def supportedInverseImage (hZ : IsLocallyClosed (range i)) (W : Opens Z) :
    AddSubgroup (((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)) where
  carrier := {s | ∀ z ∈ W, ComesFromSupported i F s z}
  zero_mem' z hz := by
    obtain ⟨U, C, hU, hC, hUC⟩ := hZ
    have hzU : i z ∈ U := (hUC.le (mem_range_self z)).1
    have : U \ range i = U ∩ Cᶜ := by rw [hUC]; ext x; simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
    refine ⟨⟨U, hU⟩, hzU, ?_, 0, zero_mem _, fun z' hz' hW => ?_⟩
    · exact this ▸ hU.inter hC.isOpen_compl
    · rw [map_zero, map_zero, map_zero]
  add_mem' {s t} hs ht z hz := by
    obtain ⟨U, hzU, hU, f, hf, hfs⟩ := hs z hz
    obtain ⟨V, hzV, hV, g, hg, hgt⟩ := ht z hz
    refine ⟨U ⊓ V, ⟨hzU, hzV⟩, isOpen_inf_diff hU,
      F.presheaf.map (homOfLE inf_le_left).op f + F.presheaf.map (homOfLE inf_le_right).op g,
      add_mem (map_mem_sectionsSupportedOn _ hf) (map_mem_sectionsSupportedOn _ hg),
      fun z' hz' hW => ?_⟩
    rw [map_add, map_add, map_add, ← hfs z' hz'.1 hW, ← hgt z' hz'.2 hW]
    exact congrArg₂ (· + ·) (congrArg _ (F.presheaf.germ_res_apply (homOfLE inf_le_left) _ hz' f))
      (congrArg _ (F.presheaf.germ_res_apply (homOfLE inf_le_right) _ hz' g))
  neg_mem' {s} hs z hz := by
    obtain ⟨U, hzU, hU, f, hf, hfs⟩ := hs z hz
    refine ⟨U, hzU, hU, -f, neg_mem hf, fun z' hz' hW => ?_⟩
    rw [map_neg, map_neg, map_neg, hfs z' hz' hW]

variable {i F}

theorem mem_supportedInverseImage {hZ : IsLocallyClosed (range i)} {W : Opens Z}
    {s : ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)} :
    s ∈ supportedInverseImage i F hZ W ↔ ∀ z ∈ W, ComesFromSupported i F s z :=
  Iff.rfl

theorem map_mem_supportedInverseImage {hZ : IsLocallyClosed (range i)} {W W' : Opens Z} (h : W' ≤ W)
    {s : ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)}
    (hs : s ∈ supportedInverseImage i F hZ W) :
    ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.map (homOfLE h).op s ∈
      supportedInverseImage i F hZ W' := by
  intro z hz
  obtain ⟨U, hzU, hU, f, hf, hfs⟩ := hs z (h hz)
  refine ⟨U, hzU, hU, f, hf, fun z' hz' hW => (hfs z' hz' (h hW)).trans ?_⟩
  exact (TopCat.Presheaf.germ_res_apply _ (homOfLE h) z' hW s).symm

theorem mem_supportedInverseImage_of_local (hi : IsInducing i) {hZ : IsLocallyClosed (range i)}
    {W : Opens Z} {s : ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)}
    (hs : ∀ z ∈ W, ∃ (W' : Opens Z) (h : W' ≤ W), z ∈ W' ∧
      ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.map (homOfLE h).op s ∈
        supportedInverseImage i F hZ W') :
    s ∈ supportedInverseImage i F hZ W := by
  intro z hz
  obtain ⟨W', h, hzW', hs'⟩ := hs z hz
  obtain ⟨U, hzU, hU, f, hf, hfs⟩ := hs' z hzW'
  obtain ⟨V, hV, hVW'⟩ := hi.isOpen_iff.1 W'.2
  have hmem : ∀ z' : Z, i z' ∈ V → z' ∈ W' := fun z' hz' => hVW'.le hz'
  refine ⟨U ⊓ ⟨V, hV⟩, ⟨hzU, hVW'.ge hzW'⟩, isOpen_inf_diff hU,
    F.presheaf.map (homOfLE inf_le_left).op f, map_mem_sectionsSupportedOn _ hf,
    fun z' hz' hW => ?_⟩
  refine (congrArg _ (F.presheaf.germ_res_apply (homOfLE inf_le_left) _ hz' f)).trans ?_
  exact (hfs z' hz'.1 (hmem z' hz'.2)).trans
    (TopCat.Presheaf.germ_res_apply _ (homOfLE h) z' (hmem z' hz'.2) s)

/-- Over an open set `U` in which `Z` is closed, the sections of `i^!(F)` are exactly the images of the
sections of `F` with support in `Z`. -/
theorem bijOn_toInverseImage (hZ : IsLocallyClosed (range i)) (U : Opens X)
    (hU : IsOpen ((U : Set X) \ range i)) :
    BijOn (toInverseImage i F U) (sectionsSupportedOn i F U)
      (supportedInverseImage i F hZ ((Opens.map i).obj U)) := by
  refine ⟨fun f hf z hz => ⟨U, hz, hU, f, hf, fun z' hz' hW =>
    (Stacks.Topology.germ_unit_app i F U z' hz' f).symm⟩, injOn_toInverseImage U, fun s hs => ?_⟩
  choose V hzV hV f hf hfs using fun z : {z : Z // i z ∈ U} => hs z.1 z.2
  have hmem : ∀ {x : X} (z' : Z) (_ : i z' = x) (hzU : i z' ∈ U), x ∈ V ⟨z', hzU⟩ := by
    rintro _ z' rfl hzU
    exact hzV _
  classical
  let g : ∀ x : X, x ∈ U → F.presheaf.stalk x := fun x hx =>
    if h : ∃ z : Z, i z = x then
      F.presheaf.germ (V ⟨h.choose, h.choose_spec.symm ▸ hx⟩) x
        (hmem _ h.choose_spec _) (f ⟨h.choose, h.choose_spec.symm ▸ hx⟩)
    else 0
  have hg : ∀ x ∈ U, ∃ (W : Opens X) (_ : x ∈ W) (hWU : W ≤ U) (t : F.presheaf.obj (op W)),
      ∀ x' (hx' : x' ∈ W), F.presheaf.germ W x' hx' t = g x' (hWU hx') := by
    intro x hx
    by_cases hxZ : ∃ z : Z, i z = x
    · obtain ⟨z, rfl⟩ := hxZ
      refine ⟨V ⟨z, hx⟩ ⊓ U, ⟨hzV ⟨z, hx⟩, hx⟩, inf_le_right,
        F.presheaf.map (homOfLE inf_le_left).op (f ⟨z, hx⟩), fun x' hx' => ?_⟩
      rw [F.presheaf.germ_res_apply (homOfLE inf_le_left) x' hx']
      by_cases h : ∃ z' : Z, i z' = x'
      · simp only [g, dite_eq_left h]
        have key : ∀ (z' : Z) (hz' : i z' = x') (hzU : i z' ∈ U) (hm : x' ∈ V ⟨z', hzU⟩),
            F.presheaf.germ (V ⟨z, hx⟩) x' hx'.1 (f ⟨z, hx⟩) =
              F.presheaf.germ (V ⟨z', hzU⟩) x' hm (f ⟨z', hzU⟩) := by
          rintro z' rfl hzU hm
          apply Stacks.Topology.ambientStalkHom_injective i F z'
          exact (hfs ⟨z, hx⟩ z' hx'.1 hzU).trans (hfs ⟨z', hzU⟩ z' hm hzU).symm
        exact key _ h.choose_spec _ _
      · simp only [g, dite_eq_right h]
        exact hf _ x' hx'.1 h
    · refine ⟨⟨(U : Set X) \ range i, hU⟩, ⟨hx, hxZ⟩, fun _ h => h.1, 0, fun x' hx' => ?_⟩
      rw [map_zero]
      simp only [g, dite_eq_right (show ¬ ∃ z, i z = x' from hx'.2)]
  obtain ⟨t, ht⟩ := Sheaf.exists_section_of_germs F U g hg
  refine ⟨t, fun x hx hxZ => (ht x hx).trans (dite_eq_right hxZ), ?_⟩
  refine TopCat.Presheaf.section_ext _ _ _ _ fun z hz => ?_
  refine (Stacks.Topology.germ_unit_app i F U z hz t).trans ?_
  have h : ∃ z', i z' = i z := ⟨z, rfl⟩
  have key : ∀ (z' : Z) (hz' : i z' = i z) (hzU : i z' ∈ U) (hm : i z ∈ V ⟨z', hzU⟩),
      Stacks.Topology.ambientStalkHom i F z (F.presheaf.germ (V ⟨z', hzU⟩) (i z) hm (f ⟨z', hzU⟩)) =
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.germ _ z hz s :=
    fun z' hz' hzU hm => hfs ⟨z', hzU⟩ z hm hz
  rw [ht (i z) hz]
  simp only [g, dite_eq_left h]
  exact key _ h.choose_spec _ _

/-- A locally closed subspace: every open set of `Z` is `U ∩ Z` for an open set `U` of `X` in which it is
closed. -/
theorem exists_opens_map_eq (hi : IsInducing i) (hZ : IsLocallyClosed (range i)) (W : Opens Z) :
    ∃ U : Opens X, (Opens.map i).obj U = W ∧ IsOpen ((U : Set X) \ range i) := by
  obtain ⟨V, hV, hVW⟩ := hi.isOpen_iff.1 W.2
  obtain ⟨U, C, hU, hC, hUC⟩ := hZ
  refine ⟨⟨U ∩ V, hU.inter hV⟩, ?_, ?_⟩
  · ext z
    exact ⟨fun h => hVW.le h.2, fun h => ⟨(hUC.le (mem_range_self z)).1, hVW.ge h⟩⟩
  · have : (U ∩ V) \ range i = (U ∩ V) ∩ Cᶜ := by
      rw [hUC]; ext x; simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
    exact this ▸ (hU.inter hV).inter hC.isOpen_compl

variable (F)

/-- I.1.1: there is exactly one subsheaf `i^!(F)` of `i^*(F)` such that for every open set `U` of `X` in
which `U ∩ Z` is closed, the canonical map `Γ(U, F) → Γ(U ∩ Z, i^*F)` is a bijection from
`Γ_{U ∩ Z}(F|U)` to `Γ(U ∩ Z, i^!(F))`.

The subsheaf `S` is given by a subgroup `S W` of `Γ(W, i^*F)` for each open set `W` of `Z`, stable under
restriction and containing every section that is locally in `S`. -/
theorem existsUnique_supportedInverseImage (hi : IsEmbedding i) (hZ : IsLocallyClosed (range i)) :
    ∃! S : ∀ W : Opens Z,
      AddSubgroup (((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)),
      (∀ (W W' : Opens Z) (h : W' ≤ W), ∀ s ∈ S W,
        ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.map (homOfLE h).op s ∈ S W') ∧
      (∀ (W : Opens Z) (s : ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.obj (op W)),
        (∀ z ∈ W, ∃ (W' : Opens Z) (h : W' ≤ W), z ∈ W' ∧
          ((Sheaf.pullback AddCommGrpCat.{u} i).obj F).presheaf.map (homOfLE h).op s ∈ S W') →
        s ∈ S W) ∧
      ∀ U : Opens X, IsOpen ((U : Set X) \ range i) →
        BijOn (toInverseImage i F U) (sectionsSupportedOn i F U) (S ((Opens.map i).obj U)) := by
  refine ⟨supportedInverseImage i F hZ, ⟨fun W W' h s hs => map_mem_supportedInverseImage h hs,
    fun W s hs => mem_supportedInverseImage_of_local hi.isInducing hs,
    fun U hU => bijOn_toInverseImage hZ U hU⟩, ?_⟩
  rintro S ⟨-, -, hS⟩
  funext W
  obtain ⟨U, rfl, hU⟩ := exists_opens_map_eq hi.isInducing hZ W
  exact SetLike.coe_injective ((hS U hU).image_eq.symm.trans (bijOn_toInverseImage hZ U hU).image_eq)

end SGA.SGA2.ExposeI
