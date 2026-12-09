/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.ConditionEExactSequences
import SGA.Foundations.GroupScheme.LieGood
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-!
# SGA 3, Exposé II, 5.2.1 (iv), (v): good modules and good groups in exact sequences

* `isGoodModule_left`, `isGoodModule_middle`, `isGoodModule_right`: **5.2.1 (iv)**, let
  `0 → F' → F → F'' → 0` be an exact sequence of `O`-modules (`IsShortExactPointwise`, exact on
  every object). If two of `F'`, `F`, `F''` are good, so is the third.
* `isGoodGroup_left`, `isGoodGroup_middle`, `isGoodGroup_right`: **5.2.1 (v)**, the same for an
  exact sequence `1 → G' → G → G'' → 1` of group functors and good groups.

A good module satisfies (E) and the map `z ↦ t z` from `F(T)` to the elements of `F(I(T))` that
vanish on `T` is bijective (`IsDualSplit`). For (E), a module is a commutative group functor
(`addGroupFunctor`), and 5.2.1 (iii) applies. The second condition is SGA's diagram: the maps
`z ↦ t z` form a morphism of short exact sequences, and two out of three of them are bijective.
(v) follows from (iii) and (iv), since `0 → Lie(G') → Lie(G) → Lie(G'') → 0` is exact (5.2.1 (i),
`isShortExactPointwise_lieModuleHom`).
-/

universe s t' w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]

section Modules

variable {F' F F'' : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)}

variable (i : F' ⟶ F) (p : F ⟶ F'') in
/-- A short exact sequence `0 → F' → F → F'' → 0` of `O`-modules: exact on every object. -/
structure IsShortExactPointwise : Prop where
  injective : ∀ U, Function.Injective (i.app U).hom
  exact : ∀ U, Function.Exact (i.app U).hom (p.app U).hom
  surjective : ∀ U, Function.Surjective (p.app U).hom

omit [SquareZero O] in
/-- A morphism of modules commutes with restriction. -/
lemma app_mres (i : F' ⟶ F) {T T' : C} (f : T' ⟶ T) (x : F'.obj (op T)) :
    (i.app (op T')).hom (mres O F' f x) = mres O F f ((i.app (op T)).hom x) :=
  PresheafOfModules.naturality_apply i f.op x

/-- A morphism of modules commutes with `z ↦ t z`. -/
lemma app_tsmul (i : F' ⟶ F) {T : C} (z : F'.obj (op T)) :
    (i.app (op (dual O T))).hom (t O T • mres O F' (ρ O T (O.obj (op T))) z) =
      t O T • mres O F (ρ O T (O.obj (op T))) ((i.app (op T)).hom z) := by
  rw [map_smul, app_mres]

variable {i : F' ⟶ F} {p : F ⟶ F''}

/-- II 5.2.1 (iv), the second condition of a good module: if `F'` and `F''` satisfy it, so does
`F`. -/
theorem isDualSplit_middle (h : IsShortExactPointwise i p) [IsDualSplit O F'] [IsDualSplit O F''] :
    IsDualSplit O F where
  eq_zero {T z} hz := by
    have h1 : (p.app (op T)).hom z = 0 :=
      IsDualSplit.eq_zero (O := O) (F := F'') (by rw [← app_tsmul, hz, map_zero])
    obtain ⟨z', rfl⟩ := (h.exact (op T) z).mp h1
    have h2 : t O T • mres O F' (ρ O T (O.obj (op T))) z' = 0 :=
      h.injective _ (by rw [app_tsmul, hz, map_zero])
    rw [IsDualSplit.eq_zero (O := O) h2, map_zero]
  exists_eq {T} y hy := by
    obtain ⟨z'', hz''⟩ := IsDualSplit.exists_eq (O := O) (F := F'') ((p.app _).hom y)
      (by rw [← app_mres, hy, map_zero])
    obtain ⟨z, rfl⟩ := h.surjective _ z''
    have h1 : (p.app _).hom (y - t O T • mres O F (ρ O T (O.obj (op T))) z) = 0 := by
      rw [map_sub, app_tsmul, hz'', sub_self]
    obtain ⟨y', hy'⟩ := (h.exact _ _).mp h1
    have h2 : mres O F' (zero O T (O.obj (op T))) y' = 0 := h.injective _ (by
      rw [app_mres, hy', map_sub, hy, mres_smul, res_zero_t, zero_smul, sub_zero, map_zero])
    obtain ⟨z', hz'⟩ := IsDualSplit.exists_eq (O := O) (F := F') y' h2
    refine ⟨z + (i.app _).hom z', ?_⟩
    rw [map_add, smul_add, ← app_tsmul, hz', hy', add_sub_cancel]

/-- II 5.2.1 (iv), the second condition: if `F` and `F''` satisfy it, so does `F'`. -/
theorem isDualSplit_left (h : IsShortExactPointwise i p) [IsDualSplit O F] [IsDualSplit O F''] :
    IsDualSplit O F' where
  eq_zero {T z'} hz := by
    have : (i.app (op T)).hom z' = 0 :=
      IsDualSplit.eq_zero (O := O) (F := F) (by rw [← app_tsmul, hz, map_zero])
    exact h.injective _ (by rw [this, map_zero])
  exists_eq {T} y' hy' := by
    obtain ⟨z, hz⟩ := IsDualSplit.exists_eq (O := O) (F := F) ((i.app _).hom y')
      (by rw [← app_mres, hy', map_zero])
    have h1 : (p.app (op T)).hom z = 0 := IsDualSplit.eq_zero (O := O) (F := F'') (by
      rw [← app_tsmul, hz]
      exact (h.exact _ _).mpr ⟨y', rfl⟩)
    obtain ⟨z', rfl⟩ := (h.exact _ z).mp h1
    exact ⟨z', h.injective _ (by rw [app_tsmul, hz])⟩

/-- II 5.2.1 (iv), the second condition: if `F'` and `F` satisfy it, so does `F''`. -/
theorem isDualSplit_right (h : IsShortExactPointwise i p) [IsDualSplit O F'] [IsDualSplit O F] :
    IsDualSplit O F'' where
  eq_zero {T z''} hz := by
    obtain ⟨z, rfl⟩ := h.surjective _ z''
    have h1 : (p.app _).hom (t O T • mres O F (ρ O T (O.obj (op T))) z) = 0 := by
      rw [app_tsmul, hz]
    obtain ⟨y', hy'⟩ := (h.exact _ _).mp h1
    have h2 : mres O F' (zero O T (O.obj (op T))) y' = 0 := h.injective _ (by
      rw [app_mres, hy', mres_smul, res_zero_t, zero_smul, map_zero])
    obtain ⟨z', hz'⟩ := IsDualSplit.exists_eq (O := O) (F := F') y' h2
    have h3 : z = (i.app _).hom z' :=
      IsDualSplit.eq_of_smul_eq O (by rw [← app_tsmul, hz', hy'])
    rw [h3]
    exact (h.exact _ _).mpr ⟨z', rfl⟩
  exists_eq {T} y'' hy'' := by
    obtain ⟨y, rfl⟩ := h.surjective _ y''
    have h1 : (p.app (op T)).hom (mres O F (zero O T (O.obj (op T))) y) = 0 := by
      rw [app_mres, hy'']
    obtain ⟨x', hx'⟩ := (h.exact _ _).mp h1
    obtain ⟨z, hz⟩ := IsDualSplit.exists_eq (O := O) (F := F)
      (y - mres O F (ρ O T (O.obj (op T))) ((i.app _).hom x')) (by
        rw [map_sub, ← mres_comp, zero_ρ, mres_id, hx', sub_self])
    refine ⟨(p.app _).hom z, ?_⟩
    rw [← app_tsmul, hz, map_sub, app_mres, (h.exact _ _).mpr ⟨x', rfl⟩, map_zero, sub_zero]

variable (F) in
/-- The additive group of an `O`-module, as a functor to groups. -/
noncomputable abbrev addGroupFunctor : Cᵒᵖ ⥤ GrpCat.{t'} :=
  F.presheaf ⋙ AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat

variable (F) in
/-- The points of `addGroupFunctor F` are those of `F`. -/
noncomputable def addGroupFunctorIso :
    PresheafOfModules.typeFunctor O F ≅ addGroupFunctor F ⋙ forget GrpCat :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso Multiplicative.ofAdd) (fun _ ↦ rfl)

/-- The morphisms of group functors of a morphism of modules. -/
noncomputable abbrev addGroupFunctorMap
    {F₁ F₂ : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)} (f : F₁ ⟶ F₂) :
    addGroupFunctor F₁ ⟶ addGroupFunctor F₂ :=
  Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map f) _

omit [SquareZero O] in
/-- A short exact sequence of modules is an exact sequence of group functors. -/
lemma IsShortExactPointwise.isPointwiseExact (h : IsShortExactPointwise i p) :
    IsPointwiseExact (addGroupFunctorMap i) (addGroupFunctorMap p) where
  injective U := h.injective U
  exact U g := h.exact U g
  surjective U := h.surjective U

/-- II 5.2.1 (iv), condition (E): if `F` and `F''` satisfy (E), so does `F'`. -/
theorem conditionE_left_of_modules (h : IsShortExactPointwise i p)
    (hF : ConditionE O (PresheafOfModules.typeFunctor O F))
    (hF'' : ConditionE O (PresheafOfModules.typeFunctor O F'')) :
    ConditionE O (PresheafOfModules.typeFunctor O F') :=
  haveI := conditionE_left (addGroupFunctorMap i) (addGroupFunctorMap p) h.isPointwiseExact
    (ConditionE.of_iso (O := O) (addGroupFunctorIso F))
    (ConditionE.of_iso (O := O) (addGroupFunctorIso F''))
  ConditionE.of_iso (O := O) (addGroupFunctorIso F').symm

/-- II 5.2.1 (iv), condition (E): if `F'` and `F''` satisfy (E), so does `F`. -/
theorem conditionE_middle_of_modules (h : IsShortExactPointwise i p)
    (hF' : ConditionE O (PresheafOfModules.typeFunctor O F'))
    (hF'' : ConditionE O (PresheafOfModules.typeFunctor O F'')) :
    ConditionE O (PresheafOfModules.typeFunctor O F) :=
  haveI := conditionE_middle (addGroupFunctorMap i) (addGroupFunctorMap p) h.isPointwiseExact
    (ConditionE.of_iso (O := O) (addGroupFunctorIso F'))
    (ConditionE.of_iso (O := O) (addGroupFunctorIso F''))
  ConditionE.of_iso (O := O) (addGroupFunctorIso F).symm

/-- II 5.2.1 (iv), condition (E): if `F'` and `F` satisfy (E), so does `F''`. -/
theorem conditionE_right_of_modules (h : IsShortExactPointwise i p)
    (hF' : ConditionE O (PresheafOfModules.typeFunctor O F'))
    (hF : ConditionE O (PresheafOfModules.typeFunctor O F)) :
    ConditionE O (PresheafOfModules.typeFunctor O F'') :=
  haveI := conditionE_right (addGroupFunctorMap i) (addGroupFunctorMap p) h.isPointwiseExact
    (ConditionE.of_iso (O := O) (addGroupFunctorIso F'))
    (ConditionE.of_iso (O := O) (addGroupFunctorIso F))
  ConditionE.of_iso (O := O) (addGroupFunctorIso F'').symm

/-- **II 5.2.1 (iv)**: let `0 → F' → F → F'' → 0` be an exact sequence of `O`-modules. If `F` and
`F''` are good, so is `F'`. -/
theorem isGoodModule_left (h : IsShortExactPointwise i p) (hF : IsGoodModule O F)
    (hF'' : IsGoodModule O F'') : IsGoodModule O F' :=
  haveI := hF.isDualSplit
  haveI := hF''.isDualSplit
  ⟨conditionE_left_of_modules h hF.conditionE hF''.conditionE, isDualSplit_left h⟩

/-- **II 5.2.1 (iv)**: if `F'` and `F''` are good, so is `F`. -/
theorem isGoodModule_middle (h : IsShortExactPointwise i p) (hF' : IsGoodModule O F')
    (hF'' : IsGoodModule O F'') : IsGoodModule O F :=
  haveI := hF'.isDualSplit
  haveI := hF''.isDualSplit
  ⟨conditionE_middle_of_modules h hF'.conditionE hF''.conditionE, isDualSplit_middle h⟩

/-- **II 5.2.1 (iv)**: if `F'` and `F` are good, so is `F''`. -/
theorem isGoodModule_right (h : IsShortExactPointwise i p) (hF' : IsGoodModule O F')
    (hF : IsGoodModule O F) : IsGoodModule O F'' :=
  haveI := hF'.isDualSplit
  haveI := hF.isDualSplit
  ⟨conditionE_right_of_modules h hF'.conditionE hF.conditionE, isDualSplit_right h⟩

end Modules

section Groups

variable {G' G G'' : Cᵒᵖ ⥤ GrpCat.{s}}

/-- The morphism of `O`-modules `Lie(G') → Lie(G)` defined by `G' ⟶ G`. -/
noncomputable def lieModuleHom [ConditionE O (G' ⋙ forget GrpCat)]
    [ConditionE O (G ⋙ forget GrpCat)] (φ : G' ⟶ G) : lieModule O G' ⟶ lieModule O G :=
  PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (Lie.mapHom (O := O) (T := U.unop) (M := O.obj (op U.unop)) φ)
      naturality {U V} f := by
        ext x
        exact Lie.ext (app_gres φ (dualMap O f.unop) x.val) }
    (fun U r m ↦ (Lie.mapHomₗ (O := O) (T := U.unop) (M := O.obj (op U.unop)) φ).map_smul r m)

/-- II 5.2.1 (i): for groups with (E), an exact sequence `1 → G' → G → G'' → 1` gives an exact
sequence `0 → Lie(G') → Lie(G) → Lie(G'') → 0` of `O`-modules. -/
lemma isShortExactPointwise_lieModuleHom [ConditionE O (G' ⋙ forget GrpCat)]
    [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (G'' ⋙ forget GrpCat)] {i : G' ⟶ G}
    {p : G ⟶ G''} (h : IsPointwiseExact i p) :
    IsShortExactPointwise (lieModuleHom (O := O) i) (lieModuleHom p) where
  injective _ := Lie.mapHom_injective i h.injective
  exact _ := exact_mapHom h
  surjective _ := lie_surjective p h.surjective

variable {i : G' ⟶ G} {p : G ⟶ G''}

/-- **II 5.2.1 (v)**: let `1 → G' → G → G'' → 1` be exact. If `G` and `G''` are good, so is `G'`. -/
theorem isGoodGroup_left (h : IsPointwiseExact i p) (hG : IsGoodGroup O G)
    (hG'' : IsGoodGroup O G'') : IsGoodGroup O G' :=
  haveI := hG.conditionE
  haveI := hG''.conditionE
  haveI : ConditionE O (G' ⋙ forget GrpCat) := conditionE_left i p h hG.conditionE hG''.conditionE
  ⟨inferInstance, isGoodModule_left (isShortExactPointwise_lieModuleHom h) hG.isGoodModule
    hG''.isGoodModule⟩

/-- **II 5.2.1 (v)**: if `G'` and `G''` are good, so is `G`. -/
theorem isGoodGroup_middle (h : IsPointwiseExact i p) (hG' : IsGoodGroup O G')
    (hG'' : IsGoodGroup O G'') : IsGoodGroup O G :=
  haveI := hG'.conditionE
  haveI := hG''.conditionE
  haveI : ConditionE O (G ⋙ forget GrpCat) := conditionE_middle i p h hG'.conditionE hG''.conditionE
  ⟨inferInstance, isGoodModule_middle (isShortExactPointwise_lieModuleHom h) hG'.isGoodModule
    hG''.isGoodModule⟩

/-- **II 5.2.1 (v)**: if `G'` and `G` are good, so is `G''`. -/
theorem isGoodGroup_right (h : IsPointwiseExact i p) (hG' : IsGoodGroup O G')
    (hG : IsGoodGroup O G) : IsGoodGroup O G'' :=
  haveI := hG'.conditionE
  haveI := hG.conditionE
  haveI : ConditionE O (G'' ⋙ forget GrpCat) := conditionE_right i p h hG'.conditionE hG.conditionE
  ⟨inferInstance, isGoodModule_right (isShortExactPointwise_lieModuleHom h) hG'.isGoodModule
    hG.isGoodModule⟩

end Groups

end SGA.SGA3.ExposeII
