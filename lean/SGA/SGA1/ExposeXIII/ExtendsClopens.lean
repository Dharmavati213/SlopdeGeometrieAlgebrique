/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceExact

/-!
# Morphisms along which the open and closed subsets extend

Let `j : U ⟶ P` be a morphism such that, for every `V` étale over `P`, each open and closed subset of `U ×_P V` is the inverse image of exactly one open and closed
subset of `V` (`ExtendsClopens`). Then:

* `ExtendsClopens.nonempty_constantValue`: the direct image of a finite constant sheaf is constant, with the same value.
* `ExtendsClopens.isIso_etaleBaseChangeMap`: if this is also true after a change of base `P' ⟶ P`, the direct image of a finite constant sheaf commutes with this change.

This is the argument of XIII 3.1, step 1) 3 ("`j_* F` is the constant sheaf with value `C`, and the same holds after any change of base").
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleUnitApp etaleBaseChangeMap isInverseImageMap_unit IsInverseImageMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {P U : Scheme.{u}}

/-- For every `V` étale over `P`, each open and closed subset of `U ×_P V` is the inverse image of exactly one open and closed subset of `V`. -/
def ExtendsClopens (j : U ⟶ P) : Prop :=
  ∀ (V : P.Etale) (T : Set ((Scheme.Etale.pullback j).obj V).left), IsClopen T → ∃! Z : Set V.left, IsClopen Z ∧ pullback.fst V.hom j ⁻¹' Z = T

section Functions

variable {j : U ⟶ P} (H : ExtendsClopens j)

include H

/-- The locally constant functions with finitely many values extend too. -/
lemma ExtendsClopens.existsUnique_function (V : P.Etale) {E : Type*} [Finite E] (F : ((Scheme.Etale.pullback j).obj V).left → E) (hF : IsLocallyConstant F) :
    ∃! G : V.left → E, IsLocallyConstant G ∧ ∀ u, G (pullback.fst V.hom j u) = F u := by
  choose Z hZ hZu using fun e : E ↦ H V (F ⁻¹' {e}) ⟨hF.isClosed_fiber e, hF.isOpen_fiber e⟩
  have hdisj (e e' : E) (hne : e ≠ e') : Z e ∩ Z e' = ∅ := by
    obtain ⟨Y, -, hY⟩ := H V ∅ isClopen_empty
    refine (hY _ ⟨(hZ e).1.inter (hZ e').1, ?_⟩).trans (hY _ ⟨isClopen_empty, Set.preimage_empty⟩).symm
    rw [Set.preimage_inter, (hZ e).2, (hZ e').2]
    ext u
    refine ⟨fun ⟨h₁, h₂⟩ ↦ hne ?_, fun h ↦ h.elim⟩
    have h₁' : F u = e := h₁
    have h₂' : F u = e' := h₂
    rw [← h₁', h₂']
  have hcov : (⋃ e, Z e) = Set.univ := by
    obtain ⟨Y, -, hY⟩ := H V Set.univ isClopen_univ
    refine (hY _ ⟨isClopen_iUnion_of_finite fun e ↦ (hZ e).1, ?_⟩).trans (hY _ ⟨isClopen_univ, Set.preimage_univ⟩).symm
    rw [Set.preimage_iUnion]
    refine Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.2 ⟨F u, ?_⟩
    rw [(hZ _).2]
    rfl
  have hex (v : V.left) : ∃ e, v ∈ Z e := by
    have : v ∈ ⋃ e, Z e := by rw [hcov]; trivial
    exact Set.mem_iUnion.1 this
  choose G hG using hex
  have hGe (v : V.left) (e : E) (hv : v ∈ Z e) : G v = e := by
    by_contra hne
    have h₁ : v ∈ Z (G v) ∩ Z e := ⟨hG v, hv⟩
    rw [hdisj _ _ hne] at h₁
    exact h₁
  refine ⟨G, ⟨?_, fun u ↦ ?_⟩, fun G' hG' ↦ funext fun v ↦ ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    exact fun v ↦ ⟨Z (G v), (hZ _).1.2, hG v, fun w hw ↦ hGe w _ hw⟩
  · refine hGe _ _ ?_
    have h₁ : u ∈ pullback.fst V.hom j ⁻¹' Z (F u) := by rw [(hZ _).2]; rfl
    exact h₁
  · have h₁ : G' ⁻¹' {G' v} = Z (G' v) := by
      refine hZu _ _ ⟨⟨hG'.1.isClosed_fiber _, hG'.1.isOpen_fiber _⟩, ?_⟩
      ext u
      change G' (pullback.fst V.hom j u) = G' v ↔ F u = G' v
      rw [hG'.2]
    have h₂ : v ∈ Z (G' v) := by
      rw [← h₁]
      rfl
    exact (hGe v _ h₂).symm

/-- If `V` is not empty, then `U ×_P V` is not empty. -/
lemma ExtendsClopens.nonempty (V : P.Etale) (hV : Nonempty V.left) : Nonempty ((Scheme.Etale.pullback j).obj V).left := by
  by_contra hne
  have hE := not_nonempty_iff.1 hne
  obtain ⟨Y, -, hY⟩ := H V ∅ isClopen_empty
  have h₁ := hY _ ⟨isClopen_univ, Set.eq_empty_of_forall_notMem fun u _ ↦ hE.elim u⟩
  have h₂ := hY _ ⟨isClopen_empty, Set.preimage_empty⟩
  obtain ⟨v⟩ := hV
  have h₃ : v ∈ (∅ : Set V.left) := by
    rw [h₂, ← h₁]
    trivial
  exact h₃

end Functions

/-- The projections of the inverse image of a map of étale schemes. -/
lemma pullback_fst_map_left_apply {X X' : Scheme.{u}} (f : X' ⟶ X) {W₁ W₂ : X.Etale} (k : W₁ ⟶ W₂) (u : ((Scheme.Etale.pullback f).obj W₁).left) :
    pullback.fst W₂.hom f (((Scheme.Etale.pullback f).map k).left u) = k.left (pullback.fst W₁.hom f u) := by
  have h := Scheme.Etale.pullback_map_left_fst f k
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h u).trans (Scheme.Hom.comp_apply _ _ _))

section Restrict

variable {X : Scheme.{u}} {A : Sheaf X.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E)

omit κ in
/-- An open subset of an étale scheme is an étale scheme. -/
lemma exists_etale_of_isOpen {W : X.Etale} {O : Set W.left} (hO : IsOpen O) {w : W.left} (hw : w ∈ O) :
    ∃ (V : X.Etale) (a : V ⟶ W), w ∈ Set.range a.left ∧ ∀ v, a.left v ∈ O := by
  let O' : W.left.Opens := ⟨O, hO⟩
  have hW : Etale W.hom := W.prop
  exact ⟨Scheme.Etale.mk (O'.ι ≫ W.hom), MorphismProperty.Over.homMk O'.ι rfl, ⟨⟨w, hw⟩, rfl⟩, fun v : ↥(O' : Scheme.{u}) ↦ v.2⟩

/-- The values of the inverse image of a section of a constant sheaf. -/
lemma val_etaleUnitApp {X' : Scheme.{u}} (h : X' ⟶ X) (W : X.Etale) (x : A.obj.obj (op W)) (w : ((Scheme.Etale.pullback h).obj W).left) :
    (constantValuePullback κ h).val (etaleUnitApp h A W x) w = κ.val x (pullback.fst W.hom h w) := by
  obtain ⟨V, a, ⟨v, hv⟩, hx⟩ := κ.val_spec x (pullback.fst W.hom h w)
  obtain ⟨V', b, l, ⟨v', hv'⟩, hl⟩ := Scheme.exists_etale_lift_of_left_eq (𝟙 ((Scheme.Etale.pullback h).obj W)) a w v hv
  rw [Category.comp_id] at hl
  let e := κ.val x (pullback.fst W.hom h w)
  let κ' := constantValuePullback κ h
  have hunit : etaleUnitApp h A V (κ.γ V e) = κ'.γ ((Scheme.Etale.pullback h).obj V) e := by
    let j : V ⟶ Scheme.Etale.top X := (Scheme.Etale.isTerminalTop X).from V
    have hj : j.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
    have e₁ := (sheafUnitMap h A).app_map (V := (Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h) pullback.condition j
      (((Scheme.Etale.pullback h).obj V).hom ≫ h) (Category.comp_id _) (by rw [hj]; exact pullback.condition) (κ.γ _ e)
    rw [κ.map_γ] at e₁
    refine Eq.trans ?_ e₁
    exact (Scheme.SectionMap.ofFamily_app_fst _ _ V (κ.γ V e)).symm
  refine κ'.val_eq _ w b v' hv' ?_
  rw [← hl, op_comp, Functor.map_comp_apply, (isInverseImageMap_unit h A).naturality a x, hx, hunit]
  exact κ'.map_γ l e

/-- Sections of a constant sheaf with the value `e` everywhere. -/
lemma eq_γ_of_val_eq {W : X.Etale} {x : A.obj.obj (op W)} {e : E} (h : ∀ w, κ.val x w = e) : x = κ.γ W e :=
  κ.ext fun w ↦ (h w).trans (κ.val_γ e w).symm

end Restrict

/-- The direct image of a finite constant sheaf is constant, with the same value. -/
theorem ExtendsClopens.nonempty_constantValue {j : U ⟶ P} (H : ExtendsClopens j) {A : Sheaf U.smallEtaleTopology (Type u)} {E : Type u} [Finite E]
    (κ : ConstantValue A E) : Nonempty (ConstantValue ((etalePushforward j).obj A) E) := by
  refine ⟨{ γ := fun W e ↦ κ.γ ((Scheme.Etale.pullback j).obj W) e, map_γ := fun a e ↦ κ.map_γ ((Scheme.Etale.pullback j).map a) e, exists_local := ?_,
            γ_injective := fun W w ↦ ?_ }⟩
  · intro W x w
    let x' : A.obj.obj (op ((Scheme.Etale.pullback j).obj W)) := x
    obtain ⟨G, ⟨hG, hGF⟩, -⟩ := H.existsUnique_function W (κ.val x') (κ.isLocallyConstant_val x')
    obtain ⟨O, hO, hwO, hOG⟩ := (IsLocallyConstant.iff_exists_open _).1 hG w
    let O' : W.left.Opens := ⟨O, hO⟩
    have hW : Etale W.hom := W.prop
    let V : P.Etale := Scheme.Etale.mk (O'.ι ≫ W.hom)
    let a : V ⟶ W := MorphismProperty.Over.homMk O'.ι rfl
    refine ⟨V, a, G w, ⟨⟨w, hwO⟩, rfl⟩, ?_⟩
    change A.obj.map ((Scheme.Etale.pullback j).map a).op x' = _
    refine eq_γ_of_val_eq κ fun u ↦ ?_
    rw [κ.val_map, ← hGF]
    rw [pullback_fst_map_left_apply j a u]
    exact hOG _ (pullback.fst V.hom j u : ↥(O' : Scheme.{u})).2
  · obtain ⟨u⟩ := H.nonempty W ⟨w⟩
    exact κ.γ_injective _ u

section BaseChange

variable {j : U ⟶ P} {P' U' : Scheme.{u}} {g : P' ⟶ P} {h : U' ⟶ U} {j' : U' ⟶ P'} (w : h ≫ j = j' ≫ g)
  {A : Sheaf U.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E)

/-- The section over `U' ×_{P'} (P' ×_P W)` defined by a section over `U ×_P W`. -/
noncomputable def baseChangeSection (W : P.Etale) (x : A.obj.obj (op ((Scheme.Etale.pullback j).obj W))) :
    ((etalePullback h).obj A).obj.obj (op ((Scheme.Etale.pullback j').obj ((Scheme.Etale.pullback g).obj W))) :=
  ((etalePullback h).obj A).obj.map ((Scheme.Etale.baseChangeComparison w).app W).op (etaleUnitApp h A ((Scheme.Etale.pullback j).obj W) x)

/-- The values of such a section, if the values of `x` extend to a function `G` on `W`. -/
lemma val_baseChangeSection (W : P.Etale) (x : A.obj.obj (op ((Scheme.Etale.pullback j).obj W))) (G : W.left → E)
    (hG : ∀ u, G (pullback.fst W.hom j u) = κ.val x u) (u : ((Scheme.Etale.pullback j').obj ((Scheme.Etale.pullback g).obj W)).left) :
    (constantValuePullback κ h).val (baseChangeSection w W x) u =
      G (pullback.fst W.hom g (pullback.fst ((Scheme.Etale.pullback g).obj W).hom j' u)) := by
  have e₁ := (constantValuePullback κ h).val_map ((Scheme.Etale.baseChangeComparison w).app W) (etaleUnitApp h A ((Scheme.Etale.pullback j).obj W) x) u
  refine e₁.trans ?_
  refine (val_etaleUnitApp κ h ((Scheme.Etale.pullback j).obj W) x _).trans ?_
  rw [← hG]
  refine congrArg G ?_
  have e₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst' w W
  have e₃ : ((Scheme.Etale.baseChangeComparison w).app W).left = Scheme.Etale.baseChangeComparisonHom w W.hom := rfl
  rw [e₃]
  have e₄ := congr($e₂ u)
  simp only [Scheme.Hom.comp_apply] at e₄
  exact e₄

/-- The values after a restriction. -/
lemma val_map_baseChangeSection (W : P.Etale) (x : A.obj.obj (op ((Scheme.Etale.pullback j).obj W))) (G : W.left → E)
    (hG : ∀ u, G (pullback.fst W.hom j u) = κ.val x u) {W' : P'.Etale} (k : W' ⟶ (Scheme.Etale.pullback g).obj W)
    (u : ((Scheme.Etale.pullback j').obj W').left) :
    (constantValuePullback κ h).val (((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback j').map k).op (baseChangeSection w W x)) u =
      G ((k.left ≫ pullback.fst W.hom g) (pullback.fst W'.hom j' u)) := by
  refine ((constantValuePullback κ h).val_map ((Scheme.Etale.pullback j').map k) (baseChangeSection w W x) u).trans ?_
  refine (val_baseChangeSection w κ W x G hG _).trans (congrArg G ?_)
  refine (congrArg (pullback.fst W.hom g) (pullback_fst_map_left_apply j' k u)).trans ?_
  exact (Scheme.Hom.comp_apply _ _ _).symm

variable [Finite E]

include κ in
/-- The first half of the statement below: each section over `P'` comes, locally, from a section over `P`. -/
lemma ExtendsClopens.exists_local (H' : ExtendsClopens j') (W' : P'.Etale)
    (x' : ((etalePullback h).obj A).obj.obj (op ((Scheme.Etale.pullback j').obj W'))) (w' : W'.left) :
    ∃ (V : P'.Etale) (a : V ⟶ W') (W : P.Etale) (k : V ⟶ (Scheme.Etale.pullback g).obj W) (x : A.obj.obj (op ((Scheme.Etale.pullback j).obj W))),
      w' ∈ Set.range a.left ∧ ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback j').map a).op x' =
        ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback j').map k).op (baseChangeSection w W x) := by
  let κ' := constantValuePullback κ h
  obtain ⟨G, ⟨hG, hGF⟩, -⟩ := H'.existsUnique_function W' (κ'.val x') (κ'.isLocallyConstant_val x')
  obtain ⟨O, hO, hwO, hOG⟩ := (IsLocallyConstant.iff_exists_open _).1 hG w'
  obtain ⟨V, a, hw', ha⟩ := exists_etale_of_isOpen (X := P') hO hwO
  obtain ⟨e, he⟩ : ∃ e, e = G w' := ⟨_, rfl⟩
  obtain ⟨W, k⟩ : ∃ W : P.Etale, Nonempty (V ⟶ (Scheme.Etale.pullback g).obj W) := ⟨Scheme.Etale.top P, ⟨Scheme.ConstantGroup.toPullbackTop g V⟩⟩
  obtain ⟨k⟩ := k
  have hγ (u : ((Scheme.Etale.pullback j).obj W).left) : e = κ.val (κ.γ ((Scheme.Etale.pullback j).obj W) e) u := (κ.val_γ e u).symm
  refine ⟨V, a, W, k, κ.γ _ e, hw', κ'.ext fun u ↦ ?_⟩
  have e₁ := κ'.val_map ((Scheme.Etale.pullback j').map a) x' u
  have e₂ : κ'.val x' (((Scheme.Etale.pullback j').map a).left u) = e := by
    rw [← hGF, he]
    refine (congrArg G (pullback_fst_map_left_apply j' a u)).trans ?_
    exact hOG _ (ha _)
  have e₃ := val_map_baseChangeSection w κ W (κ.γ _ e) (fun _ ↦ e) hγ k u
  exact (e₁.trans e₂).trans e₃.symm

include κ in
/-- If the open and closed subsets extend along `j : U ⟶ P`, and along its change of base by `P' ⟶ P`, the direct image of a finite constant sheaf along `j` commutes
with this change of base. -/
theorem ExtendsClopens.isIso_etaleBaseChangeMap (H : ExtendsClopens j) (H' : ExtendsClopens j') : IsIso ((etaleBaseChangeMap w).app A) := by
  let κ' := constantValuePullback κ h
  refine IsInverseImageMap.isIso_baseChangeMap w A ⟨IsInverseImageMap.baseChange_naturality w A, fun W' x' w' ↦ H'.exists_local w κ W' x' w',
    fun W x y W' k hxy w' ↦ ?_⟩
  let x₁ : A.obj.obj (op ((Scheme.Etale.pullback j).obj W)) := x
  let y₁ : A.obj.obj (op ((Scheme.Etale.pullback j).obj W)) := y
  obtain ⟨G, ⟨hG, hGF⟩, -⟩ := H.existsUnique_function W (κ.val x₁) (κ.isLocallyConstant_val x₁)
  obtain ⟨G', ⟨hG', hGF'⟩, -⟩ := H.existsUnique_function W (κ.val y₁) (κ.isLocallyConstant_val y₁)
  let c : W'.left ⟶ W.left := k.left ≫ pullback.fst W.hom g
  let X' := ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback j').map k).op (baseChangeSection w W x₁)
  have h₀ : X' = ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback j').map k).op (baseChangeSection w W y₁) := hxy
  have h₁ : (fun t ↦ G (c t)) = fun t ↦ G' (c t) := by
    obtain ⟨_, -, huniq⟩ := H'.existsUnique_function W' (κ'.val X') (κ'.isLocallyConstant_val _)
    refine (huniq _ ⟨hG.comp_continuous c.continuous, fun u ↦ (val_map_baseChangeSection w κ W x₁ G hGF k u).symm⟩).trans
      (huniq _ ⟨hG'.comp_continuous c.continuous, fun u ↦ ?_⟩).symm
    rw [h₀]
    exact (val_map_baseChangeSection w κ W y₁ G' hGF' k u).symm
  let v₀ : W.left := c w'
  have h₂ : G v₀ = G' v₀ := congrFun h₁ w'
  obtain ⟨O, hO, hvO, hOG⟩ := (IsLocallyConstant.iff_exists_open _).1 hG v₀
  obtain ⟨O', hO', hvO', hOG'⟩ := (IsLocallyConstant.iff_exists_open _).1 hG' v₀
  obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := exists_etale_of_isOpen (X := P) (hO.inter hO') ⟨hvO, hvO'⟩
  refine ⟨V, a, v, hv.trans (Scheme.Hom.comp_apply _ _ _), ?_⟩
  change A.obj.map ((Scheme.Etale.pullback j).map a).op x₁ = A.obj.map ((Scheme.Etale.pullback j).map a).op y₁
  refine κ.ext fun u ↦ ?_
  have h₃ : pullback.fst W.hom j (((Scheme.Etale.pullback j).map a).left u) = a.left (pullback.fst V.hom j u) := pullback_fst_map_left_apply j a u
  rw [κ.val_map, κ.val_map, ← hGF, ← hGF', h₃, hOG _ (ha _).1, hOG' _ (ha _).2, h₂]

end BaseChange

end SGA.SGA1.ExposeXIII
