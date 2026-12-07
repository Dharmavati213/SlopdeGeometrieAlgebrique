/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KunnethConstantCoverings
import SGA.SGA1.ExposeXIII.KunnethTower
import SGA.SGA1.ExposeXIII.KunnethCurveInvariance
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import SGA.Foundations.NormalizationFinite
import SGA.Foundations.Picard.IntegralSubscheme

/-!
# SGA 1, Exposé XIII, 4.6: the Künneth formula in characteristic `0`

Let `k` be an algebraically closed field of characteristic `0`. The formula `π₁(X × Y) = π₁(X) × π₁(Y)` was known for `X` and `Y` normal and of finite type
(`bijective_map_prod_of_isNormalScheme_of_isNormalScheme`). Here `X` and `Y` need not be normal, and no resolution of singularities is used.

* `exists_isConstantAfter_of_family`: descent. If the covering `E` of `X × Y` becomes constant along `Y` over the members of a family `X_i ⟶ X` whose sum is
  universally submersive, it becomes constant along `Y` over `X`.
* `exists_normal_family`: a scheme of finite type over a perfect field has a finite covering by normal connected schemes.
* `bijective_map_prod_of_locallyOfFiniteType`: XIII 4.6 for `X` and `Y` of finite type.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (finiteEtaleHom)

section Points

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A nonempty scheme which is locally of finite type over an algebraically closed field has a rational point. -/
lemma exists_rationalPoint_of_locallyOfFiniteType {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [Nonempty X] :
    ∃ x : Spec (.of k) ⟶ X, x ≫ s = 𝟙 _ := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  let W : X.Opens := U
  let j : (W : Scheme.{u}) ⟶ X := W.ι
  have hc : CompactSpace ↥(W : Scheme.{u}) := isCompact_iff_compactSpace.1 (IsAffineOpen.isCompact hU)
  have hne : Nonempty ↥(W : Scheme.{u}) := ⟨⟨x₀, hxU⟩⟩
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := ↥(W : Scheme.{u}))).exists_closed_singleton Set.univ_nonempty
  refine ⟨pointOfClosedPoint (j ≫ s) x hx ≫ j, ?_⟩
  rw [Category.assoc]
  exact pointOfClosedPoint_comp _ _ _

end Points

section Common

variable {Y : Scheme.{u}} [ConnectedSpace Y]

/-- A finite family of nonempty étale coverings of a connected scheme is dominated by one connected covering. -/
lemma exists_dominating_covering {I : Type*} [Finite I] (V : I → FEt Y) [∀ i, Nonempty (V i).left] :
    ∃ (W : FEt Y) (_ : ConnectedSpace W.left), ∀ i, Nonempty (W ⟶ V i) := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let y := ExposeX.geometricPoint Y y₀
  let F := ExposeV.FEt.fiber (AlgebraicClosure (Y.residueField y₀)) y
  have hne (i : I) : Nonempty (F.obj (V i)) := (not_initial_iff_fiber_nonempty _ _).mp
    ((ExposeV.FEt.nonempty_left_iff_not_isInitial _).mp inferInstance)
  let v' (i : I) : F.obj (V i) := (hne i).some
  let N : Subgroup (Aut F) := ⨅ i, MulAction.stabilizer (Aut F) (v' i)
  have hN : IsOpen (N : Set (Aut F)) := by
    simp only [N, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ stabilizer_isOpen (Aut F) (v' i)
  obtain ⟨W, w, hW, hw⟩ := exists_isConnected_stabilizer_eq F ⟨N, hN⟩
  refine ⟨W, ExposeV.FEt.connectedSpace_of_isConnected W, fun i ↦ ?_⟩
  have hw' : MulAction.stabilizer (Aut F) w = N := hw
  obtain ⟨φ, -⟩ := exists_hom_of_stabilizer_le F w (v' i) (hw' ▸ iInf_le _ i)
  exact ⟨φ⟩

end Common

section Descent

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))

/-- The map `X' × Y ⟶ X × Y` given by `p : X' ⟶ X`. -/
noncomputable abbrev prodMapLeft {X' : Scheme.{u}} (p : X' ⟶ X) : pullback (p ≫ sX) sY ⟶ pullback sX sY :=
  pullback.lift (pullback.fst _ _ ≫ p) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])

omit [IsAlgClosed k] in
lemma isPullback_prodMapLeft {X' : Scheme.{u}} (p : X' ⟶ X) :
    IsPullback (prodMapLeft sX sY p) (pullback.fst (p ≫ sX) sY) (pullback.fst sX sY) p := by
  refine IsPullback.of_right (h₁₂ := pullback.snd sX sY) (v₁₃ := sY) (h₂₂ := sX) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback sX sY).flip
  rw [pullback.lift_snd]
  exact (IsPullback.of_hasPullback (p ≫ sX) sY).flip

omit [IsAlgClosed k] in
/-- One member of a family: a covering which becomes constant over `X'` has a retraction over `X'`. -/
lemma exists_isRetractionOver_of_isConstantAfter {Y' X' E : Scheme.{u}} (b : Y' ⟶ Y) (p : X' ⟶ X)
    {e : E ⟶ pullback sX sY} (h : IsConstantAfter (p ≫ sX) sY (pullback.snd e (prodMapLeft sX sY p)) b) {ι : X ⟶ pullback sX (b ≫ sY)}
    (hι : ι ≫ pullback.fst sX (b ≫ sY) = 𝟙 X) :
    ∃ (W : Scheme.{u}) (w₁ : W ⟶ pullback e (prodMap sX sY b)) (w₂ : W ⟶ X') (r : W ⟶ pullback (pullback.snd e (prodMap sX sY b)) ι),
      IsPullback w₁ w₂ (pullback.snd e (prodMap sX sY b) ≫ pullback.fst sX (b ≫ sY)) p ∧
        IsRetractionOver (pullback.snd e (prodMap sX sY b)) ι p w₁ w₂ r := by
  obtain ⟨A, E'', ε, e'', ρ, h₁, h₂⟩ := h
  let m := prodMap sX sY b
  let e' : pullback e m ⟶ pullback sX (b ≫ sY) := pullback.snd e m
  let κ : pullback (p ≫ sX) (b ≫ sY) ⟶ pullback sX (b ≫ sY) := prodMapLeft sX (b ≫ sY) p
  have hκ₁ : κ ≫ pullback.fst sX (b ≫ sY) = pullback.fst (p ≫ sX) (b ≫ sY) ≫ p := pullback.lift_fst _ _ _
  have hκ₂ : κ ≫ pullback.snd sX (b ≫ sY) = pullback.snd (p ≫ sX) (b ≫ sY) := pullback.lift_snd _ _ _
  have hκm : prodMap (p ≫ sX) sY b ≫ prodMapLeft sX sY p = κ ≫ m := by
    refine pullback.hom_ext ?_ ?_
    · simp only [m, κ, prodMap, prodMapLeft, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [m, κ, prodMap, prodMapLeft, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hbig : IsPullback (ε ≫ pullback.fst e (prodMapLeft sX sY p)) e'' e (κ ≫ m) := by
    rw [← hκm]
    exact h₁.paste_horiz (IsPullback.of_hasPullback e (prodMapLeft sX sY p))
  let w₁ : E'' ⟶ pullback e m := pullback.lift (ε ≫ pullback.fst e (prodMapLeft sX sY p)) (e'' ≫ κ) (by rw [hbig.w, Category.assoc])
  have hw₁ : w₁ ≫ pullback.fst e m = ε ≫ pullback.fst e (prodMapLeft sX sY p) := pullback.lift_fst _ _ _
  have hw₁' : w₁ ≫ e' = e'' ≫ κ := pullback.lift_snd _ _ _
  have hsq₁ : IsPullback w₁ e'' e' κ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst e m) (v₁₃ := e) (h₂₂ := m) ?_ hw₁' (IsPullback.of_hasPullback e m)
    rwa [hw₁]
  have hsq₂ : IsPullback κ (pullback.fst (p ≫ sX) (b ≫ sY)) (pullback.fst sX (b ≫ sY)) p := isPullback_prodMapLeft sX (b ≫ sY) p
  obtain ⟨r, hr⟩ := exists_isRetractionOver_of_isPullback (e := e') (w₁ := w₁) (w₂ := e'' ≫ pullback.fst (p ≫ sX) (b ≫ sY)) hι hsq₂ hw₁' rfl h₂
  exact ⟨E'', w₁, e'' ≫ pullback.fst (p ≫ sX) (b ≫ sY), r, hsq₁.paste_vert hsq₂, hr⟩

/-- The main step of `exists_isConstantAfter_of_family`, for one covering `b : Z ⟶ Y`. -/
lemma isConstantAfter_of_family {Z : Scheme.{u}} [ConnectedSpace Z] (b : Z ⟶ Y) [LocallyOfFiniteType (b ≫ sY)] {I : Type u} {Xi : I → Scheme.{u}}
    (p : ∀ i, Xi i ⟶ X) [ExposeIX.UniversallySubmersive (Sigma.desc p)] {E : Scheme.{u}} {e : E ⟶ pullback sX sY} (he : finiteEtaleHom e)
    (h : ∀ i, IsConstantAfter (p i ≫ sX) sY (pullback.snd e (prodMapLeft sX sY (p i))) b) : IsConstantAfter sX sY e b := by
  obtain ⟨y, hy⟩ := exists_rationalPoint_of_locallyOfFiniteType (b ≫ sY)
  let m := prodMap sX sY b
  let q : pullback sX (b ≫ sY) ⟶ X := pullback.fst sX (b ≫ sY)
  have hbc : GeometricallyConnected (b ≫ sY) := geometricallyConnected_of_isAlgClosed (b ≫ sY)
  have hq : GeometricallyConnected q := inferInstance
  let ι : X ⟶ pullback sX (b ≫ sY) := pullback.lift (𝟙 X) (sX ≫ y) (by rw [Category.assoc, hy, Category.id_comp, Category.comp_id])
  have hι : ι ≫ q = 𝟙 X := pullback.lift_fst _ _ _
  let e' : pullback e m ⟶ pullback sX (b ≫ sY) := pullback.snd e m
  have he' : finiteEtaleHom e' := MorphismProperty.pullback_snd _ _ he
  have he'₁ : IsFinite e' := he'.1
  have he'₂ : Etale e' := he'.2
  choose T w₁ w₂ r hT hr using fun i ↦ exists_isRetractionOver_of_isConstantAfter sX sY b (p i) (h i) hι
  obtain ⟨r₀, hr₀⟩ := exists_isRetractionOver_of_family hι p hT hr
  have hsq := isPullback_of_isRetractionOver hι hr₀
  let A : FEt X := MorphismProperty.Over.mk ⊤ (pullback.snd e' ι) (MorphismProperty.pullback_snd _ _ he')
  exact ⟨A, pullback e m, pullback.fst e m, e', r₀, IsPullback.of_hasPullback _ _, hsq⟩

/-- **Descent**: let `Y` be connected and locally of finite type over `k`, and `X_i ⟶ X` a finite family of morphisms whose sum is universally submersive. If the
covering `E` of `X × Y` becomes constant along `Y` over each `X_i` (after a covering of `Y`), it becomes constant along `Y` over `X`. -/
theorem exists_isConstantAfter_of_family [ConnectedSpace Y] [LocallyOfFiniteType sY] {I : Type u} [Finite I] {Xi : I → Scheme.{u}} (p : ∀ i, Xi i ⟶ X)
    [ExposeIX.UniversallySubmersive (Sigma.desc p)] {E : Scheme.{u}} {e : E ⟶ pullback sX sY} (he : finiteEtaleHom e)
    (h : ∀ i, ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter (p i ≫ sX) sY (pullback.snd e (prodMapLeft sX sY (p i))) Y'.hom) :
    ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY e Y'.hom := by
  choose V hV hVc using h
  have hVne (i : I) : Nonempty (V i).left := (hV i).toNonempty
  obtain ⟨W, hW, hWV⟩ := exists_dominating_covering V
  have hW' : ConnectedSpace ↥((𝟭 Scheme.{u}).obj W.left) := hW
  have hWf : IsFinite W.hom := W.prop.1
  have hWt : LocallyOfFiniteType (W.hom ≫ sY) := MorphismProperty.comp_mem _ _ _ inferInstance ‹_›
  refine ⟨W, hW, isConstantAfter_of_family sX sY W.hom p he fun i ↦ ?_⟩
  obtain ⟨φ⟩ := hWV i
  have h₁ := (hVc i).comp φ.left
  have h₂ : φ.left ≫ (V i).hom = W.hom := MorphismProperty.Over.w φ
  rw [h₂] at h₁
  exact h₁

end Descent

end SGA.SGA1.ExposeXIII
