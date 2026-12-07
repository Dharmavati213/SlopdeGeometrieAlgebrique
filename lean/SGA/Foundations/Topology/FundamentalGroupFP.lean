/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.FinitelyPresentedGroup
import SGA.Foundations.Topology.FundamentalGroupFG
import SGA.Foundations.Topology.VanKampenPushout

/-!
# Fundamental groups of compact spaces are finitely presented

Let `X` be a compact, path-connected, locally path-connected and semilocally simply connected
space (with `X` R₁, e.g. Hausdorff). Then `π₁(X, x)` is finitely presented
(`FundamentalGroup.isFinitelyPresented_of_compactSpace`). `FundamentalGroupFG` proves that it is
finitely generated.

Proof. Cover `X` by finitely many open path-connected sets `W i` such that `W i ∪ W j` is relatively
simply connected whenever `W i` and `W j` meet. Let `N` be the group with a generator `g i j` for
every pair `(i, j)` and the relations `g i j * g j k = g i k` for all `(i, j, k)` such that
`W i ∩ W j ∩ W k` is nonempty (`NerveGroup`). It is finitely presented.

* For `y ∈ W i`, let `T i y : x ⟶ y` be a fixed path from `x` to a point of `W i`, followed by a
  path in `W i`. For `y ∈ W i ∩ W j` the loop `T j y · (T i y)⁻¹` does not depend on `y`, and these
  loops satisfy the relations. This gives `N → π₁(X, x)`.
* Choose an index `c y` with `y ∈ W (c y)` for every point `y`. A path from `y` to `z` in `W i` is
  sent to `g (c z) i * g i (c y)`. By the relations this does not depend on `i`, so by van Kampen's
  theorem it defines a functor from the fundamental groupoid to `N`.

The composite `π₁(X, x) → N → π₁(X, x)` is an inner automorphism (again by van Kampen). So
`π₁(X, x)` is a retract of the finitely presented group `N`, hence finitely presented
(`Group.IsFinitelyPresented.of_retract`).
-/

open Set Topology CategoryTheory

universe u

/-- A retract of a finitely presented group is finitely presented. -/
theorem Group.IsFinitelyPresented.of_retract {G H : Type*} [Group G] [Group H]
    [hG : Group.IsFinitelyPresented G] (r : G →* H) (s : H →* G) (hrs : ∀ h, r (s h) = h) :
    Group.IsFinitelyPresented H := by
  refine .of_surjective r (fun h ↦ ⟨s h, hrs h⟩) ?_
  have hfg : Group.FG G := by
    obtain ⟨n, φ, hφ, -⟩ := hG.out
    exact Group.fg_of_surjective hφ
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 hfg
  refine ⟨(fun g ↦ g⁻¹ * s (r g)) '' S, hfin.image _, ?_⟩
  set N := Subgroup.normalClosure ((fun g ↦ g⁻¹ * s (r g)) '' S)
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun g hg ↦ ?_
  · rintro _ ⟨g, -, rfl⟩
    change r (g⁻¹ * s (r g)) = 1
    rw [map_mul, hrs, map_inv, inv_mul_cancel]
  · -- in `G ⧸ N` every element `g` is equal to `s (r g)`
    have h : QuotientGroup.mk' N = ((QuotientGroup.mk' N).comp s).comp r := by
      refine MonoidHom.eq_of_eqOn_dense hS fun a ha ↦ ?_
      exact QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨a, ha, rfl⟩)
    rw [← QuotientGroup.eq_one_iff]
    have := DFunLike.congr_fun h g
    refine this.trans ?_
    change QuotientGroup.mk' N (s (r g)) = 1
    rw [show r g = 1 from hg, map_one, map_one]

namespace FundamentalGroup

open FundamentalGroupoid

variable {X : Type u} [TopologicalSpace X] {ι : Type u} (W : ι → Set X)

/-- The relations `g i j * g j k = g i k`, for `W i ∩ W j ∩ W k` nonempty. -/
def nerveRelations : Set (FreeGroup (ι × ι)) :=
  {r | ∃ i j k, (∃ y, y ∈ W i ∧ y ∈ W j ∧ y ∈ W k) ∧
    r = FreeGroup.of (i, j) * FreeGroup.of (j, k) * (FreeGroup.of (i, k))⁻¹}

/-- The group with generators `g i j` and relations `g i j * g j k = g i k` whenever
`W i ∩ W j ∩ W k` is nonempty. -/
abbrev NerveGroup : Type u := PresentedGroup (nerveRelations W)

omit [TopologicalSpace X] in
lemma finite_nerveRelations [Finite ι] : (nerveRelations W).Finite := by
  refine (Set.finite_range fun p : ι × ι × ι ↦ (FreeGroup.of (p.1, p.2.1) *
    FreeGroup.of (p.2.1, p.2.2) * (FreeGroup.of (p.1, p.2.2))⁻¹ : FreeGroup (ι × ι))).subset ?_
  rintro _ ⟨i, j, k, -, rfl⟩
  exact ⟨(i, j, k), rfl⟩

omit [TopologicalSpace X] in
lemma isFinitelyPresented_nerveGroup [Finite ι] : Group.IsFinitelyPresented (NerveGroup W) :=
  have := (finite_nerveRelations W).to_subtype
  inferInstance

namespace NerveGroup

variable {W}

/-- The generator `g i j`. -/
def edge (i j : ι) : NerveGroup W := PresentedGroup.of (i, j)

omit [TopologicalSpace X] in
lemma edge_mul_edge {i j k : ι} {y : X} (hi : y ∈ W i) (hj : y ∈ W j) (hk : y ∈ W k) :
    edge (W := W) i j * edge j k = edge i k := by
  rw [← mul_inv_eq_one]
  exact (PresentedGroup.one_of_mem (rels := nerveRelations W) ⟨i, j, k, ⟨y, hi, hj, hk⟩, rfl⟩)

omit [TopologicalSpace X] in
lemma edge_self {i : ι} {y : X} (hi : y ∈ W i) : edge (W := W) i i = 1 :=
  mul_eq_left.1 (edge_mul_edge (W := W) hi hi hi)

omit [TopologicalSpace X] in
lemma edge_mul_edge_symm {i j : ι} {y : X} (hi : y ∈ W i) (hj : y ∈ W j) :
    edge (W := W) i j * edge j i = 1 := by
  rw [edge_mul_edge hi hj hi, edge_self hi]

end NerveGroup

open NerveGroup

/-- The class of a path, as an arrow of the fundamental groupoid. -/
local notation "⌈" γ "⌉" => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)

section Functor

variable {W} (c : X → ι) (hc : ∀ y, y ∈ W (c y))

include hc in
/-- The functor from the fundamental groupoid of `W i` to the nerve group: a path from `y` to `z` is
sent to `g (c z) i * g i (c y)`. -/
def nerveLocalFunctor (i : ι) : FundamentalGroupoid (W i) ⥤ SingleObj (NerveGroup W) where
  obj _ := SingleObj.star _
  map {y z} _ := (edge (c z.as) i * edge i (c y.as) : NerveGroup W)
  map_id y := edge_mul_edge_symm (hc y.as) y.as.2
  map_comp {y z w} _ _ := by
    have h : (edge (c w.as) i * edge i (c y.as) : NerveGroup W) =
        (edge (c w.as) i * edge i (c z.as)) * (edge (c z.as) i * edge i (c y.as)) := by
      rw [mul_assoc, ← mul_assoc (edge i (c z.as)), edge_mul_edge_symm z.as.2 (hc z.as), one_mul]
    exact h

include hc in
/-- The functor from the fundamental groupoid of `X` to the nerve group. -/
theorem exists_nerveFunctor (hWo : ∀ i, IsOpen (W i)) :
    ∃ F : FundamentalGroupoid X ⥤ SingleObj (NerveGroup W), ∀ i {y z : X} (p : Path y z),
      range p ⊆ W i → (F.map ⌈p⌉ : NerveGroup W) = edge (c z) i * edge i (c y) := by
  obtain ⟨F, hF, -⟩ := existsUnique_functor_of_isOpen_cover hWo (fun y ↦ ⟨c y, hc y⟩)
    (nerveLocalFunctor c hc) fun i j y z p hi hj ↦ by
      change edge (c z) i * edge i (c y) = edge (c z) j * edge j (c y)
      have hy : y ∈ W i := hi ⟨0, p.source⟩
      have hy' : y ∈ W j := hj ⟨0, p.source⟩
      have hz : z ∈ W i := hi ⟨1, p.target⟩
      have hz' : z ∈ W j := hj ⟨1, p.target⟩
      rw [← edge_mul_edge (hc z) hz hz', ← edge_mul_edge hy' hy (hc y), mul_assoc,
        ← mul_assoc (edge i j), edge_mul_edge_symm hy hy', one_mul]
  exact ⟨F, fun i y z p h ↦ hF i p h⟩

end Functor

/-- **Finite presentation of `π₁` from a good finite cover.** Let `X` be path-connected and covered
by finitely many open path-connected sets `W i` such that `W i ∪ W j` is relatively simply
connected whenever `W i` and `W j` meet. Then `π₁(X, x)` is finitely presented. -/
theorem isFinitelyPresented_of_finite_cover [PathConnectedSpace X] [Finite ι]
    (hWo : ∀ i, IsOpen (W i)) (hWc : ∀ i, IsPathConnected (W i)) (hcov : ∀ y, ∃ i, y ∈ W i)
    (hrel : ∀ i j, (W i ∩ W j).Nonempty → IsRelSimplyConnected (W i ∪ W j)) (x : X) :
    Group.IsFinitelyPresented (FundamentalGroup X x) := by
  classical
  let w : ι → X := fun i ↦ (hWc i).nonempty.some
  have hw : ∀ i, w i ∈ W i := fun i ↦ (hWc i).nonempty.some_mem
  let a : ∀ i, mk x ⟶ mk (w i) := fun i ↦ ⌈(PathConnectedSpace.somePath _ _)⌉
  have hrel' : ∀ i, IsRelSimplyConnected (W i) := fun i ↦
    (hrel i i ⟨w i, hw i, hw i⟩).mono subset_union_left
  -- the standard arrows `x ⟶ y` for `y ∈ W i`: `a i` followed by a path in `W i`
  let ρ : ∀ i (y : X), y ∈ W i → Path (w i) y := fun i y hy ↦
    ((hWc i).joinedIn _ (hw i) _ hy).somePath
  have hρ : ∀ i y (hy : y ∈ W i), range (ρ i y hy) ⊆ W i := fun i y hy ↦
    range_subset_iff.mpr ((hWc i).joinedIn _ (hw i) _ hy).somePath_mem
  let T : ι → ∀ y : X, mk x ⟶ mk y := fun i y ↦
    if hy : y ∈ W i then a i ≫ ⌈ρ i y hy⌉ else ⌈PathConnectedSpace.somePath _ _⌉
  have hT i y (hy : y ∈ W i) : T i y = a i ≫ ⌈ρ i y hy⌉ := dite_eq_left hy
  -- a path in `W i` joins the standard arrows
  have hTσ i {y z : X} (σ : Path y z) (hσ : range σ ⊆ W i) : T i y ≫ ⌈σ⌉ = T i z := by
    have hy : y ∈ W i := hσ ⟨0, σ.source⟩
    have hz : z ∈ W i := hσ ⟨1, σ.target⟩
    rw [hT i y hy, hT i z hz, Category.assoc, ← fromPath_mk_trans]
    congr 2
    refine (hrel' i).mk_eq ?_ (hρ i z hz)
    rw [Path.trans_range]
    exact union_subset (hρ i y hy) hσ
  -- the loops `T j y · (T i y)⁻¹` do not depend on `y ∈ W i ∩ W j`
  have hind i j {y z : X} (hy : y ∈ W i) (hy' : y ∈ W j) (hz : z ∈ W i) (hz' : z ∈ W j) :
      T j y ≫ inv (T i y) = T j z ≫ inv (T i z) := by
    rw [hT j y hy', hT i y hy, hT j z hz', hT i z hz]
    have key {y : X} (hy : y ∈ W i) (hy' : y ∈ W j) :
        ⌈ρ j y hy'⌉ ≫ inv ⌈ρ i y hy⌉ = ⌈((ρ j y hy').trans (ρ i y hy).symm)⌉ := by
      rw [fromPath_mk_trans, fromPath_mk_symm]
    have hr {y : X} (hy : y ∈ W i) (hy' : y ∈ W j) :
        range ((ρ j y hy').trans (ρ i y hy).symm) ⊆ W j ∪ W i := by
      rw [Path.trans_range, Path.symm_range]
      exact union_subset_union (hρ j y hy') (hρ i y hy)
    have e : ⌈ρ j y hy'⌉ ≫ inv ⌈ρ i y hy⌉ = ⌈ρ j z hz'⌉ ≫ inv ⌈ρ i z hz⌉ := by
      rw [key hy hy', key hz hz']
      exact congrArg _ ((hrel j i ⟨y, hy', hy⟩).mk_eq (hr hy hy') (hr hz hz'))
    simp only [IsIso.inv_comp, Category.assoc]
    rw [reassoc_of% e]
  -- the homomorphism from the nerve group
  let f : ι × ι → FundamentalGroup X x := fun p ↦
    if h : ∃ y, y ∈ W p.1 ∧ y ∈ W p.2 then
      fromArrow (T p.2 h.choose ≫ inv (T p.1 h.choose)) else 1
  have hf i j {y : X} (hy : y ∈ W i) (hy' : y ∈ W j) :
      f (i, j) = fromArrow (T j y ≫ inv (T i y)) := by
    have h : ∃ y, y ∈ W i ∧ y ∈ W j := ⟨y, hy, hy'⟩
    refine (dite_eq_left h).trans ?_
    exact hind i j h.choose_spec.1 h.choose_spec.2 hy hy'
  have hrels : ∀ r ∈ nerveRelations W, FreeGroup.lift f r = 1 := by
    rintro _ ⟨i, j, k, ⟨y, hi, hj, hk⟩, rfl⟩
    rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, mul_inv_eq_one, hf i j hi hj, hf j k hj hk, hf i k hi hk]
    change (T k y ≫ inv (T j y)) ≫ (T j y ≫ inv (T i y)) = T k y ≫ inv (T i y)
    simp
  let Ψ : NerveGroup W →* FundamentalGroup X x := PresentedGroup.toGroup hrels
  have hΨ i j : Ψ (edge i j) = f (i, j) := PresentedGroup.toGroup.of hrels
  -- the functor to the nerve group
  choose c hc using hcov
  obtain ⟨F, hF⟩ := exists_nerveFunctor c hc hWo
  let B : ∀ y : X, mk x ⟶ mk y := fun y ↦ T (c y) y
  -- the composite is a conjugation
  let F₁ : FundamentalGroupoid X ⥤ SingleObj (FundamentalGroup X x) :=
    { obj _ := SingleObj.star _
      map p := (Ψ (F.map p : NerveGroup W) : FundamentalGroup X x)
      map_id y := by
        rw [F.map_id]
        exact map_one Ψ
      map_comp p q := by
        rw [F.map_comp, SingleObj.comp_as_mul]
        exact map_mul Ψ _ _ }
  let F₂ : FundamentalGroupoid X ⥤ SingleObj (FundamentalGroup X x) :=
    { obj _ := SingleObj.star _
      map {y z} p := (fromArrow (B y.as ≫ p ≫ inv (B z.as)) : FundamentalGroup X x)
      map_id y := by
        change B y.as ≫ 𝟙 _ ≫ inv (B y.as) = 𝟙 _
        rw [Category.id_comp, IsIso.hom_inv_id]
      map_comp {y z u} p q := by
        change B y.as ≫ (p ≫ q) ≫ inv (B u.as) =
          (B y.as ≫ p ≫ inv (B z.as)) ≫ (B z.as ≫ q ≫ inv (B u.as))
        simp }
  have hF₁₂ : F₁ = F₂ := by
    obtain ⟨F₃, -, huniq⟩ := existsUnique_functor_of_isOpen_cover hWo (fun y ↦ ⟨c y, hc y⟩)
      (fun i ↦ FundamentalGroupoid.map ⟨Subtype.val, continuous_subtype_val⟩ ⋙ F₂)
      fun i j y z p hi hj ↦ rfl
    refine (huniq F₁ fun i y z p h ↦ ?_).trans (huniq F₂ fun i y z p h ↦ rfl).symm
    have hy : y ∈ W i := h ⟨0, p.source⟩
    have hz : z ∈ W i := h ⟨1, p.target⟩
    change Ψ (F.map ⌈p⌉ : NerveGroup W) = fromArrow (B y ≫ ⌈p⌉ ≫ inv (B z))
    rw [hF i p h, map_mul, hΨ, hΨ, hf (c z) i (hc z) hz, hf i (c y) hy (hc y)]
    change (T (c y) y ≫ inv (T i y)) ≫ (T i z ≫ inv (T (c z) z)) =
      T (c y) y ≫ ⌈p⌉ ≫ inv (T (c z) z)
    rw [← hTσ i p h]
    simp
  -- so `π₁(X, x)` is a retract of the nerve group
  let s : FundamentalGroup X x →* NerveGroup W :=
    { toFun p := (F.map (inv (B x) ≫ toArrow p ≫ B x) : NerveGroup W)
      map_one' := by
        have : inv (B x) ≫ toArrow (1 : FundamentalGroup X x) ≫ B x = 𝟙 _ := by
          change inv (B x) ≫ 𝟙 _ ≫ B x = 𝟙 _
          simp
        rw [this]
        exact F.map_id _
      map_mul' p q := by
        have : inv (B x) ≫ toArrow (p * q) ≫ B x =
            (inv (B x) ≫ toArrow q ≫ B x) ≫ (inv (B x) ≫ toArrow p ≫ B x) := by
          change inv (B x) ≫ (toArrow q ≫ toArrow p) ≫ B x = _
          simp
        rw [this, F.map_comp, SingleObj.comp_as_mul] }
  have := isFinitelyPresented_nerveGroup W
  refine .of_retract Ψ s fun p ↦ ?_
  have h₁ : F₁.map (inv (B x) ≫ toArrow p ≫ B x) = F₂.map (inv (B x) ≫ toArrow p ≫ B x) := by
    rw [hF₁₂]
  refine Eq.trans (show _ = (F₁.map (inv (B x) ≫ toArrow p ≫ B x) : FundamentalGroup X x) from rfl)
    (Eq.trans h₁ ?_)
  change B x ≫ (inv (B x) ≫ toArrow p ≫ B x) ≫ inv (B x) = toArrow p
  simp

/-- The fundamental group of a compact, R₁ (e.g. Hausdorff), path-connected, locally
path-connected and semilocally simply connected space is finitely presented. -/
theorem isFinitelyPresented_of_compactSpace [CompactSpace X] [R1Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x : X) :
    Group.IsFinitelyPresented (FundamentalGroup X x) := by
  obtain ⟨s, W, hW, hcov, hrel⟩ := exists_finite_cover_isRelSimplyConnected_union (X := X)
  refine isFinitelyPresented_of_finite_cover (ι := s) (fun p ↦ W p) (fun p ↦ (hW p).1)
    (fun p ↦ (hW p).2) (fun y ↦ ?_) (fun p q h ↦ hrel p p.2 q q.2 h) x
  obtain ⟨p, hp, hyp⟩ := hcov y
  exact ⟨⟨p, hp⟩, hyp⟩

end FundamentalGroup
