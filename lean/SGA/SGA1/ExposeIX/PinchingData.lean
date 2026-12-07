/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.DescentPresentationScheme
import SGA.SGA1.ExposeIX.FundamentalGroupMap
import SGA.SGA1.ExposeIX.PinchingGroup
import SGA.SGA1.ExposeIX.PinchingPoints
import SGA.SGA1.ExposeX.ProductGeneral

/-!
# SGA 1, IX.5.4: the situation, and the components of `S''` and `S'''`

Let `g : S' ⟶ S` be finite. `geometricFibreCard g s` is SGA's number `n(s)`, the number of geometric
points of the fibre of `g` at `s`. `PinchingData g` is the situation of IX.5.4, corrected: a closed
discrete subset `T` of `S` such that `n(s) = 1` for `s ∉ T` and `κ(s)` is separably closed for
`s ∈ T`; for every `s ∈ T` a geometric point of `S` at `s` with values in an algebraically closed
field `K_s` and a point of `I_s`, where `I_s` (`PinchingData.Pt s`) is the set of geometric points
of `S'` over it.

If `S'` is connected, we find a geometric point in each component of `S'' = S' ×_S S'`: one on the
diagonal, and the pairs of distinct points of an `I_s` (`PinchingData.componentPoints₂`). On `S'''`,
morphisms of étale coverings are determined by their fibres at one point of the small diagonal and
at all triples of points of the `I_s` (`PinchingData.isFaithfulFiber_fib₃`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt etaleFundamentalGroup)

variable {S S' : Scheme.{u}}

/-- IX.5.4: the number `n(s)` of geometric points of the fibre of `g` at `s` (the separable degree
of `g⁻¹(s)` over `κ(s)`). -/
noncomputable def geometricFibreCard (g : S' ⟶ S) (s : S) : ℕ :=
  Nat.card {x : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S' //
    x ≫ g = ExposeV.geometricPointAt S s}

/-- IX.5.4 (corrected): the situation. SGA only asks that `T` be discrete, and nothing on `κ(s)`. -/
structure PinchingData (g : S' ⟶ S) where
  /-- the set `T` of points where `S'` is pinched -/
  T : Set S
  isClosed : IsClosed T
  isDiscrete : _root_.IsDiscrete T
  card_eq_one : ∀ s ∉ T, geometricFibreCard g s = 1
  isSepClosed : ∀ s ∈ T, IsSepClosed (S.residueField s)
  /-- the field `K_s` -/
  K : T → Type u
  [field : ∀ s, Field (K s)]
  [isAlgClosed : ∀ s, IsAlgClosed (K s)]
  /-- the geometric point of `S` at `s` with values in `K_s` -/
  p (s : T) : Spec (.of (K s)) ⟶ S
  centre_p (s : T) : centre (p s) = s
  /-- the chosen point of `I_s` -/
  base (s : T) : {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}

namespace PinchingData

attribute [instance] field isAlgClosed

variable {g : S' ⟶ S} (D : PinchingData g)

/-- IX.5.4: the set `I_s` of geometric points of `S'` with values in `K_s`. -/
abbrev Pt (s : D.T) : Type u := {x : Spec (.of (D.K s)) ⟶ S' // x ≫ g = D.p s}

/-- IX.5.4: the set `I'` of the generators `g_i`. -/
abbrev Gen : Type u := PinchGen D.Pt D.base

/-- A pair of points of `I_s`, as a geometric point of `S''`. -/
noncomputable def pairPt {s : D.T} (x y : D.Pt s) : Spec (.of (D.K s)) ⟶ pullback g g :=
  pullback.lift x.1 y.1 (x.2.trans y.2.symm)

lemma pairPt_fst {s : D.T} (x y : D.Pt s) : D.pairPt x y ≫ pullback.fst g g = x.1 :=
  pullback.lift_fst _ _ _

lemma pairPt_snd {s : D.T} (x y : D.Pt s) : D.pairPt x y ≫ pullback.snd g g = y.1 :=
  pullback.lift_snd _ _ _

lemma pairPt_self {s : D.T} (x : D.Pt s) : D.pairPt x x = x.1 ≫ pullback.diagonal g := by
  apply pullback.hom_ext
  · rw [pairPt_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
  · rw [pairPt_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id]

lemma pairPt_comp {s : D.T} (x y : D.Pt s) :
    D.pairPt x y ≫ pullback.fst g g ≫ g = D.p s := by
  rw [← Category.assoc, pairPt_fst, x.2]

lemma centre_pairPt_comp {s : D.T} (x y : D.Pt s) :
    (pullback.fst g g ≫ g) (centre (D.pairPt x y)) = s := by
  rw [← centre_comp, pairPt_comp, D.centre_p]

section

variable (g) in
/-- The small diagonal `S' ⟶ S'''`. -/
noncomputable def smallDiagonal : S' ⟶ pullback (pullback.snd g g) (pullback.fst g g) :=
  pullback.lift (pullback.diagonal g) (pullback.diagonal g) (by
    rw [pullback.diagonal_fst, pullback.diagonal_snd])

lemma smallDiagonal_proj₂₁ : smallDiagonal g ≫ tripleProj₂₁ g = pullback.diagonal g :=
  pullback.lift_fst _ _ _

lemma smallDiagonal_proj₃₂ : smallDiagonal g ≫ tripleProj₃₂ g = pullback.diagonal g :=
  pullback.lift_snd _ _ _

lemma smallDiagonal_proj₃₁ : smallDiagonal g ≫ tripleProj₃₁ g = pullback.diagonal g := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, smallDiagonal_proj₂₁]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, smallDiagonal_proj₃₂]

instance [IsSeparated g] : IsClosedImmersion (smallDiagonal g) := by
  have h : smallDiagonal g ≫ tripleProj₂₁ g ≫ pullback.fst g g = 𝟙 S' := by
    rw [← Category.assoc, smallDiagonal_proj₂₁, pullback.diagonal_fst]
  have : IsClosedImmersion (smallDiagonal g ≫ tripleProj₂₁ g ≫ pullback.fst g g) := by
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp _ (tripleProj₂₁ g ≫ pullback.fst g g)

/-- A triple of points of `I_s`, as a geometric point of `S'''`. -/
noncomputable def triplePt {s : D.T} (x y z : D.Pt s) :
    Spec (.of (D.K s)) ⟶ pullback (pullback.snd g g) (pullback.fst g g) :=
  pullback.lift (D.pairPt x y) (D.pairPt y z) (by rw [pairPt_fst, pairPt_snd])

lemma triplePt_proj₂₁ {s : D.T} (x y z : D.Pt s) :
    D.triplePt x y z ≫ tripleProj₂₁ g = D.pairPt x y :=
  pullback.lift_fst _ _ _

lemma triplePt_proj₃₂ {s : D.T} (x y z : D.Pt s) :
    D.triplePt x y z ≫ tripleProj₃₂ g = D.pairPt y z :=
  pullback.lift_snd _ _ _

lemma triplePt_proj₃₁ {s : D.T} (x y z : D.Pt s) :
    D.triplePt x y z ≫ tripleProj₃₁ g = D.pairPt x z := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, triplePt_proj₂₁, pairPt_fst,
      pairPt_fst]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, triplePt_proj₃₂, pairPt_snd,
      pairPt_snd]

end

section Points

variable [IsFinite g]

omit [IsFinite g] in
/-- A point of a finite `S`-scheme `Z` with a family of `S`-morphisms to `S'`: either it lies over
`T`, or the morphisms have the same values on a geometric point centred at it. -/
lemma mem_T_or {Z : Scheme.{u}} (h : Z ⟶ S) [IsFinite h] (z : Z) :
    (∃ (s : D.T) (u : Spec (.of (D.K s)) ⟶ Z), u ≫ h = D.p s ∧ centre u = z) ∨
    ∃ (L : Type u) (_ : Field L) (u : Spec (.of L) ⟶ Z), centre u = z ∧
      ∀ q₁ q₂ : Z ⟶ S', q₁ ≫ g = h → q₂ ≫ g = h → u ≫ q₁ = u ≫ q₂ := by
  by_cases hs : h z ∈ D.T
  · obtain ⟨u, hu, hc⟩ := exists_geometricPoint h (D.p ⟨h z, hs⟩) z (D.centre_p ⟨h z, hs⟩).symm
    exact Or.inl ⟨⟨h z, hs⟩, u, hu, hc⟩
  · obtain ⟨u, hu, hc⟩ := exists_geometricPoint h (ExposeV.geometricPointAt S (h z)) z
      (ComponentPoints.centre_geometricPointAt S (h z)).symm
    refine Or.inr ⟨_, inferInstance, u, hc, fun q₁ q₂ h₁ h₂ ↦ ?_⟩
    obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp (D.card_eq_one _ hs)
    exact congrArg Subtype.val (hsub.elim ⟨u ≫ q₁, by rw [Category.assoc, h₁, hu]⟩
      ⟨u ≫ q₂, by rw [Category.assoc, h₂, hu]⟩)

lemma exists_pairPt (z : ↥(pullback g g)) (hz : z ∉ Set.range (pullback.diagonal g)) :
    ∃ (s : D.T) (x y : D.Pt s), x ≠ y ∧ centre (D.pairPt x y) = z := by
  have hdiag {L : Type u} [Field L] (u : Spec (.of L) ⟶ pullback g g) (hc : centre u = z)
      (hu : u ≫ pullback.fst g g = u ≫ pullback.snd g g) : False := by
    apply hz
    have : u = (u ≫ pullback.fst g g) ≫ pullback.diagonal g := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, hu]
    rw [← hc, this, centre_comp]
    exact ⟨_, rfl⟩
  rcases D.mem_T_or (pullback.fst g g ≫ g) z with ⟨s, u, hu, hc⟩ | ⟨L, _, u, hc, hu⟩
  · let x : D.Pt s := ⟨u ≫ pullback.fst g g, by rw [Category.assoc, hu]⟩
    let y : D.Pt s := ⟨u ≫ pullback.snd g g, by
      rw [Category.assoc, ← pullback.condition, hu]⟩
    have hxy : D.pairPt x y = u := by
      apply pullback.hom_ext
      · rw [pairPt_fst]
      · rw [pairPt_snd]
    exact ⟨_, x, y, fun h ↦ hdiag u hc (congrArg Subtype.val h), by rw [hxy, hc]⟩
  · exact (hdiag u hc (hu _ _ rfl pullback.condition.symm)).elim

lemma exists_triplePt (z : ↥(pullback (pullback.snd g g) (pullback.fst g g)))
    (hz : z ∉ Set.range (smallDiagonal g)) :
    ∃ (s : D.T) (x y w : D.Pt s), centre (D.triplePt x y w) = z := by
  let π₁ := tripleProj₂₁ g ≫ pullback.fst g g
  let π₂ := tripleProj₂₁ g ≫ pullback.snd g g
  let π₃ := tripleProj₃₂ g ≫ pullback.snd g g
  have h₂ : π₂ ≫ g = π₁ ≫ g := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h₃ : π₃ ≫ g = π₁ ≫ g := by
    have h₂₃ : tripleProj₃₂ g ≫ pullback.fst g g = π₂ := pullback.condition.symm
    rw [← h₂, ← h₂₃, Category.assoc, Category.assoc, pullback.condition]
  rcases D.mem_T_or (π₁ ≫ g) z with ⟨s, u, hu, hc⟩ | ⟨L, _, u, hc, hu⟩
  · let x : D.Pt s := ⟨u ≫ π₁, by rw [Category.assoc, hu]⟩
    let y : D.Pt s := ⟨u ≫ π₂, by rw [Category.assoc, h₂, hu]⟩
    let w : D.Pt s := ⟨u ≫ π₃, by rw [Category.assoc, h₃, hu]⟩
    have hxy : D.triplePt x y w = u := by
      apply pullback.hom_ext
      · rw [D.triplePt_proj₂₁]
        apply pullback.hom_ext
        · rw [pairPt_fst, Category.assoc]
        · rw [pairPt_snd, Category.assoc]
      · rw [D.triplePt_proj₃₂]
        apply pullback.hom_ext
        · rw [pairPt_fst, Category.assoc, ← pullback.condition]
        · rw [pairPt_snd, Category.assoc]
    exact ⟨_, x, y, w, by rw [hxy, hc]⟩
  · refine (hz ?_).elim
    have e₂ : u ≫ π₁ = u ≫ π₂ := hu _ _ rfl h₂
    have e₃ : u ≫ π₁ = u ≫ π₃ := hu _ _ rfl h₃
    have : u = (u ≫ π₁) ≫ smallDiagonal g := by
      apply pullback.hom_ext
      · rw [Category.assoc _ _ (pullback.fst (pullback.snd g g) (pullback.fst g g)),
          smallDiagonal_proj₂₁]
        apply pullback.hom_ext
        · simp [π₁]
        · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, e₂]
      · rw [Category.assoc _ _ (pullback.snd (pullback.snd g g) (pullback.fst g g)),
          smallDiagonal_proj₃₂]
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, e₂,
            ← pullback.condition]
        · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, e₃]
    rw [← hc, this, centre_comp]
    exact ⟨_, rfl⟩

lemma injective_centre_pairPt : Function.Injective
    fun j : Σ s, {q : D.Pt s × D.Pt s // q.1 ≠ q.2} ↦ centre (D.pairPt j.2.1.1 j.2.1.2) := by
  rintro ⟨s, ⟨x, y⟩, h⟩ ⟨s', ⟨x', y'⟩, h'⟩ hc
  change centre (D.pairPt x y) = centre (D.pairPt x' y') at hc
  obtain rfl : s = s' := Subtype.ext (by
    rw [← D.centre_pairPt_comp x y, ← D.centre_pairPt_comp x' y', hc])
  have he : D.pairPt x y = D.pairPt x' y' := by
    refine eq_of_centre_eq (pullback.fst g g ≫ g) ?_ hc ?_
    · rw [pairPt_comp, pairPt_comp]
    · rw [centre_pairPt_comp]
      exact D.isSepClosed _ s.2
  have e₁ : x = x' := Subtype.ext (by rw [← D.pairPt_fst x y, he, pairPt_fst])
  have e₂ : y = y' := Subtype.ext (by rw [← D.pairPt_snd x y, he, pairPt_snd])
  subst e₁ e₂
  rfl

lemma range_centre_pairPt : Set.range (fun j : Σ s, {q : D.Pt s × D.Pt s // q.1 ≠ q.2} ↦
    centre (D.pairPt j.2.1.1 j.2.1.2)) = (Set.range (pullback.diagonal g))ᶜ := by
  ext z
  constructor
  · rintro ⟨⟨s, ⟨x, y⟩, h⟩, rfl⟩ ⟨w, hw⟩
    change pullback.diagonal g w = centre (D.pairPt x y) at hw
    obtain ⟨v, hv, hvc⟩ := exists_geometricPoint g (D.p s) w (by
      rw [D.centre_p, ← D.centre_pairPt_comp x y, ← hw, ← Scheme.Hom.comp_apply,
        pullback.diagonal_fst_assoc])
    have he : v ≫ pullback.diagonal g = D.pairPt x y := by
      refine eq_of_centre_eq (pullback.fst g g ≫ g) ?_ ?_ ?_
      · rw [pairPt_comp, Category.assoc, pullback.diagonal_fst_assoc, hv]
      · rw [centre_comp, hvc, hw]
      · rw [centre_comp, hvc, hw, centre_pairPt_comp]
        exact D.isSepClosed _ s.2
    apply h
    apply Subtype.ext
    change x.1 = y.1
    rw [← D.pairPt_fst x y, ← D.pairPt_snd x y, ← he, Category.assoc, Category.assoc,
      pullback.diagonal_fst, pullback.diagonal_snd]
  · intro hz
    obtain ⟨s, x, y, h, hc⟩ := D.exists_pairPt z hz
    exact ⟨⟨s, (x, y), h⟩, hc⟩

lemma mem_T_of_notMem_range_diagonal (z : ↥(pullback g g))
    (hz : z ∉ Set.range (pullback.diagonal g)) : (pullback.fst g g ≫ g) z ∈ D.T := by
  obtain ⟨s, x, y, -, rfl⟩ := D.exists_pairPt z hz
  rw [centre_pairPt_comp]
  exact s.2

lemma mem_T_of_notMem_range_smallDiagonal
    (z : ↥(pullback (pullback.snd g g) (pullback.fst g g)))
    (hz : z ∉ Set.range (smallDiagonal g)) :
    (tripleProj₂₁ g ≫ pullback.fst g g ≫ g) z ∈ D.T := by
  obtain ⟨s, x, y, w, rfl⟩ := D.exists_triplePt z hz
  rw [← centre_comp, ← Category.assoc, triplePt_proj₂₁, pairPt_comp, D.centre_p]
  exact s.2

end Points

section Components

variable [IsFinite g] [ConnectedSpace S'] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ S')

include D in
lemma discreteTopology_components₂ : DiscreteTopology (ConnectedComponents ↥(pullback g g)) :=
  discreteTopology_connectedComponents (pullback.fst g g ≫ g) D.isClosed D.isDiscrete
    (pullback.diagonal g) D.mem_T_of_notMem_range_diagonal

include D in
lemma discreteTopology_components₃ :
    DiscreteTopology (ConnectedComponents ↥(pullback (pullback.snd g g) (pullback.fst g g))) :=
  discreteTopology_connectedComponents (tripleProj₂₁ g ≫ pullback.fst g g ≫ g) D.isClosed
    D.isDiscrete (smallDiagonal g) D.mem_T_of_notMem_range_smallDiagonal

omit [ConnectedSpace S'] in
include D in
lemma isClopen_range_diagonal : IsClopen (Set.range (pullback.diagonal g)) :=
  isClopen_range (pullback.fst g g ≫ g) D.isClosed D.isDiscrete (pullback.diagonal g)
    D.mem_T_of_notMem_range_diagonal

/-- The fibre functor of the étale coverings of `S''` at a point of every component: the diagonal
and the pairs of distinct points of the `I_s`. -/
noncomputable def fib₂ : PinchEdge D.Pt → (FEt (pullback g g) ⥤ FintypeCat.{u})
  | none => ExposeV.FEt.fiber Ω (a ≫ pullback.diagonal g)
  | some j => ExposeV.FEt.fiber (D.K j.1) (D.pairPt j.2.1.1 j.2.1.2)

/-- IX.5.4: a geometric point in every component of `S''`. -/
noncomputable def componentPoints₂ : ComponentPoints (pullback g g) (PinchEdge D.Pt) :=
  componentPointsOfRange (pullback.fst g g ≫ g) D.isClosed D.isDiscrete (pullback.diagonal g)
    D.mem_T_of_notMem_range_diagonal a (fun j : Σ s, {q : D.Pt s × D.Pt s // q.1 ≠ q.2} ↦ D.K j.1)
    (fun j ↦ D.pairPt j.2.1.1 j.2.1.2) D.injective_centre_pairPt D.range_centre_pairPt

lemma isFullFiber_fib₂ : IsFullFiber (D.fib₂ a) := by
  have := D.discreteTopology_components₂
  have h : (D.componentPoints₂ a).fiber = D.fib₂ a := by
    funext i
    rcases i with - | j <;> rfl
  rw [← h]
  exact (D.componentPoints₂ a).isMultiFiber.toIsFullFiber

/-- The fibre functors of the étale coverings of `S'''` at the test points: a point of the small
diagonal, and the triples of points of the `I_s`. -/
noncomputable def fib₃ : PinchTriple D.Pt →
    (FEt (pullback (pullback.snd g g) (pullback.fst g g)) ⥤ FintypeCat.{u})
  | none => ExposeV.FEt.fiber Ω (a ≫ smallDiagonal g)
  | some t => ExposeV.FEt.fiber (D.K t.1) (D.triplePt t.2.1 t.2.2.1 t.2.2.2)

lemma isFaithfulFiber_fib₃ : IsFaithfulFiber (D.fib₃ a) := by
  have := D.discreteTopology_components₃
  let J := {z : ↥(pullback (pullback.snd g g) (pullback.fst g g)) //
    z ∉ Set.range (smallDiagonal g)}
  choose s x y w hc using fun z : J ↦ D.exists_triplePt z.1 z.2
  let q := componentPointsOfRange (tripleProj₂₁ g ≫ pullback.fst g g ≫ g) D.isClosed D.isDiscrete
    (smallDiagonal g) D.mem_T_of_notMem_range_smallDiagonal a (fun z : J ↦ D.K (s z))
    (fun z ↦ D.triplePt (x z) (y z) (w z))
    (fun z z' h ↦ Subtype.ext ((hc z).symm.trans (Eq.trans h (hc z'))))
    (by
      ext z
      refine ⟨?_, fun hz ↦ ⟨⟨z, hz⟩, hc ⟨z, hz⟩⟩⟩
      rintro ⟨z, rfl⟩
      change centre _ ∉ _
      rw [hc]
      exact z.2)
  refine ⟨fun {Y Z f₁ f₂} h ↦ q.isMultiFiber.faithful fun i ↦ ?_⟩
  rcases i with - | z
  · exact h none
  · exact h (some ⟨s z, x z, y z, w z⟩)

/-- The geometric point of `S'`, its only component. -/
noncomputable def _root_.SGA.SGA1.ExposeIX.componentPointsOfConnected :
    ComponentPoints S' PUnit.{u + 1} where
  Ω _ := Ω
  pt _ := a
  bijective := ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩

omit D [IsFinite g] in
lemma _root_.SGA.SGA1.ExposeIX.isMultiFiber_of_connectedSpace :
    IsMultiFiber (fun _ : PUnit.{u + 1} ↦ ExposeV.FEt.fiber Ω a) :=
  (componentPointsOfConnected a).isMultiFiber

end Components

end PinchingData

end SGA.SGA1.ExposeIX
