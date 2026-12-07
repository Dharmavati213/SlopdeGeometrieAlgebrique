/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Basic
import SGA.Foundations.Pro.TopologicallyFG
import SGA.SGA1.ExposeIX.GaloisTypeGroup
import SGA.SGA1.ExposeXIII.SchemeFundamentalGroup

/-!
# SGA 1, IX.5: the group of a descent situation

IX.5 describes the fundamental group of `S` by generators and relations, in terms of the connected
components `E'`, `E''`, `E'''` of `S'`, `S''`, `S'''` (for an effective descent morphism
`S' ⟶ S`) and of the fundamental groups of these components. This file contains the group theory.

* `DescentGroupData`: the sets `E'`, `E''`, `E'''` with the maps `q₁`, `q₂`, `q₂₁`, `q₃₂`, `q₃₁`
  between them, the groups `π_{s'}` and `π_{s''}`, the homomorphisms `q_i^{s''}`, the elements
  `a_i^{s'''}` (IX.5 (1)–(3)), and, for every `s' ∈ E'`, a walk from the base component
  `s'₀` to `s'` in the graph with vertices `E'` and edges `E''`.
* `DescentGroupData.Grp`: the group with generators the `π_{s'}` and elements `g_{s''}`, and SGA's
  relations a), b), c).
* `isTopologicallyFG_of_isGaloisTypeCompletion`: IX.5.2, the group theory: if `E'` and `E''` are
  finite and the `π_{s'}` are topologically finitely generated, so is the group of Galois type.

*Correction to SGA.* SGA chooses for every `s'` an edge `s̄' ∈ E''` from `s'₀` to `s'`. As the
footnote to IX.5.1 says, such an edge need not exist: the graph `E'' ⇉ E'` is connected, but it
need not contain a star. The footnote asks to modify the statement so that it applies in all cases.
We replace the edge by a walk, i.e. a sequence of edges run through forwards or backwards, which
always exists (`nonempty_walk` in `DescentPresentation`). Relation b), `g_{s̄'} = g_{s̄'₀}`, becomes
`g_{w(s')} = g_{w(s'₀)}`, where `g_w` is the product of the `g_{s''}^{± 1}` along the walk `w`. For
walks of one edge (`DescentWalk.ofEdge`) this is SGA's relation.
-/

universe u₁ u₂ u₃ v₁ v₂ w

namespace SGA.SGA1.ExposeIX

section Walk

variable {E' : Type u₁} {E'' : Type u₂} (q₁ q₂ : E'' → E') (a : E')

/-- IX.5: walks in the graph with vertices `E'` and edges `E''` (from `q₁ e` to `q₂ e`), with edges
run through in both directions. -/
inductive DescentWalk : E' → Type (max u₁ u₂)
  | nil : DescentWalk a
  | fwd (e : E'') (w : DescentWalk (q₁ e)) : DescentWalk (q₂ e)
  | bwd (e : E'') (w : DescentWalk (q₂ e)) : DescentWalk (q₁ e)

variable {q₁ q₂ a}

namespace DescentWalk

/-- The product of the `g e ^ (± 1)` along a walk. -/
def eval {K : Type*} [Group K] (g : E'' → K) : ∀ {b : E'}, DescentWalk q₁ q₂ a b → K
  | _, nil => 1
  | _, fwd e w => g e * eval g w
  | _, bwd e w => (g e)⁻¹ * eval g w

lemma map_eval {K L : Type*} [Group K] [Group L] (f : K →* L) (g : E'' → K) {b : E'}
    (w : DescentWalk q₁ q₂ a b) : f (w.eval g) = w.eval fun e ↦ f (g e) := by
  induction w with
  | nil => simp [eval]
  | fwd e w ih => simp [eval, ih]
  | bwd e w ih => simp [eval, ih]

lemma eval_mem {K : Type*} [Group K] (g : E'' → K) (N : Subgroup K) (hg : ∀ e, g e ∈ N) {b : E'}
    (w : DescentWalk q₁ q₂ a b) : w.eval g ∈ N := by
  induction w with
  | nil => exact N.one_mem
  | fwd e w ih => exact N.mul_mem (hg e) ih
  | bwd e w ih => exact N.mul_mem (N.inv_mem (hg e)) ih

/-- IX.5: the walk consisting of one edge (SGA's choice of `s̄'`). -/
def ofEdge (e : E'') {b : E'} (ha : q₁ e = a) (hb : q₂ e = b) : DescentWalk q₁ q₂ a b :=
  hb ▸ fwd e (ha ▸ nil)

@[simp]
lemma eval_ofEdge {K : Type*} [Group K] (g : E'' → K) (e : E'') {b : E'} (ha : q₁ e = a)
    (hb : q₂ e = b) : (ofEdge e ha hb).eval g = g e := by
  subst ha hb
  simp [ofEdge, eval]

end DescentWalk

end Walk

/-- IX.5 (1)–(3): the data from which the fundamental group is computed. `P s'` and `Q s''` are the
fundamental groups `π_{s'}` and `π_{s''}`; `f₁`, `f₂` are the homomorphisms `q₁^{s''}`, `q₂^{s''}`;
`a₁`, `a₂`, `a₃` are the elements `a_i^{s'''} ∈ π_{v_i(s''')}`; `walk s'` is a walk from the base
component to `s'` (SGA: an edge, see the module docstring). -/
structure DescentGroupData (E' : Type u₁) (E'' : Type u₂) (E''' : Type u₃) where
  /-- the group `π_{s'}` -/
  P : E' → Type v₁
  [groupP : ∀ s, Group (P s)]
  [topP : ∀ s, TopologicalSpace (P s)]
  /-- the group `π_{s''}` -/
  Q : E'' → Type v₂
  [groupQ : ∀ e, Group (Q e)]
  [topQ : ∀ e, TopologicalSpace (Q e)]
  /-- the map `π₀(S'') → π₀(S')` of the first projection -/
  q₁ : E'' → E'
  /-- the map `π₀(S'') → π₀(S')` of the second projection -/
  q₂ : E'' → E'
  /-- the map `π₀(S''') → π₀(S'')` of the projection to the factors `1, 2` -/
  q₂₁ : E''' → E''
  /-- the map `π₀(S''') → π₀(S'')` of the projection to the factors `2, 3` -/
  q₃₂ : E''' → E''
  /-- the map `π₀(S''') → π₀(S'')` of the projection to the factors `1, 3` -/
  q₃₁ : E''' → E''
  /-- the homomorphism `q₁^{s''}` -/
  f₁ (e : E'') : Q e →* P (q₁ e)
  /-- the homomorphism `q₂^{s''}` -/
  f₂ (e : E'') : Q e →* P (q₂ e)
  continuous_f₁ (e : E'') : Continuous (f₁ e)
  continuous_f₂ (e : E'') : Continuous (f₂ e)
  /-- the element `a₁^{s'''}` -/
  a₁ (t : E''') : P (q₁ (q₂₁ t))
  /-- the element `a₂^{s'''}` -/
  a₂ (t : E''') : P (q₂ (q₂₁ t))
  /-- the element `a₃^{s'''}` -/
  a₃ (t : E''') : P (q₂ (q₃₁ t))
  /-- the base component `s'₀` -/
  base : E'
  /-- a walk from the base component to `s'` -/
  walk (s : E') : DescentWalk q₁ q₂ base s

namespace DescentGroupData

variable {E' : Type u₁} {E'' : Type u₂} {E''' : Type u₃}
  (D : DescentGroupData.{u₁, u₂, u₃, v₁, v₂} E' E'' E''')

attribute [instance] groupP topP groupQ topQ

/-- The free product of the `π_{s'}` and of the free group on the `g_{s''}`. -/
abbrev FreeProd : Type _ := Monoid.Coprod (Monoid.CoprodI D.P) (FreeGroup E'')

/-- The generators in `π_{s'}`, in the free product. -/
def freeVertex (s : E') : D.P s →* D.FreeProd := Monoid.Coprod.inl.comp Monoid.CoprodI.of

/-- The generator `g_{s''}`, in the free product. -/
def freeEdge (e : E'') : D.FreeProd := Monoid.Coprod.inr (FreeGroup.of e)

/-- The relations a), b), c) of IX.5, as elements of the free product. -/
inductive Relation : D.FreeProd → Prop
  | commute (e : E'') (x : D.Q e) : Relation
      (D.freeEdge e * D.freeVertex _ (D.f₁ e x) * (D.freeVertex _ (D.f₂ e x) * D.freeEdge e)⁻¹)
  | walk (s : E') : Relation
      ((D.walk s).eval D.freeEdge * ((D.walk D.base).eval D.freeEdge)⁻¹)
  | triangle (t : E''') : Relation
      (D.freeVertex _ (D.a₃ t) * D.freeEdge (D.q₃₁ t) * D.freeVertex _ (D.a₁ t) *
        (D.freeEdge (D.q₃₂ t) * D.freeVertex _ (D.a₂ t) * D.freeEdge (D.q₂₁ t))⁻¹)

/-- IX.5: the group generated by the `π_{s'}` and the `g_{s''}`, subject to the relations
a), b), c). -/
abbrev Grp : Type _ := D.FreeProd ⧸ Subgroup.normalClosure {x | D.Relation x}

/-- The homomorphism from `π_{s'}`. -/
def vertex (s : E') : D.P s →* D.Grp := (QuotientGroup.mk' _).comp (D.freeVertex s)

/-- The generator `g_{s''}`. -/
def edge (e : E'') : D.Grp := QuotientGroup.mk' _ (D.freeEdge e)

lemma mk_eq_one {x : D.FreeProd} (hx : D.Relation x) :
    QuotientGroup.mk' (Subgroup.normalClosure {x | D.Relation x}) x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hx)

/-- IX.5, relation a). -/
lemma edge_mul_vertex (e : E'') (x : D.Q e) :
    D.edge e * D.vertex _ (D.f₁ e x) = D.vertex _ (D.f₂ e x) * D.edge e := by
  have := D.mk_eq_one (.commute e x)
  rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at this

/-- IX.5, relation b). -/
lemma eval_walk (s : E') : (D.walk s).eval D.edge = (D.walk D.base).eval D.edge := by
  have := D.mk_eq_one (.walk s)
  rwa [map_mul, map_inv, mul_inv_eq_one, DescentWalk.map_eval, DescentWalk.map_eval] at this

/-- IX.5, relation c). -/
lemma triangle (t : E''') :
    D.vertex _ (D.a₃ t) * D.edge (D.q₃₁ t) * D.vertex _ (D.a₁ t) =
      D.edge (D.q₃₂ t) * D.vertex _ (D.a₂ t) * D.edge (D.q₂₁ t) := by
  have := D.mk_eq_one (.triangle t)
  rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_mul, map_mul] at this

variable {D}

/-- The universal property of the group of a descent situation. -/
def lift {K : Type*} [Group K] (φ : ∀ s, D.P s →* K) (g : E'' → K)
    (ha : ∀ e (x : D.Q e), g e * φ _ (D.f₁ e x) = φ _ (D.f₂ e x) * g e)
    (hb : ∀ s, (D.walk s).eval g = (D.walk D.base).eval g)
    (hc : ∀ t, φ _ (D.a₃ t) * g (D.q₃₁ t) * φ _ (D.a₁ t) =
      g (D.q₃₂ t) * φ _ (D.a₂ t) * g (D.q₂₁ t)) : D.Grp →* K :=
  QuotientGroup.lift _ (Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift g)) (by
    have hv (s) (x : D.P s) : Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift g)
        (D.freeVertex s x) = φ s x := by simp [freeVertex]
    have he (e) : Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift g)
        (D.freeEdge e) = g e := by simp [freeEdge]
    suffices h : {x | D.Relation x} ⊆
        (Monoid.Coprod.lift (Monoid.CoprodI.lift φ) (FreeGroup.lift g)).ker from
      fun x hx ↦ Subgroup.normalClosure_le_normal h hx
    rintro _ (⟨e, x⟩ | ⟨s⟩ | ⟨t⟩)
    · simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hv, he]
      rw [mul_inv_eq_one, ha]
    · simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, DescentWalk.map_eval, he]
      rw [mul_inv_eq_one, hb]
    · simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hv, he]
      rw [mul_inv_eq_one, hc])

section lift

variable {K : Type*} [Group K] (φ : ∀ s, D.P s →* K) (g : E'' → K)
    (ha : ∀ e (x : D.Q e), g e * φ _ (D.f₁ e x) = φ _ (D.f₂ e x) * g e)
    (hb : ∀ s, (D.walk s).eval g = (D.walk D.base).eval g)
    (hc : ∀ t, φ _ (D.a₃ t) * g (D.q₃₁ t) * φ _ (D.a₁ t) =
      g (D.q₃₂ t) * φ _ (D.a₂ t) * g (D.q₂₁ t))

@[simp]
lemma lift_vertex (s : E') (x : D.P s) : lift φ g ha hb hc (D.vertex s x) = φ s x := by
  simp [lift, vertex, freeVertex]

@[simp]
lemma lift_edge (e : E'') : lift φ g ha hb hc (D.edge e) = g e := by
  simp [lift, edge, freeEdge]

end lift

/-- A subgroup that contains the generators is the whole group. -/
lemma eq_top_of_mem (N : Subgroup D.Grp) (hv : ∀ s x, D.vertex s x ∈ N) (he : ∀ e, D.edge e ∈ N) :
    N = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
  induction x using Monoid.Coprod.induction_on with
  | inl x =>
    induction x using Monoid.CoprodI.induction_on with
    | one => simp
    | of s x => exact hv s x
    | mul x y hx hy =>
      rw [map_mul, map_mul]
      exact N.mul_mem hx hy
  | inr x =>
    induction x using FreeGroup.induction_on with
    | one => simp
    | of e => exact he e
    | inv_of e h =>
      rw [map_inv, map_inv]
      exact N.inv_mem h
    | mul x y hx hy =>
      rw [map_mul, map_mul]
      exact N.mul_mem hx hy
  | mul x y hx hy =>
    rw [map_mul]
    exact N.mul_mem hx hy

/-- Two homomorphisms that agree on the generators are equal. -/
lemma hom_ext {K : Type*} [Group K] {f f' : D.Grp →* K}
    (hv : ∀ s x, f (D.vertex s x) = f' (D.vertex s x)) (he : ∀ e, f (D.edge e) = f' (D.edge e)) :
    f = f' := by
  have := eq_top_of_mem (f.eqLocus f') hv he
  exact MonoidHom.ext fun x ↦ (this ▸ Subgroup.mem_top x : x ∈ f.eqLocus f')

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {η : D.Grp →* Γ}

/-- IX.5.2, the group theory: if `E'` and `E''` are finite and the `π_{s'}` are topologically
finitely generated, then the group of Galois type generated by the `π_{s'}` and the `g_{s''}` with
the relations a), b), c) is topologically finitely generated. -/
theorem isTopologicallyFG_of_isGaloisTypeCompletion [Finite E'] [Finite E'']
    (hη : IsGaloisTypeCompletion D.vertex η) (hP : ∀ s, ExposeXIII.IsTopologicallyFG (D.P s)) :
    ExposeXIII.IsTopologicallyFG Γ := by
  choose S hS using hP
  refine Subgroup.exists_finset_dense_closure_iff.mpr
    ⟨(⋃ s, (fun x ↦ η (D.vertex s x)) '' (S s : Set (D.P s))) ∪ Set.range fun e ↦ η (D.edge e),
      (Set.finite_iUnion fun s ↦ (S s).finite_toSet.image _).union (Set.finite_range _), ?_⟩
  set N := (Subgroup.closure ((⋃ s, (fun x ↦ η (D.vertex s x)) '' (S s : Set (D.P s))) ∪
    Set.range fun e ↦ η (D.edge e))).topologicalClosure with hN
  have hNc : IsClosed (N : Set Γ) := Subgroup.isClosed_topologicalClosure _
  have hsub : Subgroup.closure ((⋃ s, (fun x ↦ η (D.vertex s x)) '' (S s : Set (D.P s))) ∪
    Set.range fun e ↦ η (D.edge e)) ≤ N := Subgroup.le_topologicalClosure _
  have htop : N.comap η = ⊤ := by
    refine eq_top_of_mem _ (fun s x ↦ ?_) (fun e ↦ ?_)
    · have hc : IsClosed ((N.comap (η.comp (D.vertex s)) : Subgroup (D.P s)) : Set (D.P s)) :=
        hNc.preimage (hη.continuous_comp s)
      have hle : Subgroup.closure (S s : Set (D.P s)) ≤ N.comap (η.comp (D.vertex s)) := by
        rw [Subgroup.closure_le]
        intro y hy
        exact hsub (Subgroup.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨s, y, hy, rfl⟩)))
      have : (Set.univ : Set (D.P s)) ⊆ N.comap (η.comp (D.vertex s)) := by
        rw [← (hS s).closure_eq]
        exact hc.closure_subset_iff.mpr hle
      exact this (Set.mem_univ x)
    · exact hsub (Subgroup.subset_closure (Or.inr ⟨e, rfl⟩))
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ closure (Set.range η) := hη.denseRange x
  refine hNc.closure_subset_iff.mpr ?_ hx
  rintro _ ⟨g, rfl⟩
  exact (htop ▸ Subgroup.mem_top g : g ∈ N.comap η)

end DescentGroupData

end SGA.SGA1.ExposeIX
