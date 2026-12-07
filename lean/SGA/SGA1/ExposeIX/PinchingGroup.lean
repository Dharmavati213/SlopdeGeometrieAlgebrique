/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.DescentGroup

/-!
# SGA 1, IX.5.4: the group theory

In the situation of IX.5.4 (pinching) the scheme `S'` is connected, the components of `S''` are the
diagonal (index `none`) and the pairs of distinct points of the same fibre, and as test points of
`S'''` one takes a point of the small diagonal (index `none`) and all triples of points of the same
fibre. With a suitable choice of the classes of paths all elements `a_i` are `1`. Then the relations
of IX.5.1 say `g_none = 1` and `g_{xz} = g_{yz} g_{xy}`, and the group is the free product of
`π₁(S')` and of the free group on the `g_x = g_{c x}`, where `c` is a chosen point of the fibre and
`x ≠ c` (`DescentGroupData.IsPinching.equiv`).
-/

universe u₁ u₂ v₁ v₂ w

namespace SGA.SGA1.ExposeIX

section Index

variable {T : Type u₁} (I : T → Type u₂)

/-- IX.5.4: the components of `S''`: the diagonal and the pairs of distinct points of a fibre. -/
abbrev PinchEdge : Type (max u₁ u₂) := Option (Σ s, {p : I s × I s // p.1 ≠ p.2})

/-- IX.5.4: the test points of `S'''`: one on the small diagonal, and the triples of points of a
fibre. -/
abbrev PinchTriple : Type (max u₁ u₂) := Option (Σ s, I s × I s × I s)

/-- IX.5.4: the generators: in every fibre, the points different from a chosen one. -/
abbrev PinchGen (c : ∀ s, I s) : Type (max u₁ u₂) := Σ s, {x : I s // x ≠ c s}

variable {I}

open Classical in
/-- The component of `S''` that contains a pair of points of a fibre. -/
noncomputable def pinchEdge (s : T) (x y : I s) : PinchEdge I :=
  if h : x = y then none else some ⟨s, (x, y), h⟩

@[simp]
lemma pinchEdge_self (s : T) (x : I s) : pinchEdge s x x = none := by simp [pinchEdge]

lemma pinchEdge_of_ne {s : T} {x y : I s} (h : x ≠ y) :
    pinchEdge s x y = some ⟨s, (x, y), h⟩ := by simp [pinchEdge, h]

end Index

namespace DescentGroupData

variable {T : Type u₁} {I : T → Type u₂}

/-- IX.5.4: the data of IX.5.1 for a pinching. -/
structure IsPinching
    (D : DescentGroupData.{w, max u₁ u₂, max u₁ u₂, v₁, v₂} PUnit (PinchEdge I) (PinchTriple I)) :
    Prop where
  q₂₁_none : D.q₂₁ none = none
  q₃₂_none : D.q₃₂ none = none
  q₃₁_none : D.q₃₁ none = none
  q₂₁_some (s : T) (x y z : I s) : D.q₂₁ (some ⟨s, x, y, z⟩) = pinchEdge s x y
  q₃₂_some (s : T) (x y z : I s) : D.q₃₂ (some ⟨s, x, y, z⟩) = pinchEdge s y z
  q₃₁_some (s : T) (x y z : I s) : D.q₃₁ (some ⟨s, x, y, z⟩) = pinchEdge s x z
  f_none (x : D.Q none) : (D.f₁ none x : D.P PUnit.unit) = D.f₂ none x
  f₁_some (j) (x : D.Q (some j)) : D.f₁ (some j) x = 1
  f₂_some (j) (x : D.Q (some j)) : D.f₂ (some j) x = 1
  a₁ (t) : D.a₁ t = 1
  a₂ (t) : D.a₂ t = 1
  a₃ (t) : D.a₃ t = 1

namespace IsPinching

variable {D : DescentGroupData.{w, max u₁ u₂, max u₁ u₂, v₁, v₂} PUnit (PinchEdge I)
  (PinchTriple I)} (hD : D.IsPinching) (c : ∀ s, I s)

include hD in
lemma triangle' (t) : D.edge (D.q₃₁ t) = D.edge (D.q₃₂ t) * D.edge (D.q₂₁ t) := by
  have h := D.triangle t
  rwa [hD.a₁, hD.a₂, hD.a₃, map_one, one_mul, mul_one, mul_one] at h

include hD in
lemma edge_none : D.edge none = 1 := by
  have h := hD.triangle' none
  rw [hD.q₂₁_none, hD.q₃₂_none, hD.q₃₁_none] at h
  exact (mul_eq_left.mp h.symm)

include hD in
lemma edge_mul_edge (s : T) (x y z : I s) :
    D.edge (pinchEdge s y z) * D.edge (pinchEdge s x y) = D.edge (pinchEdge s x z) := by
  have h := hD.triangle' (some ⟨s, x, y, z⟩)
  rw [hD.q₂₁_some, hD.q₃₂_some, hD.q₃₁_some] at h
  exact h.symm

variable (D) in
/-- The free product of `π₁(S')` and of the free group on the `g_x`. -/
abbrev Coprod : Type _ := Monoid.Coprod (D.P PUnit.unit) (FreeGroup (PinchGen I c))

open Classical in
variable (D) in
/-- The generator attached to a point of a fibre (`1` for the chosen point). -/
noncomputable def gen (s : T) (x : I s) : Coprod D c :=
  if h : x = c s then 1 else Monoid.Coprod.inr (FreeGroup.of ⟨s, x, h⟩)

@[simp]
lemma gen_self (s : T) : gen D c s (c s) = 1 := by simp [gen]

lemma gen_of_ne {s : T} {x : I s} (h : x ≠ c s) :
    gen D c s x = Monoid.Coprod.inr (FreeGroup.of ⟨s, x, h⟩) := by simp [gen, h]

variable (D) in
/-- The element `g_{xy} = g_y g_x⁻¹`. -/
noncomputable def edgeVal : PinchEdge I → Coprod D c
  | none => 1
  | some ⟨s, p⟩ => gen D c s p.1.2 * (gen D c s p.1.1)⁻¹

lemma edgeVal_pinchEdge (s : T) (x y : I s) :
    edgeVal D c (pinchEdge s x y) = gen D c s y * (gen D c s x)⁻¹ := by
  by_cases h : x = y
  · subst h
    simp [edgeVal]
  · rw [pinchEdge_of_ne h]
    rfl

/-- The homomorphism from the group of IX.5.1 to the free product. -/
noncomputable def toCoprod : D.Grp →* Coprod D c :=
  lift (fun _ ↦ Monoid.Coprod.inl) (edgeVal D c)
    (fun e x ↦ by
      rcases e with - | j
      · change 1 * Monoid.Coprod.inl (D.f₁ none x : D.P PUnit.unit) =
          Monoid.Coprod.inl (D.f₂ none x : D.P PUnit.unit) * 1
        rw [hD.f_none, one_mul, mul_one]
      · rw [hD.f₁_some, hD.f₂_some, map_one, one_mul, mul_one])
    (fun s ↦ by obtain rfl : s = D.base := Subsingleton.elim _ _; rfl)
    (fun t ↦ by
      rw [hD.a₁, hD.a₂, hD.a₃, map_one, one_mul, mul_one, mul_one]
      rcases t with - | ⟨s, x, y, z⟩
      · rw [hD.q₂₁_none, hD.q₃₂_none, hD.q₃₁_none]
        exact (one_mul _).symm
      · rw [hD.q₂₁_some, hD.q₃₂_some, hD.q₃₁_some, edgeVal_pinchEdge, edgeVal_pinchEdge,
          edgeVal_pinchEdge]
        group)

lemma toCoprod_vertex (x : D.P PUnit.unit) :
    hD.toCoprod c (D.vertex PUnit.unit x) = Monoid.Coprod.inl x :=
  lift_vertex ..

lemma toCoprod_edge (e : PinchEdge I) : hD.toCoprod c (D.edge e) = edgeVal D c e :=
  lift_edge ..

variable (D) in
/-- The homomorphism from the free product to the group of IX.5.1. -/
noncomputable def ofCoprod : Coprod D c →* D.Grp :=
  Monoid.Coprod.lift (D.vertex PUnit.unit)
    (FreeGroup.lift fun i ↦ D.edge (pinchEdge i.1 (c i.1) i.2.1))

lemma ofCoprod_inl (x : D.P PUnit.unit) :
    ofCoprod D c (Monoid.Coprod.inl x) = D.vertex PUnit.unit x := by simp [ofCoprod]

include hD in
lemma ofCoprod_gen (s : T) (x : I s) :
    ofCoprod D c (gen D c s x) = D.edge (pinchEdge s (c s) x) := by
  by_cases h : x = c s
  · subst h
    rw [gen_self, map_one, pinchEdge_self, hD.edge_none]
  · rw [gen_of_ne c h]
    simp [ofCoprod]

/-- **IX.5.4**, the group theory: the group of IX.5.1 is the free product of `π₁(S')` and of the
free group on the points of the fibres different from the chosen ones. -/
noncomputable def equiv : D.Grp ≃* Coprod D c :=
  MonoidHom.toMulEquiv (hD.toCoprod c) (ofCoprod D c)
    (hom_ext
      (fun s x ↦ by
        change ofCoprod D c (hD.toCoprod c (D.vertex PUnit.unit x)) = _
        rw [toCoprod_vertex, ofCoprod_inl]
        rfl)
      (fun e ↦ by
        change ofCoprod D c (hD.toCoprod c (D.edge e)) = D.edge e
        rw [toCoprod_edge]
        rcases e with - | ⟨s, ⟨x, y⟩, h⟩
        · exact (map_one _).trans hD.edge_none.symm
        · change ofCoprod D c (gen D c s y * (gen D c s x)⁻¹) = _
          rw [map_mul, map_inv, hD.ofCoprod_gen, hD.ofCoprod_gen, ← hD.edge_mul_edge s (c s) x y,
            mul_inv_cancel_right, pinchEdge_of_ne h]))
    (by
      ext x
      · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ofCoprod_inl, toCoprod_vertex]
      · obtain ⟨s, x, hx⟩ := x
        change hD.toCoprod c (ofCoprod D c (Monoid.Coprod.inr (FreeGroup.of ⟨s, x, hx⟩))) = _
        rw [← gen_of_ne c hx, hD.ofCoprod_gen, toCoprod_edge, edgeVal_pinchEdge, gen_self, inv_one,
          mul_one, gen_of_ne c hx]
        rfl)

lemma equiv_vertex (x : D.P PUnit.unit) :
    hD.equiv c (D.vertex PUnit.unit x) = Monoid.Coprod.inl x :=
  hD.toCoprod_vertex c x

lemma equiv_symm_inl (x : D.P PUnit.unit) :
    (hD.equiv c).symm (Monoid.Coprod.inl x) = D.vertex PUnit.unit x :=
  ofCoprod_inl c x

lemma equiv_symm_inr (i : PinchGen I c) :
    (hD.equiv c).symm (Monoid.Coprod.inr (FreeGroup.of i)) =
      D.edge (pinchEdge i.1 (c i.1) i.2.1) := by
  change ofCoprod D c (Monoid.Coprod.inr (FreeGroup.of i)) = _
  simp [ofCoprod]

end IsPinching

end DescentGroupData

/-- A group of Galois type only depends on the group `G` with its homomorphisms from the `P i` up to
isomorphism. -/
lemma IsGaloisTypeCompletion.of_mulEquiv {I : Type*} {P : I → Type*} [∀ i, Group (P i)]
    [∀ i, TopologicalSpace (P i)] {G G' : Type*} [Group G] [Group G'] {ι : ∀ i, P i →* G}
    {Q : Type*} [Group Q] [TopologicalSpace Q] {η : G →* Q} (hη : IsGaloisTypeCompletion ι η)
    (e : G ≃* G') {ι' : ∀ i, P i →* G'} (h : ∀ i x, e (ι i x) = ι' i x) :
    IsGaloisTypeCompletion ι' (η.comp e.symm.toMonoidHom) := by
  have h' (i) : e.toMonoidHom.comp (ι i) = ι' i := MonoidHom.ext (h i)
  have h'' (i) : (η.comp e.symm.toMonoidHom).comp (ι' i) = η.comp (ι i) := by
    ext x
    simp [← h]
  refine ⟨?_, fun i ↦ ?_, fun {N} hN ↦ ?_⟩
  · have := hη.denseRange
    rwa [DenseRange, MonoidHom.coe_comp, Set.range_comp,
      show Set.range e.symm.toMonoidHom = Set.univ from e.symm.surjective.range_eq,
      Set.image_univ]
  · rw [h'']
    exact hη.continuous_comp i
  · have hN' : IsAdmissible ι (N.comap e.toMonoidHom) :=
      { normal := have := hN.normal; inferInstance
        finiteIndex := ⟨by
          rw [Subgroup.index_comap_of_surjective _ e.surjective]
          exact hN.finiteIndex.index_ne_zero⟩
        isOpen_comap := fun i ↦ by
          rw [Subgroup.comap_comap, h']
          exact hN.isOpen_comap i }
    obtain ⟨U, hU, hUo, hle⟩ := hη.exists_comap_le hN'
    refine ⟨U, hU, hUo, fun g hg ↦ ?_⟩
    have : e.symm g ∈ N.comap e.toMonoidHom := hle hg
    simpa using this

end SGA.SGA1.ExposeIX
