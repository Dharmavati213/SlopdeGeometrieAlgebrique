/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.StratumChartExists

/-!
# SGA 1, Exposé XIII, 2.4 2): torsors given by finitely many sections

Let `G` be a sheaf of groups on a scheme `Z`, and `D ⟶ Z` an étale covering.

* `CocycleChart`: a subgroup `S` of `G(D)`, and a set `L` of endomorphisms of `D`, such that each germ of a map to `D` is given by exactly one element
  of `L`.
* `CocycleChart.exists_torsor`: a family of elements of `S`, indexed by `L`, which satisfies the cocycle condition, is the family of differences of a torsor.
* `nonempty_iso_of_diff_endo`: two torsors with a section over `D` are isomorphic, if the differences given by `L` agree.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (section_eq_of_local existsUnique_section_of_cover subsingleton_obj_of_isEmpty)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {Z : Scheme.{u}} {G : Z.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf Z.smallEtaleTopology (G ⋙ forget GrpCat)) {D : Z.Etale}

/-- Each germ of a map to `D` is given by an element of `L`. -/
def IsCoveredByEndos (L : Set (D ⟶ D)) : Prop :=
  ∀ ⦃T : Z.Etale⦄ (a b : T ⟶ D) (t : T.left), ∃ l ∈ L, ∃ (T' : Z.Etale) (c : T' ⟶ T), t ∈ Set.range c.left ∧ c ≫ b = c ≫ a ≫ l

section Iso

/-- A difference over the composite of two endomorphisms. -/
lemma diff_comp (P : Torsor Z.smallEtaleTopology G) (σ : P.obj.obj (op D)) (l l' : D ⟶ D) :
    P.diff (P.obj.map (l ≫ l').op σ) σ = P.diff (P.obj.map l.op σ) σ * G.map l.op (P.diff (P.obj.map l'.op σ) σ) := by
  rw [P.map_diff, ← Functor.map_comp_apply, ← op_comp, P.diff_mul_diff]

include hG in
/-- Two torsors with a section over a covering `D` are isomorphic, if the differences given by the endomorphisms of `D` agree. -/
lemma nonempty_iso_of_diff_endo (hD : Surjective D.hom) {L : Set (D ⟶ D)} (hL : IsCoveredByEndos L) {P Q : Torsor Z.smallEtaleTopology G}
    (σ : P.obj.obj (op D)) (τ : Q.obj.obj (op D)) (h : ∀ l ∈ L, P.diff (P.obj.map l.op σ) σ = Q.diff (Q.obj.map l.op τ) τ) : Nonempty (P ≅ Q) := by
  refine Scheme.SectionMap.nonempty_iso_of_diff_eq (Scheme.SectionMap.coversTop_of_surjective hD) σ τ fun T a b ↦ ?_
  refine section_eq_of_local (groupSheaf hG) fun t ↦ ?_
  obtain ⟨l, hl, T', c, ⟨t', ht'⟩, hc⟩ := hL a b t
  refine ⟨T', c, t', ht', ?_⟩
  have e (R : Torsor Z.smallEtaleTopology G) (ρ : R.obj.obj (op D)) : G.map c.op (R.diff (R.obj.map b.op ρ) (R.obj.map a.op ρ)) =
      G.map (c ≫ a).op (R.diff (R.obj.map l.op ρ) ρ) := by
    rw [R.map_diff, R.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp, hc,
      Category.assoc]
  exact (e P σ).trans ((congrArg _ (h l hl)).trans (e Q τ).symm)

end Iso

variable (G D) in
/-- A subgroup `S` of `G(D)`, whose elements are known by each germ, and a set `L` of endomorphisms of `D` which represent each germ of a map to `D` exactly
once. -/
structure CocycleChart where
  /-- The sections. -/
  S : Subgroup (G.obj (op D))
  /-- The endomorphisms. -/
  L : Set (D ⟶ D)
  cover : IsCoveredByEndos L
  uniq : ∀ ⦃T : Z.Etale⦄ (a : T ⟶ D), Nonempty T.left → ∀ l ∈ L, ∀ l' ∈ L, a ≫ l = a ≫ l' → l = l'
  sep : ∀ ⦃T : Z.Etale⦄ (a : T ⟶ D), Nonempty T.left → ∀ s ∈ S, ∀ s' ∈ S, G.map a.op s = G.map a.op s' → s = s'
  map_mem : ∀ l ∈ L, ∀ s ∈ S, G.map l.op s ∈ S
  comp_mem : ∀ l ∈ L, ∀ l' ∈ L, l ≫ l' ∈ L

namespace CocycleChart

variable (C : CocycleChart G D)

/-- The cocycle condition. -/
def IsCocycle (c : C.L → C.S) : Prop :=
  ∀ l l' : C.L, (c ⟨l.1 ≫ l'.1, C.comp_mem _ l.2 _ l'.2⟩ : G.obj (op D)) = c l * G.map l.1.op (c l' : G.obj (op D))

/-- Two families which differ by an element of `S`. -/
def AreCohomologous (c c' : C.L → C.S) : Prop :=
  ∃ d : C.S, ∀ l : C.L, (c l : G.obj (op D)) * G.map l.1.op (d : G.obj (op D)) = d * (c' l : G.obj (op D))

include hG in
/-- The value of a family at two points of `D`. -/
lemma existsUnique_value (c : C.L → C.S) {T : Z.Etale} (a b : T ⟶ D) : ∃! y : G.obj (op T), ∀ (N : Z.Etale) (k : N ⟶ T) (l : C.L),
    k ≫ b = k ≫ a ≫ l.1 → G.map k.op y = G.map (k ≫ a).op (c l : G.obj (op D)) := by
  let ι := {x : (Σ N : Z.Etale, N ⟶ T) × C.L // x.1.2 ≫ b = x.1.2 ≫ a ≫ x.2.1}
  obtain ⟨y, hy, hu⟩ := existsUnique_section_of_cover (groupSheaf hG) T (fun x : ι ↦ x.1.1.1) (fun x ↦ x.1.1.2) (fun t ↦ by
      obtain ⟨l, hl, T', k, ⟨t', ht'⟩, hk⟩ := C.cover a b t
      exact ⟨⟨(⟨T', k⟩, ⟨l, hl⟩), hk⟩, t', ht'⟩) (fun x ↦ G.map (x.1.1.2 ≫ a).op (c x.1.2 : G.obj (op D))) (by
      rintro ⟨⟨⟨N, k⟩, l⟩, hk⟩ ⟨⟨⟨N', k'⟩, l'⟩, hk'⟩ M p q hpq
      change p ≫ k = q ≫ k' at hpq
      by_cases hM : Nonempty M.left
      · have hll : l = l' := Subtype.ext (C.uniq (p ≫ k ≫ a) hM _ l.2 _ l'.2 (by
          have h₁ : (p ≫ k) ≫ b = (p ≫ k) ≫ a ≫ l.1 := by rw [Category.assoc, Category.assoc, hk]
          have h₂ : (q ≫ k') ≫ b = (q ≫ k') ≫ a ≫ l'.1 := by rw [Category.assoc, Category.assoc, hk']
          rw [hpq, h₂] at h₁
          rw [← hpq] at h₁
          simpa only [Category.assoc] using h₁.symm))
        subst hll
        change G.map p.op (G.map (k ≫ a).op _) = G.map q.op (G.map (k' ≫ a).op _)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, reassoc_of% hpq]
      · have hMe : IsEmpty M.left := not_nonempty_iff.1 hM
        exact (subsingleton_obj_of_isEmpty (groupSheaf hG) (Z := M)).elim _ _)
  exact ⟨y, fun N k l hk ↦ hy ⟨(⟨N, k⟩, l), hk⟩, fun y' hy' ↦ hu y' fun x ↦ hy' _ _ _ x.2⟩

/-- The value of a family at two points of `D`. -/
noncomputable def value (c : C.L → C.S) {T : Z.Etale} (a b : T ⟶ D) : G.obj (op T) := (C.existsUnique_value hG c a b).choose

lemma map_value (c : C.L → C.S) {T : Z.Etale} (a b : T ⟶ D) {N : Z.Etale} (k : N ⟶ T) (l : C.L) (hk : k ≫ b = k ≫ a ≫ l.1) :
    G.map k.op (C.value hG c a b) = G.map (k ≫ a).op (c l : G.obj (op D)) :=
  (C.existsUnique_value hG c a b).choose_spec.1 N k l hk

/-- The value at two points which differ by an element of `L`. -/
lemma value_eq (c : C.L → C.S) (l : C.L) : C.value hG c (𝟙 D) l.1 = (c l : G.obj (op D)) := by
  have h := C.map_value hG c (𝟙 D) l.1 (𝟙 D) l (by rw [Category.id_comp, Category.id_comp])
  rw [op_id, Functor.map_id_apply, Category.id_comp, op_id, Functor.map_id_apply] at h
  exact h

/-- The cocycle given by a family. -/
noncomputable def oneCocycle {c : C.L → C.S} (hc : C.IsCocycle c) : PresheafOfGroups.OneCocycle G (fun _ : PUnit.{1} ↦ D) where
  ev _ _ _ a b := C.value hG c a b
  ev_precomp _ _ T T' φ a b := by
    refine (C.existsUnique_value hG c (φ ≫ a) (φ ≫ b)).unique (fun N k l hk ↦ ?_) (C.existsUnique_value hG c (φ ≫ a) (φ ≫ b)).choose_spec.1
    rw [← Functor.map_comp_apply, ← op_comp, C.map_value hG c a b (k ≫ φ) l (by simpa only [Category.assoc] using hk), Category.assoc]
  ev_trans _ _ _ T a b d := by
    refine section_eq_of_local (groupSheaf hG) fun t ↦ ?_
    obtain ⟨l, hl, T₁, k₁, ⟨t₁, ht₁⟩, hk₁⟩ := C.cover a b t
    obtain ⟨l', hl', T₂, k₂, ⟨t₂, ht₂⟩, hk₂⟩ := C.cover (k₁ ≫ b) (k₁ ≫ d) t₁
    have e₁ : (k₂ ≫ k₁) ≫ b = (k₂ ≫ k₁) ≫ a ≫ l := by rw [Category.assoc, hk₁, Category.assoc]
    have e₂ : (k₂ ≫ k₁) ≫ d = (k₂ ≫ k₁) ≫ b ≫ l' := by simpa only [Category.assoc] using hk₂
    have e₃ : (k₂ ≫ k₁) ≫ d = (k₂ ≫ k₁) ≫ a ≫ l ≫ l' := by
      rw [e₂, ← Category.assoc, e₁]
      simp only [Category.assoc]
    refine ⟨T₂, k₂ ≫ k₁, t₂, ?_, ?_⟩
    · exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg k₁.left ht₂).trans ht₁)
    · change G.map (k₂ ≫ k₁).op (_ * _) = G.map (k₂ ≫ k₁).op _
      rw [map_mul, C.map_value hG c a b _ ⟨l, hl⟩ e₁, C.map_value hG c b d _ ⟨l', hl'⟩ e₂,
        C.map_value hG c a d _ ⟨l ≫ l', C.comp_mem l hl l' hl'⟩ e₃, hc ⟨l, hl⟩ ⟨l', hl'⟩, map_mul, e₁, ← Category.assoc, op_comp (f := (k₂ ≫ k₁) ≫ a),
        Functor.map_comp_apply]

include hG in
/-- A family which satisfies the cocycle condition is the family of differences of a torsor. -/
theorem exists_torsor (hD : Surjective D.hom) {c : C.L → C.S} (hc : C.IsCocycle c) : ∃ (P : Torsor Z.smallEtaleTopology G) (σ : P.obj.obj (op D)),
    ∀ l : C.L, P.diff (P.obj.map l.1.op σ) σ = (c l : G.obj (op D)) := by
  let γ := C.oneCocycle hG hc
  have hU := Scheme.SectionMap.coversTop_of_surjective hD
  refine ⟨γ.torsor hG hU, γ.torsorSection hG hU PUnit.unit, fun l ↦ ?_⟩
  have h := γ.torsor_cocycle_ev hG hU PUnit.unit PUnit.unit (𝟙 D) l.1
  rw [Torsor.cocycle_ev, op_id, Functor.map_id_apply] at h
  exact h.trans (C.value_eq hG c l)

include hG in
/-- The torsors of cohomologous families are isomorphic. -/
lemma nonempty_iso (hD : Surjective D.hom) {c c' : C.L → C.S} (h : C.AreCohomologous c c') {P P' : Torsor Z.smallEtaleTopology G}
    {σ : P.obj.obj (op D)} {σ' : P'.obj.obj (op D)} (hP : ∀ l : C.L, P.diff (P.obj.map l.1.op σ) σ = (c l : G.obj (op D)))
    (hP' : ∀ l : C.L, P'.diff (P'.obj.map l.1.op σ') σ' = (c' l : G.obj (op D))) : Nonempty (P ≅ P') := by
  obtain ⟨d, hd⟩ := h
  refine nonempty_iso_of_diff_endo hG hD C.cover σ ((d : G.obj (op D)) • σ') fun l hl ↦ ?_
  rw [hP ⟨l, hl⟩, P'.map_smul', P'.diff_smul_left, P'.diff_smul_right, hP' ⟨l, hl⟩, eq_mul_inv_iff_mul_eq]
  exact hd ⟨l, hl⟩

end CocycleChart

end SGA.SGA1.ExposeXIII
