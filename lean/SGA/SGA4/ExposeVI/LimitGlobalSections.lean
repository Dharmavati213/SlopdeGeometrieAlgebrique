/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.LimitSheaves

/-!
# SGA 4 VI 8.5.7: sections of a sheaf on the limit

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `Q : C ⥤ L`. The fibres have fibre products, the
functors `f^*` keep them, and every covering sieve of a fibre contains a finite covering family.

Let `G` be a sheaf on the total site. Then the presheaf `Q_! G` is already a sheaf (`isSheaf_lan`). So the sections of
`Q^* G` over `Q(X)` are the colimit of the `G(X')`, over the cartesian arrows `X' ⟶ X`. This is 8.5.7.2 of SGA, where `X` is
an object of the site. The colimit is described by its elements: see `exists_cartesianElement` and `cartesianElement_eq_iff`.
-/

universe w v₁ u₁

open CategoryTheory Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} [Category.{v₁} I] {C : Type w} [SmallCategory C] {p : C ⥤ I} {L : Type w} [SmallCategory L]
  (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)] (G : Cᵒᵖ ⥤ Type w)

section Elements

/-- The element of `(Q_! G)(Q X)` given by a cartesian arrow `t : X' ⟶ X` and an element of `G(X')`. -/
noncomputable def cartesianElement {X' X : C} (t : X' ⟶ X) (ht : cartesianArrows p t) (s : G.obj (op X')) :
    (Q.op.lan.obj G).obj (op (Q.obj X)) :=
  have := Localization.inverts Q (cartesianArrows p) t ht
  Q.lanElement G (inv (Q.map t)) s

/-- A smaller cartesian arrow gives the same element. -/
theorem cartesianElement_comp {X'' X' X : C} (w : X'' ⟶ X') (t : X' ⟶ X) (ht : cartesianArrows p t)
    (hwt : cartesianArrows p (w ≫ t)) (s : G.obj (op X')) :
    cartesianElement Q G (w ≫ t) hwt (G.map w.op s) = cartesianElement Q G t ht s := by
  have h1 := Localization.inverts Q (cartesianArrows p) t ht
  have h2 := Localization.inverts Q (cartesianArrows p) _ hwt
  rw [cartesianElement, cartesianElement, ← Q.lanElement_comp]
  congr 1
  rw [IsIso.inv_comp_eq, IsIso.eq_comp_inv, Q.map_comp]

theorem cartesianElement_congr {X' X : C} {t t' : X' ⟶ X} (e : t = t') (ht : cartesianArrows p t)
    (ht' : cartesianArrows p t') (s : G.obj (op X')) : cartesianElement Q G t ht s = cartesianElement Q G t' ht' s := by
  subst e
  rfl

/-- The restriction of an element along an arrow. -/
theorem map_cartesianElement {X' X Y' Y : C} (t : X' ⟶ X) (ht : cartesianArrows p t) (r : Y' ⟶ Y)
    (hr : cartesianArrows p r) (f : Y ⟶ X) (f' : Y' ⟶ X') (e : f' ≫ t = r ≫ f) (s : G.obj (op X')) :
    (Q.op.lan.obj G).map (Q.map f).op (cartesianElement Q G t ht s) = cartesianElement Q G r hr (G.map f'.op s) := by
  have h1 := Localization.inverts Q (cartesianArrows p) t ht
  have h2 := Localization.inverts Q (cartesianArrows p) r hr
  rw [cartesianElement, cartesianElement, Q.map_lanElement, ← Q.lanElement_comp]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, ← Q.map_comp, ← Q.map_comp, e]

variable [p.IsFibered] [IsCofiltered I]

/-- VI.8.5.7.2, first half: every element of `(Q_! G)(Q X)` comes from a cartesian arrow. -/
theorem exists_cartesianElement {X : C} (x : (Q.op.lan.obj G).obj (op (Q.obj X))) :
    ∃ (X' : C) (t : X' ⟶ X) (ht : cartesianArrows p t) (s : G.obj (op X')), x = cartesianElement Q G t ht s := by
  obtain ⟨Z, a, s, rfl⟩ := Q.exists_lanElement G x
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) a
  have hs := Localization.inverts Q (cartesianArrows p) φ.s φ.hs
  have h1 : Q.map φ.s ≫ a = Q.map φ.f := by
    rw [hφ]
    exact φ.map_s_comp_map Q _
  refine ⟨φ.X', φ.s, φ.hs, G.map φ.f.op s, ?_⟩
  rw [cartesianElement, ← Q.lanElement_comp]
  exact congrArg (fun k => Q.lanElement G k s) ((IsIso.eq_inv_comp _).2 h1)

omit [IsCofiltered I] in
/-- Two arrows over the same arrow of the base, with the same composite with a cartesian arrow, are equal. -/
theorem eq_of_comp_cartesian {Z X' X : C} {t : X' ⟶ X} (ht : cartesianArrows p t) {w w' : Z ⟶ X'}
    (hp : p.map w = p.map w') (h : w ≫ t = w' ≫ t) : w = w' :=
  (existsUnique_factor_cartesianArrow p t ht (w ≫ t) (p.map w) (p.map_comp _ _)).unique ⟨rfl, rfl⟩ ⟨hp.symm, h.symm⟩

/-- VI.8.5.7.2, second half: two elements of `G(X')` give the same element of `(Q_! G)(Q X)` iff they become equal on a
smaller cartesian arrow. -/
theorem cartesianElement_eq_iff {X' X : C} (t : X' ⟶ X) (ht : cartesianArrows p t) (s s' : G.obj (op X')) :
    cartesianElement Q G t ht s = cartesianElement Q G t ht s' ↔
      ∃ (X'' : C) (w : X'' ⟶ X'), cartesianArrows p w ∧ G.map w.op s = G.map w.op s' := by
  constructor
  · intro h
    have hflat : RepresentablyFlat Q := representablyFlat_of_fractions (cartesianArrows p) Q
    have hflat' := Functor.isCoveringFlat_of_representablyFlat Q ⊥
    have ht' := Localization.inverts Q (cartesianArrows p) t ht
    obtain ⟨Z, q₁, q₂, c, hc₁, hc₂, hs⟩ := GrothendieckTopology.HoldsLocally.of_bot (hflat'.lanElement_eq h)
    rw [Category.id_comp] at hc₁ hc₂
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) c
    have hφs := Localization.inverts Q (cartesianArrows p) φ.s φ.hs
    have h1 : Q.map φ.s ≫ c = Q.map φ.f := by
      rw [hφ]
      exact φ.map_s_comp_map Q _
    have key : ∀ q : Z ⟶ X', c ≫ Q.map q = inv (Q.map t) → Q.map φ.s = Q.map (φ.f ≫ q ≫ t) := by
      intro q hq
      rw [Q.map_comp, Q.map_comp, ← h1, Category.assoc, reassoc_of% hq]
      simp
    obtain ⟨Y₁, w₁, hw₁, e₁⟩ := (MorphismProperty.map_eq_iff_precomp Q (cartesianArrows p) _ _).1 (key q₁ hc₁)
    obtain ⟨Y₂, w₂, hw₂, e₂⟩ := (MorphismProperty.map_eq_iff_precomp Q (cartesianArrows p) _ _).1
      ((congrArg (fun k => Q.map w₁ ≫ k) (key q₂ hc₂)).trans (Q.map_comp _ _).symm |> fun h => (Q.map_comp _ _).trans h)
    -- The two arrows to `X'` have the same composite with `t`. Make them lie over the same arrow of the base.
    obtain ⟨a₁, ha₁'⟩ : ∃ a : Y₂ ⟶ X', a = (w₂ ≫ w₁ ≫ φ.f) ≫ q₁ := ⟨_, rfl⟩
    obtain ⟨a₂, ha₂'⟩ : ∃ a : Y₂ ⟶ X', a = (w₂ ≫ w₁ ≫ φ.f) ≫ q₂ := ⟨_, rfl⟩
    have ha₁ : a₁ ≫ t = w₂ ≫ w₁ ≫ φ.s := by
      rw [ha₁', e₁]
      simp only [Category.assoc]
    have ha₂ : a₂ ≫ t = w₂ ≫ w₁ ≫ φ.s := by
      rw [ha₂', e₂]
      simp only [Category.assoc]
    obtain ⟨Y₃, r, hr, hrc, hre⟩ := exists_cartesianArrow p (IsCofiltered.eqHom (p.map a₁) (p.map a₂))
    have hp : p.map (r ≫ a₁) = p.map (r ≫ a₂) := by
      rw [p.map_comp, p.map_comp, hre, Category.assoc, Category.assoc, IsCofiltered.eq_condition]
    have hra : r ≫ a₁ = r ≫ a₂ :=
      eq_of_comp_cartesian ht hp (by rw [Category.assoc, Category.assoc, ha₁, ha₂])
    refine ⟨Y₃, r ≫ a₁, ?_, ?_⟩
    · -- It is cartesian, since its composite with `t` is.
      have hc : cartesianArrows p ((r ≫ a₁) ≫ t) := by
        rw [Category.assoc, ha₁]
        exact (cartesianArrows p).comp_mem _ _ hrc ((cartesianArrows p).comp_mem _ _ hw₂
          ((cartesianArrows p).comp_mem _ _ hw₁ φ.hs))
      have ht2 : p.IsCartesian (p.map t) t := ht
      have hc2 : p.IsCartesian (p.map (r ≫ a₁) ≫ p.map t) ((r ≫ a₁) ≫ t) := by
        rw [← p.map_comp]
        exact hc
      have hl : p.IsHomLift (p.map (r ≫ a₁)) (r ≫ a₁) := IsHomLift.map p _
      have hs1 : p.IsStronglyCartesian (p.map t) t := inferInstance
      have hs2 : p.IsStronglyCartesian (p.map (r ≫ a₁) ≫ p.map t) ((r ≫ a₁) ≫ t) := inferInstance
      have hs3 : p.IsStronglyCartesian (p.map (r ≫ a₁)) (r ≫ a₁) :=
        IsStronglyCartesian.of_comp p (g := p.map t) (ψ := t)
      exact (inferInstance : p.IsCartesian (p.map (r ≫ a₁)) (r ≫ a₁))
    · have e1 : G.map (r ≫ a₁).op s = G.map (r ≫ w₂ ≫ w₁ ≫ φ.f).op (G.map q₁.op s) := by
        rw [← Functor.map_comp_apply, ← op_comp, ha₁', Category.assoc r]
      have e2 : G.map (r ≫ a₂).op s' = G.map (r ≫ w₂ ≫ w₁ ≫ φ.f).op (G.map q₂.op s') := by
        rw [← Functor.map_comp_apply, ← op_comp, ha₂', Category.assoc r]
      rw [e1, hs, ← e2, hra]
  · rintro ⟨X'', w, hw, h⟩
    have hwt : cartesianArrows p (w ≫ t) := (cartesianArrows p).comp_mem _ _ hw ht
    rw [← cartesianElement_comp Q G w t ht hwt s, h, cartesianElement_comp]

end Elements

/-! ### The sheaf property -/

section Sheaf

variable [p.IsFibered] [IsCofiltered I] (A : FibredSite p)

omit [p.IsFibered] in
/-- Finitely many arrows with the same target have a common refinement. -/
theorem exists_common_refinement {ι : Type} [Finite ι] {i : I} (j : ι → I) (γ : ∀ k, j k ⟶ i) :
    ∃ (m : I) (α : m ⟶ i) (β : ∀ k, m ⟶ j k), ∀ k, β k ≫ γ k = α := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image fun k => Over.mk (γ k))
  have hS' : ∀ k, Nonempty (S ⟶ Over.mk (γ k)) := fun k => hS (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact ⟨S.left, S.hom, fun k => (hS' k).some.left, fun k => Over.w (hS' k).some⟩

omit [IsCofiltered I] in
/-- An arrow factors through a cartesian arrow, if this is true in the base. -/
theorem exists_factor_over {i m : I} {Z : Fiber p m} {X' : C} {Y : Fiber p i} (t : X' ⟶ Y.val) (ht : cartesianArrows p t)
    (γ : p.obj X' ⟶ i) (hγ : p.IsHomLift γ t) (β : m ⟶ p.obj X') (f : Z.val ⟶ Y.val) (hf : p.IsHomLift (β ≫ γ) f) :
    ∃ w : Z.val ⟶ X', w ≫ t = f := by
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨Y, rfl⟩ := Y
  have h1 : γ = p.map t := IsHomLift.eq_of_isHomLift p γ t
  have h2 : β ≫ γ = p.map f := IsHomLift.eq_of_isHomLift p (β ≫ γ) f
  obtain ⟨k, ⟨-, hk⟩, -⟩ := existsUnique_factor_cartesianArrow p t ht f β (by rw [← h2, h1])
  exact ⟨k, hk⟩

/-- Finitely many elements come from one stage. -/
theorem exists_common_stage {ι : Type} [Finite ι] {i : I} (Y : ι → Fiber p i)
    (e : ∀ k, (Q.op.lan.obj G).obj (op (Q.obj (Y k).val))) :
    ∃ (j : I) (α : j ⟶ i) (s : ∀ k, G.obj (op ((A.cleavage.pullback α).obj (Y k)).val)), ∀ k,
      e k = cartesianElement Q G (A.cleavage.transport α (Y k)) (cartesianArrows_transport A.cleavage α (Y k)) (s k) := by
  choose X' t ht s₀ hs using fun k => exists_cartesianElement (p := p) Q G (e k)
  choose γ hγ using fun k => FibredSite.exists_isHomLift (⟨X' k, rfl⟩ : Fiber p (p.obj (X' k))) (Y k) (t k)
  obtain ⟨m, α, β, hβ⟩ := exists_common_refinement (fun k => p.obj (X' k)) γ
  have h1 : ∀ k, p.IsHomLift (β k ≫ γ k) (A.cleavage.transport α (Y k)) := fun k => by
    rw [hβ k]
    exact (A.cleavage.transport_isCartesian α (Y k)).toIsHomLift
  choose w hw using fun k => exists_factor_over (t k) (ht k) (γ k) (hγ k) (β k) (A.cleavage.transport α (Y k)) (h1 k)
  refine ⟨m, α, fun k => G.map (w k).op (s₀ k), fun k => ?_⟩
  have h2 : cartesianArrows p (w k ≫ t k) := by
    rw [hw k]
    exact cartesianArrows_transport A.cleavage α (Y k)
  rw [hs k, ← cartesianElement_comp Q G (w k) (t k) (ht k) h2 (s₀ k)]
  exact cartesianElement_congr Q G (hw k) _ _ _

/-- Finitely many equalities hold at one stage. -/
theorem exists_common_equality {ι : Type} [Finite ι] {j : I} (W : ι → Fiber p j) {X : ι → C} (t : ∀ k, (W k).val ⟶ X k)
    (ht : ∀ k, cartesianArrows p (t k)) (s s' : ∀ k, G.obj (op (W k).val))
    (h : ∀ k, cartesianElement Q G (t k) (ht k) (s k) = cartesianElement Q G (t k) (ht k) (s' k)) :
    ∃ (m : I) (δ : m ⟶ j), ∀ k, G.map (A.cleavage.transport δ (W k)).op (s k) =
      G.map (A.cleavage.transport δ (W k)).op (s' k) := by
  choose X' w hw hs using fun k => (cartesianElement_eq_iff Q G (t k) (ht k) (s k) (s' k)).1 (h k)
  choose γ hγ using fun k => FibredSite.exists_isHomLift (⟨X' k, rfl⟩ : Fiber p (p.obj (X' k))) (W k) (w k)
  obtain ⟨m, δ, β, hβ⟩ := exists_common_refinement (fun k => p.obj (X' k)) γ
  have h1 : ∀ k, p.IsHomLift (β k ≫ γ k) (A.cleavage.transport δ (W k)) := fun k => by
    rw [hβ k]
    exact (A.cleavage.transport_isCartesian δ (W k)).toIsHomLift
  choose u hu using fun k => exists_factor_over (w k) (hw k) (γ k) (hγ k) (β k) (A.cleavage.transport δ (W k)) (h1 k)
  refine ⟨m, δ, fun k => ?_⟩
  rw [← hu k, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hs k]

omit [p.IsFibered] [IsCofiltered I] in
/-- The functors `f^*` keep covering families. -/
theorem ofArrows_pullback_mem {ι : Type} {i j : I} (α : j ⟶ i) {X : Fiber p i} (Y : ι → Fiber p i) (g : ∀ k, Y k ⟶ X)
    (hg : Sieve.ofArrows Y g ∈ A.topology i X) :
    Sieve.ofArrows (fun k => (A.cleavage.pullback α).obj (Y k)) (fun k => (A.cleavage.pullback α).map (g k)) ∈
      A.topology j ((A.cleavage.pullback α).obj X) := by
  refine (A.topology j).superset_covering ?_ ((A.coverPreserving α).cover_preserve hg)
  rintro Z f ⟨V, v, b, hv, rfl⟩
  obtain ⟨k, c, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hv
  rw [Functor.map_comp, ← Category.assoc]
  exact Sieve.downward_closed _ (Sieve.ofArrows_mk (fun k => (A.cleavage.pullback α).obj (Y k))
    (fun k => (A.cleavage.pullback α).map (g k)) k) _

omit [p.IsFibered] [IsCofiltered I] in
/-- A naturality square for a presheaf on `C`. -/
theorem map_transport_map {i j : I} (δ : j ⟶ i) {X Y : Fiber p i} (g : Y ⟶ X) (s : G.obj (op X.val)) :
    G.map ((A.cleavage.pullback δ).map g).val.op (G.map (A.cleavage.transport δ X).op s) =
      G.map (A.cleavage.transport δ Y).op (G.map g.val.op s) := by
  refine (FibredSite.presheaf_map_map G ((A.cleavage.pullback δ).map g).val (A.cleavage.transport δ X) s).trans
    (Eq.trans ?_ (FibredSite.presheaf_map_map G _ _ s).symm)
  exact congrArg (fun r : ((A.cleavage.pullback δ).obj Y).val ⟶ X.val => G.map r.op s) (A.cleavage.transport_natural δ g)

omit [p.IsFibered] [IsCofiltered I] in
/-- The restriction of an element that is given at the stage `α`. -/
theorem map_cartesianElement_transport {i j : I} (α : j ⟶ i) {X Y : Fiber p i} (g : Y ⟶ X)
    (s : G.obj (op ((A.cleavage.pullback α).obj X).val)) :
    (Q.op.lan.obj G).map (Q.map g.val).op (cartesianElement Q G (A.cleavage.transport α X)
      (cartesianArrows_transport A.cleavage α X) s) = cartesianElement Q G (A.cleavage.transport α Y)
        (cartesianArrows_transport A.cleavage α Y) (G.map ((A.cleavage.pullback α).map g).val.op s) :=
  map_cartesianElement Q G _ _ _ _ _ _ (A.cleavage.transport_natural α g) s

variable (hG : Presieve.IsSheaf A.totalTopology G)

include hG in
/-- Two elements that agree on a finite covering family are equal. -/
theorem eq_of_finite_covering {ι : Type} [Finite ι] {i : I} {X : Fiber p i} (Y : ι → Fiber p i) (g : ∀ k, Y k ⟶ X)
    (hg : Sieve.ofArrows Y g ∈ A.topology i X) (x x' : (Q.op.lan.obj G).obj (op (Q.obj X.val)))
    (h : ∀ k, (Q.op.lan.obj G).map (Q.map (g k).val).op x = (Q.op.lan.obj G).map (Q.map (g k).val).op x') : x = x' := by
  obtain ⟨j, α, s, hs⟩ := exists_common_stage Q G A (ι := Bool) (fun _ => X) (fun b => cond b x x')
  have hx : x = _ := hs true
  have hx' : x' = _ := hs false
  obtain ⟨m, δ, hδ⟩ := exists_common_equality Q G A (fun k => (A.cleavage.pullback α).obj (Y k))
    (fun k => A.cleavage.transport α (Y k)) (fun k => cartesianArrows_transport A.cleavage α (Y k))
    (fun k => G.map ((A.cleavage.pullback α).map (g k)).val.op (s true))
    (fun k => G.map ((A.cleavage.pullback α).map (g k)).val.op (s false)) (fun k => by
      rw [← map_cartesianElement_transport, ← map_cartesianElement_transport, ← hx, ← hx', h k])
  have hcov := ofArrows_pullback_mem A δ _ _ (ofArrows_pullback_mem A α Y g hg)
  have hsep : G.map (A.cleavage.transport δ ((A.cleavage.pullback α).obj X)).op (s true) =
      G.map (A.cleavage.transport δ ((A.cleavage.pullback α).obj X)).op (s false) := by
    refine (((A.isSheaf_totalTopology_iff G).1 hG m _ hcov).isSeparatedFor).ext ?_
    intro Z f hf
    obtain ⟨k, c, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    have h1 : ∀ b, G.map ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (g k))).val.op
        (G.map (A.cleavage.transport δ ((A.cleavage.pullback α).obj X)).op (s b)) =
        G.map (A.cleavage.transport δ ((A.cleavage.pullback α).obj (Y k))).op
          (G.map ((A.cleavage.pullback α).map (g k)).val.op (s b)) := fun b => map_transport_map G A δ _ _
    have h2 : ∀ z, G.map (c ≫ (A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (g k))).val.op z =
        G.map c.val.op (G.map ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (g k))).val.op z) := fun z =>
      (FibredSite.presheaf_map_map G c.val _ z).symm
    exact (h2 _).trans ((congrArg _ ((h1 true).trans ((hδ k).trans (h1 false).symm))).trans (h2 _).symm)
  have hc := (cartesianArrows p).comp_mem _ _ (cartesianArrows_transport A.cleavage δ ((A.cleavage.pullback α).obj X))
    (cartesianArrows_transport A.cleavage α X)
  rw [hx, hx', ← cartesianElement_comp Q G _ _ (cartesianArrows_transport A.cleavage α X) hc (s true), hsep,
    cartesianElement_comp]

include hG in
/-- Compatible elements on a finite covering family can be glued. -/
theorem exists_glue_finite_covering [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f)) {ι : Type} [Finite ι]
    {i : I} {X : Fiber p i} (Y : ι → Fiber p i) (g : ∀ k, Y k ⟶ X) (hg : Sieve.ofArrows Y g ∈ A.topology i X)
    (e : ∀ k, (Q.op.lan.obj G).obj (op (Q.obj (Y k).val)))
    (he : ∀ k l, (Q.op.lan.obj G).map (Q.map (pullback.fst (g k) (g l)).val).op (e k) =
      (Q.op.lan.obj G).map (Q.map (pullback.snd (g k) (g l)).val).op (e l)) :
    ∃ x : (Q.op.lan.obj G).obj (op (Q.obj X.val)), ∀ k, (Q.op.lan.obj G).map (Q.map (g k).val).op x = e k := by
  obtain ⟨j, α, s, hs⟩ := exists_common_stage Q G A Y e
  obtain ⟨m, δ, hδ⟩ := exists_common_equality Q G A
    (fun kl : ι × ι => (A.cleavage.pullback α).obj (pullback (g kl.1) (g kl.2)))
    (fun kl => A.cleavage.transport α (pullback (g kl.1) (g kl.2)))
    (fun kl => cartesianArrows_transport A.cleavage α (pullback (g kl.1) (g kl.2)))
    (fun kl => G.map ((A.cleavage.pullback α).map (pullback.fst (g kl.1) (g kl.2))).val.op (s kl.1))
    (fun kl => G.map ((A.cleavage.pullback α).map (pullback.snd (g kl.1) (g kl.2))).val.op (s kl.2)) (fun kl => by
      rw [← map_cartesianElement_transport, ← map_cartesianElement_transport, ← hs, ← hs, he])
  have hcov := ofArrows_pullback_mem A δ _ _ (ofArrows_pullback_mem A α Y g hg)
  have hshf := (Presieve.isSheafFor_iff_generate _).2 ((A.isSheaf_totalTopology_iff G).1 hG m _ hcov)
  have hα := hlex α
  have hδ' := hlex δ
  let z (k : ι) : G.obj (op ((A.cleavage.pullback δ).obj ((A.cleavage.pullback α).obj (Y k))).val) :=
    G.map (A.cleavage.transport δ ((A.cleavage.pullback α).obj (Y k))).op (s k)
  obtain ⟨y, hy, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hshf z (by
    intro k l Z a b hab
    have sq := ((IsPullback.of_hasPullback (g k) (g l)).map (A.cleavage.pullback α)).map (A.cleavage.pullback δ)
    have h1 : G.map ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (pullback.fst (g k) (g l)))).val.op (z k) =
        G.map ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (pullback.snd (g k) (g l)))).val.op (z l) :=
      (map_transport_map G A δ _ _).trans ((hδ (k, l)).trans (map_transport_map G A δ _ _).symm)
    have h2 : ∀ {V V' : Fiber p m} (c : Z ⟶ V) (d : V ⟶ V') (r : G.obj (op V'.val)),
        G.map (c ≫ d).val.op r = G.map c.val.op (G.map d.val.op r) := fun c d r =>
      (FibredSite.presheaf_map_map G c.val d.val r).symm
    have h3 := (h2 (sq.lift a b hab)
      ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (pullback.fst (g k) (g l)))) (z k)).symm
    have h4 := (h2 (sq.lift a b hab)
      ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (pullback.snd (g k) (g l)))) (z l)).symm
    rw [sq.lift_fst] at h3
    rw [sq.lift_snd] at h4
    exact h3.symm.trans ((congrArg _ h1).trans h4))
  have hc := (cartesianArrows p).comp_mem _ _ (cartesianArrows_transport A.cleavage δ ((A.cleavage.pullback α).obj X))
    (cartesianArrows_transport A.cleavage α X)
  refine ⟨cartesianElement Q G _ hc y, fun k => ?_⟩
  have hck := (cartesianArrows p).comp_mem _ _
    (cartesianArrows_transport A.cleavage δ ((A.cleavage.pullback α).obj (Y k)))
    (cartesianArrows_transport A.cleavage α (Y k))
  have h6 := map_cartesianElement Q G _ hc _ hck (g k).val
    ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (g k))).val (by
      rw [← Category.assoc, A.cleavage.transport_natural, Category.assoc, A.cleavage.transport_natural, Category.assoc]) y
  have h5 : G.map ((A.cleavage.pullback δ).map ((A.cleavage.pullback α).map (g k))).val.op y = z k := hy k
  refine h6.trans ((congrArg (cartesianElement Q G _ hck) h5).trans ?_)
  rw [hs k]
  exact cartesianElement_comp Q G _ _ _ hck (s k)

include hG in
/-- VI.8.5.7.2: if the fibres have finite coverings and fibre products, and the functors `f^*` keep the fibre products, then
the presheaf `Q_! G` is a sheaf on the limit site, for each sheaf `G` on the total site. So the sections of `Q^* G` over `Q(X)`
are the colimit of the `G(X')` over the cartesian arrows `X' ⟶ X`. (In SGA, `X` is any object `Hom(X, -)` of a fibre that
commutes with filtered colimits. Here `X` is an object of the site.) -/
theorem isSheaf_lan [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f))
    (hfin : ∀ i, HasFiniteCoverings (A.topology i)) :
    Presieve.IsSheaf (A.limitTopology Q) (Q.op.lan.obj G) := by
  rw [A.isSheaf_limitTopology_iff Q, A.isSheaf_totalTopology_iff]
  intro i X S hS y hy
  obtain ⟨ι, hι, Y, g, hle, hmem⟩ := hfin i S hS
  have hSg : ∀ k, S (g k) := fun k => hle _ (Sieve.ofArrows_mk Y g k)
  obtain ⟨x, hx⟩ := exists_glue_finite_covering Q G A hG hlex Y g hmem (fun k => y (g k) (hSg k)) (fun k l =>
    hy (pullback.fst (g k) (g l)) (pullback.snd (g k) (g l)) (hSg k) (hSg l) pullback.condition)
  refine ⟨x, fun Z f hf => ?_, fun x' hx' => ?_⟩
  · obtain ⟨κ, hκ, V, v, hvle, hvmem⟩ := hfin i _ ((A.topology i).pullback_stable f hmem)
    refine eq_of_finite_covering Q G A hG V v hvmem _ _ fun k => ?_
    obtain ⟨l, c, hc'⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 (hvle _ (Sieve.ofArrows_mk V v k))
    have hc := hc'.symm
    have h1 : ∀ (a : V k ⟶ Z) (b : Z ⟶ X), (Q.op.lan.obj G).map (Q.map a.val).op ((Q.op.lan.obj G).map (Q.map b.val).op x) =
        (Q.op.lan.obj G).map (Q.map (a ≫ b).val).op x := fun a b => by
      rw [← Functor.map_comp_apply, ← op_comp, ← Q.map_comp]
      rfl
    have h2 : (Q.op.lan.obj G).map (Q.map c.val).op ((Q.op.lan.obj G).map (Q.map (g l).val).op x) =
        (Q.op.lan.obj G).map (Q.map (c ≫ g l).val).op x := by
      rw [← Functor.map_comp_apply, ← op_comp, ← Q.map_comp]
      rfl
    refine (h1 (v k) f).trans ?_
    rw [← hc, ← h2, hx l]
    exact hy c (v k) (hSg l) hf hc
  · refine eq_of_finite_covering Q G A hG Y g hmem _ _ fun k => ?_
    exact (hx' (g k) (hSg k)).trans (hx k).symm

end Sheaf

end SGA.SGA4.ExposeVI
