/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.LocallyBijective
import StacksFrontier.CategoryTheory.Sites.MorphismOfSites

/-!
# Covering-flat functors

A functor `u : C ⥤ D` to a site is covering-flat if three conditions hold locally on `D`: there is an arrow to some `u(X)`;
two arrows to `u(X)` and `u(Y)` come from one arrow to some `u(Z)`; an arrow that equalizes `u(p)` and `u(q)` comes from an
arrow of `C` that equalizes `p` and `q`.

The main result is `isMorphismOfSites_iff_isCoveringFlat`: a continuous functor between small sites is a morphism of sites
if and only if it is covering-flat.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits Opposite

namespace CategoryTheory

namespace GrothendieckTopology

variable {D : Type u₂} [Category.{v₂} D] (K : GrothendieckTopology D)

/-- A property of arrows to `V` holds locally if it holds for all the arrows of a covering sieve. -/
def HoldsLocally {V : D} (P : ∀ ⦃W : D⦄, (W ⟶ V) → Prop) : Prop :=
  ∃ S ∈ K V, ∀ ⦃W : D⦄ (h : W ⟶ V), S h → P h

variable {K}

theorem HoldsLocally.of_forall {V : D} {P : ∀ ⦃W : D⦄, (W ⟶ V) → Prop} (h : ∀ ⦃W⦄ (h : W ⟶ V), P h) :
    K.HoldsLocally P :=
  ⟨⊤, K.top_mem _, fun _ k _ => h k⟩

theorem HoldsLocally.mono {V : D} {P Q : ∀ ⦃W : D⦄, (W ⟶ V) → Prop} (hP : K.HoldsLocally P)
    (h : ∀ ⦃W⦄ (h : W ⟶ V), P h → Q h) : K.HoldsLocally Q := by
  obtain ⟨S, hS, hSP⟩ := hP
  exact ⟨S, hS, fun _ k hk => h k (hSP k hk)⟩

theorem HoldsLocally.bind {V : D} {P Q : ∀ ⦃W : D⦄, (W ⟶ V) → Prop} (hP : K.HoldsLocally P)
    (h : ∀ ⦃W⦄ (h : W ⟶ V), P h → K.HoldsLocally fun ⦃_⦄ k => Q (k ≫ h)) : K.HoldsLocally Q := by
  obtain ⟨S, hS, hSP⟩ := hP
  choose R hR hRQ using fun ⦃W⦄ (k : W ⟶ V) (hk : S k) => h k (hSP k hk)
  refine ⟨Sieve.bind S R, K.bind_covering hS fun _ _ H => hR _ H, ?_⟩
  rintro W _ ⟨Z, k, f, hf, hk, rfl⟩
  exact hRQ f hf k hk

theorem HoldsLocally.pullback {V V' : D} {P : ∀ ⦃W : D⦄, (W ⟶ V) → Prop} (hP : K.HoldsLocally P) (f : V' ⟶ V) :
    K.HoldsLocally fun ⦃_⦄ (k : _ ⟶ V') => P (k ≫ f) := by
  obtain ⟨S, hS, hSP⟩ := hP
  exact ⟨S.pullback f, K.pullback_stable f hS, fun _ k hk => hSP _ hk⟩

theorem mem_of_holdsLocally {V : D} (S : Sieve V) (h : K.HoldsLocally fun ⦃_⦄ k => S k) : S ∈ K V := by
  obtain ⟨T, hT, hTS⟩ := h
  exact K.superset_covering (fun _ _ hk => hTS _ hk) hT

end GrothendieckTopology

open GrothendieckTopology

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `u : C ⥤ D` is covering-flat for a topology on `D` if the categories of the arrows `V ⟶ u(X)` are locally
cofiltered. -/
structure IsCoveringFlat (u : C ⥤ D) (K : GrothendieckTopology D) : Prop where
  /-- Locally there is an arrow to some `u(X)`. -/
  nonempty (V : D) : K.HoldsLocally fun ⦃W⦄ (_ : W ⟶ V) => ∃ X : C, Nonempty (W ⟶ u.obj X)
  /-- Locally two arrows to `u(X)` and `u(Y)` come from one arrow to some `u(Z)`. -/
  pair {V : D} {X Y : C} (a : V ⟶ u.obj X) (b : V ⟶ u.obj Y) : K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) =>
    ∃ (Z : C) (p : Z ⟶ X) (q : Z ⟶ Y) (c : W ⟶ u.obj Z), c ≫ u.map p = h ≫ a ∧ c ≫ u.map q = h ≫ b
  /-- Locally an arrow that equalizes `u(p)` and `u(q)` comes from an arrow that equalizes `p` and `q`. -/
  parallel {V : D} {X Y : C} (a : V ⟶ u.obj X) (p q : X ⟶ Y) (e : a ≫ u.map p = a ≫ u.map q) :
    K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) =>
      ∃ (Z : C) (i : Z ⟶ X) (c : W ⟶ u.obj Z), i ≫ p = i ≫ q ∧ c ≫ u.map i = h ≫ a

/-- A flat functor is covering-flat for any topology. -/
theorem isCoveringFlat_of_representablyFlat (u : C ⥤ D) [hu : RepresentablyFlat u] (K : GrothendieckTopology D) :
    u.IsCoveringFlat K where
  nonempty V := .of_forall fun W _ => by
    have := hu.cofiltered W
    let x : StructuredArrow W u := Classical.choice IsCofiltered.nonempty
    exact ⟨x.right, ⟨x.hom⟩⟩
  pair {V X Y} a b := .of_forall fun W h => by
    have := hu.cofiltered W
    let x : StructuredArrow W u := StructuredArrow.mk (h ≫ a)
    let y : StructuredArrow W u := StructuredArrow.mk (h ≫ b)
    exact ⟨(IsCofiltered.min x y).right, (IsCofiltered.minToLeft x y).right, (IsCofiltered.minToRight x y).right,
      (IsCofiltered.min x y).hom, StructuredArrow.w (IsCofiltered.minToLeft x y),
      StructuredArrow.w (IsCofiltered.minToRight x y)⟩
  parallel {V X Y} a p q e := .of_forall fun W h => by
    have := hu.cofiltered W
    let x : StructuredArrow W u := StructuredArrow.mk (h ≫ a)
    let y : StructuredArrow W u := StructuredArrow.mk (h ≫ a ≫ u.map p)
    let p' : x ⟶ y := StructuredArrow.homMk p (by simp [x, y])
    let q' : x ⟶ y := StructuredArrow.homMk q (by simp [x, y, e])
    refine ⟨(IsCofiltered.eq p' q').right, (IsCofiltered.eqHom p' q').right, (IsCofiltered.eq p' q').hom, ?_,
      StructuredArrow.w (IsCofiltered.eqHom p' q')⟩
    exact congrArg (fun k => k.right) (IsCofiltered.eq_condition p' q')

/-- An isomorphic functor is covering-flat too. -/
theorem IsCoveringFlat.of_iso {u u' : C ⥤ D} {K : GrothendieckTopology D} (hu : u.IsCoveringFlat K) (e : u ≅ u') :
    u'.IsCoveringFlat K where
  nonempty V := (hu.nonempty V).mono fun _ _ ⟨X, ⟨a⟩⟩ => ⟨X, ⟨a ≫ e.hom.app X⟩⟩
  pair a b := (hu.pair (a ≫ e.inv.app _) (b ≫ e.inv.app _)).mono fun _ h ⟨Z, p, q, c, h1, h2⟩ =>
    ⟨Z, p, q, c ≫ e.hom.app Z, by
      rw [Category.assoc, ← e.hom.naturality, reassoc_of% h1]; simp, by
      rw [Category.assoc, ← e.hom.naturality, reassoc_of% h2]; simp⟩
  parallel a p q he := (hu.parallel (a ≫ e.inv.app _) p q (by
      rw [Category.assoc, Category.assoc, ← e.inv.naturality, ← e.inv.naturality, reassoc_of% he])).mono
    fun _ h ⟨Z, i, c, h1, h2⟩ => ⟨Z, i, c ≫ e.hom.app Z, h1, by
      rw [Category.assoc, ← e.hom.naturality, reassoc_of% h2]; simp⟩

/-- If `u` keeps covering sieves, a property that holds locally on `Y` holds locally on each `V ⟶ u(Y)`. -/
theorem holdsLocally_factor {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
    (hc : CoverPreserving J K u) {V : D} {Y : C} (a : V ⟶ u.obj Y) {P : ∀ ⦃W : C⦄, (W ⟶ Y) → Prop}
    (hP : J.HoldsLocally P) : K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) =>
      ∃ (Z : C) (k : Z ⟶ Y) (c : W ⟶ u.obj Z), P k ∧ c ≫ u.map k = h ≫ a := by
  obtain ⟨S, hS, hSP⟩ := hP
  refine ⟨_, K.pullback_stable a (hc.cover_preserve hS), ?_⟩
  rintro W h ⟨Z, k, c, hk, e⟩
  exact ⟨Z, k, c, hSP k hk, e.symm⟩

/-- A covering-flat functor that keeps covering sieves, followed by a covering-flat functor. -/
theorem IsCoveringFlat.comp {E : Type u₃} [Category.{v₃} E] {u : C ⥤ D} {u' : D ⥤ E} {K : GrothendieckTopology D}
    {L : GrothendieckTopology E} (hu : u.IsCoveringFlat K) (hu' : u'.IsCoveringFlat L) (hc : CoverPreserving K L u') :
    (u ⋙ u').IsCoveringFlat L := by
  have key : ∀ {V : E} {Y : D} (a : V ⟶ u'.obj Y) {P : ∀ ⦃W : D⦄, (W ⟶ Y) → Prop}, K.HoldsLocally P →
      L.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) => ∃ (Z : D) (k : Z ⟶ Y) (c : W ⟶ u'.obj Z), P k ∧ c ≫ u'.map k = h ≫ a :=
    fun a _ hP => holdsLocally_factor hc a hP
  refine ⟨fun V => ?_, fun {V X Y} a b => ?_, fun {V X Y} a p q e => ?_⟩
  · refine (hu'.nonempty V).bind fun W h ⟨Y, ⟨a⟩⟩ => ?_
    exact (key a (hu.nonempty Y)).mono fun W' h' ⟨Z, k, c, ⟨X, ⟨b⟩⟩, _⟩ => ⟨X, ⟨c ≫ u'.map b⟩⟩
  · refine (hu'.pair a b).bind fun W h ⟨Y', p, q, c, h1, h2⟩ => ?_
    refine (key c (hu.pair p q)).mono fun W' h' ⟨Z, k, d, ⟨X', p', q', r, h3, h4⟩, h5⟩ => ?_
    refine ⟨X', p', q', d ≫ u'.map r, ?_, ?_⟩
    · change (d ≫ u'.map r) ≫ u'.map (u.map p') = _
      rw [Category.assoc, ← u'.map_comp, h3, u'.map_comp, reassoc_of% h5, h1, Category.assoc]
    · change (d ≫ u'.map r) ≫ u'.map (u.map q') = _
      rw [Category.assoc, ← u'.map_comp, h4, u'.map_comp, reassoc_of% h5, h2, Category.assoc]
  · refine (hu'.parallel a (u.map p) (u.map q) e).bind fun W h ⟨Y', i, c, h1, h2⟩ => ?_
    refine (key c (hu.parallel i p q h1)).mono fun W' h' ⟨Z, k, d, ⟨X', i', r, h3, h4⟩, h5⟩ => ?_
    refine ⟨X', i', d ≫ u'.map r, h3, ?_⟩
    change (d ≫ u'.map r) ≫ u'.map (u.map i') = _
    rw [Category.assoc, ← u'.map_comp, h4, u'.map_comp, reassoc_of% h5, h2, Category.assoc]

/-- A covering-flat functor that keeps covering sieves is continuous. -/
theorem IsCoveringFlat.isContinuous {u : C ⥤ D} {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (hu : u.IsCoveringFlat K) (hc : CoverPreserving J K u) : u.IsContinuous J K where
  op_comp_isSheaf_of_types G := by
    have hG : Presieve.IsSheaf K G.obj := (isSheaf_iff_isSheaf_of_type _ _).1 G.property
    intro X S hS x hx
    have hS' := hc.cover_preserve hS
    -- Two ways to write an arrow give the same element.
    have key : ∀ {W : D} {Y Y' : C} (f : Y ⟶ X) (f' : Y' ⟶ X) (hf : S f) (hf' : S f') (a : W ⟶ u.obj Y)
        (a' : W ⟶ u.obj Y'), a ≫ u.map f = a' ≫ u.map f' → G.obj.map a.op (x f hf) = G.obj.map a'.op (x f' hf') := by
      intro W Y Y' f f' hf hf' a a' e
      have hl : K.HoldsLocally fun ⦃W'⦄ (h : W' ⟶ W) => ∃ (Z : C) (p : Z ⟶ Y) (q : Z ⟶ Y') (c : W' ⟶ u.obj Z),
          c ≫ u.map p = h ≫ a ∧ c ≫ u.map q = h ≫ a' ∧ p ≫ f = q ≫ f' := by
        refine (hu.pair a a').bind fun W' h ⟨Z, p, q, c, h1, h2⟩ => ?_
        have e' : c ≫ u.map (p ≫ f) = c ≫ u.map (q ≫ f') := by
          rw [u.map_comp, u.map_comp, reassoc_of% h1, reassoc_of% h2, e]
        refine (hu.parallel c (p ≫ f) (q ≫ f') e').mono fun W'' h' ⟨Z', i, c', h3, h4⟩ => ?_
        refine ⟨Z', i ≫ p, i ≫ q, c', ?_, ?_, ?_⟩
        · rw [u.map_comp, reassoc_of% h4, h1, Category.assoc]
        · rw [u.map_comp, reassoc_of% h4, h2, Category.assoc]
        · rw [Category.assoc, h3, Category.assoc]
      obtain ⟨T, hT, hTP⟩ := hl
      refine (hG T hT).isSeparatedFor.ext fun W' h hh => ?_
      obtain ⟨Z, p, q, c, h1, h2, h3⟩ := hTP h hh
      have h4 : G.obj.map (u.map p).op (x f hf) = G.obj.map (u.map q).op (x f' hf') := hx p q hf hf' h3
      calc G.obj.map h.op (G.obj.map a.op (x f hf)) = G.obj.map (h ≫ a).op (x f hf) := by
            rw [op_comp, Functor.map_comp_apply]
        _ = G.obj.map c.op (G.obj.map (u.map p).op (x f hf)) := by
            rw [← h1, op_comp, Functor.map_comp_apply]
        _ = G.obj.map c.op (G.obj.map (u.map q).op (x f' hf')) := by rw [h4]
        _ = G.obj.map (h ≫ a').op (x f' hf') := by rw [← h2, op_comp, Functor.map_comp_apply]
        _ = _ := by rw [op_comp, Functor.map_comp_apply]
    let y : Presieve.FamilyOfElements G.obj (S.functorPushforward u).arrows := fun W k hk =>
      G.obj.map hk.choose_spec.choose_spec.choose.op
        (x hk.choose_spec.choose hk.choose_spec.choose_spec.choose_spec.1)
    have hy : ∀ {W : D} (k : W ⟶ u.obj X) (hk : (S.functorPushforward u).arrows k) {Y : C} (f : Y ⟶ X) (hf : S f)
        (a : W ⟶ u.obj Y), k = a ≫ u.map f → y k hk = G.obj.map a.op (x f hf) := by
      intro W k hk Y f hf a e
      exact key _ _ _ _ _ _ (hk.choose_spec.choose_spec.choose_spec.2.symm.trans e)
    have hyc : y.Compatible := by
      intro W₁ W₂ W a₁ a₂ k₁ k₂ hk₁ hk₂ e
      obtain ⟨Y₁, f₁, b₁, hf₁, e₁⟩ := id hk₁
      obtain ⟨Y₂, f₂, b₂, hf₂, e₂⟩ := id hk₂
      rw [hy k₁ hk₁ f₁ hf₁ b₁ e₁, hy k₂ hk₂ f₂ hf₂ b₂ e₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← op_comp, ← op_comp]
      refine key _ _ _ _ _ _ ?_
      rw [Category.assoc, ← e₁, Category.assoc, ← e₂, e]
    obtain ⟨s, hs, hsu⟩ := hG _ hS' y hyc
    refine ⟨s, fun Y f hf => ?_, fun s' hs' => hsu s' fun W k hk => ?_⟩
    · refine (hs (u.map f) (Sieve.image_mem_functorPushforward _ _ hf)).trans
        ((hy (u.map f) _ f hf (𝟙 _) (Category.id_comp _).symm).trans ?_)
      rw [op_id]
      exact Functor.map_id_apply G.obj _ _
    · obtain ⟨Y, f, b, hf, e⟩ := id hk
      rw [hy k hk f hf b e, ← hs' f hf, e, op_comp, Functor.map_comp_apply]
      rfl

/-- For a covering-flat functor, the sieves that are sent to covering sieves form a topology. -/
def IsCoveringFlat.inducedTopology {u : C ⥤ D} {K : GrothendieckTopology D} (hu : u.IsCoveringFlat K) :
    GrothendieckTopology C where
  sieves X := {S | S.functorPushforward u ∈ K (u.obj X)}
  top_mem' X := by
    refine K.superset_covering (S := ⊤) (fun W h _ => ?_) (K.top_mem _)
    exact ⟨X, 𝟙 X, h, trivial, by simp⟩
  pullback_stable' X Y S f hS := by
    refine mem_of_holdsLocally _ ?_
    have h1 : K.HoldsLocally fun ⦃W⦄ (h : W ⟶ u.obj Y) => (S.functorPushforward u) (h ≫ u.map f) :=
      ⟨_, K.pullback_stable (u.map f) hS, fun _ _ hk => hk⟩
    refine h1.bind fun W h ⟨Z, g, a, hg, e⟩ => ?_
    refine (hu.pair h a).bind fun W' h' ⟨Z', p, q, c, h2, h3⟩ => ?_
    have e' : c ≫ u.map (p ≫ f) = c ≫ u.map (q ≫ g) := by
      rw [u.map_comp, u.map_comp, reassoc_of% h2, reassoc_of% h3, e]
    refine (hu.parallel c (p ≫ f) (q ≫ g) e').mono fun W'' h'' ⟨Z'', i, c', h4, h5⟩ => ?_
    refine ⟨Z'', i ≫ p, c', ?_, ?_⟩
    · change S ((i ≫ p) ≫ f)
      rw [Category.assoc, h4, ← Category.assoc]
      exact S.downward_closed hg _
    · rw [u.map_comp, reassoc_of% h5, h2, Category.assoc]
  transitive' X S hS R hR := by
    refine K.transitive hS _ ?_
    rintro W _ ⟨Y, f, a, hf, rfl⟩
    refine K.superset_covering ?_ (K.pullback_stable a (hR hf))
    rintro W' h ⟨Z, g, b, hg, e⟩
    refine ⟨Z, g ≫ f, b, hg, ?_⟩
    rw [← Category.assoc, e, u.map_comp, Category.assoc]

theorem IsCoveringFlat.mem_inducedTopology_iff {u : C ⥤ D} {K : GrothendieckTopology D} (hu : u.IsCoveringFlat K) {X : C}
    (S : Sieve X) : S ∈ hu.inducedTopology X ↔ S.functorPushforward u ∈ K (u.obj X) :=
  Iff.rfl

/-! ### The extension to presheaves -/

section Small

variable {C : Type w} [SmallCategory C] {D : Type w} [SmallCategory D] (u : C ⥤ D)

/-- The element of `u_! G` given by an arrow `V ⟶ u(X)` and an element of `G(X)`. -/
noncomputable def lanElement (G : Cᵒᵖ ⥤ Type w) {V : D} {X : C} (a : V ⟶ u.obj X) (s : G.obj (op X)) :
    (u.op.lan.obj G).obj (op V) :=
  (u.op.lan.obj G).map a.op ((u.op.lanUnit.app G).app (op X) s)

theorem map_lanElement (G : Cᵒᵖ ⥤ Type w) {V W : D} {X : C} (a : V ⟶ u.obj X) (s : G.obj (op X)) (h : W ⟶ V) :
    (u.op.lan.obj G).map h.op (u.lanElement G a s) = u.lanElement G (h ≫ a) s := by
  rw [lanElement, lanElement, op_comp, Functor.map_comp_apply]

theorem lanElement_comp (G : Cᵒᵖ ⥤ Type w) {V : D} {X Y : C} (a : V ⟶ u.obj Y) (p : Y ⟶ X) (s : G.obj (op X)) :
    u.lanElement G (a ≫ u.map p) s = u.lanElement G a (G.map p.op s) := by
  rw [lanElement, lanElement, op_comp, Functor.map_comp_apply]
  refine congrArg _ ?_
  exact (congrArg (fun k => (ConcreteCategory.hom k) s) ((u.op.lanUnit.app G).naturality p.op)).symm

theorem lan_map_lanElement {G G' : Cᵒᵖ ⥤ Type w} (τ : G ⟶ G') {V : D} {X : C} (a : V ⟶ u.obj X) (s : G.obj (op X)) :
    (u.op.lan.map τ).app (op V) (u.lanElement G a s) = u.lanElement G' a (τ.app _ s) := by
  rw [lanElement, lanElement]
  refine (congrArg (fun k => (ConcreteCategory.hom k) ((u.op.lanUnit.app G).app (op X) s))
    ((u.op.lan.map τ).naturality a.op)).trans ?_
  refine congrArg ((u.op.lan.obj G').map a.op) ?_
  exact (congrArg (fun k => (ConcreteCategory.hom (k.app (op X))) s) (u.op.lanUnit.naturality τ)).symm

/-- The value of `u_! G` is a colimit. -/
noncomputable def isColimitLanCocone (G : Cᵒᵖ ⥤ Type w) (V : D) :
    IsColimit ((LeftExtension.mk (u.op.lan.obj G) (u.op.lanUnit.app G)).coconeAt (op V)) :=
  isPointwiseLeftKanExtensionOfIsLeftKanExtension (u.op.lan.obj G) (u.op.lanUnit.app G) (op V)

theorem exists_lanElement (G : Cᵒᵖ ⥤ Type w) {V : D} (z : (u.op.lan.obj G).obj (op V)) :
    ∃ (X : C) (a : V ⟶ u.obj X) (s : G.obj (op X)), z = u.lanElement G a s := by
  obtain ⟨j, s, hs⟩ := Types.jointly_surjective_of_isColimit (u.isColimitLanCocone G V) z
  exact ⟨j.left.unop, j.hom.unop, s, hs.symm⟩

variable {u} {K : GrothendieckTopology D}

/-- If `u` is covering-flat, two equal elements of `u_! G` are equal, locally, for a simple reason. -/
theorem IsCoveringFlat.lanElement_eq (hu : u.IsCoveringFlat K) {G : Cᵒᵖ ⥤ Type w} {V : D} {X Y : C} {a : V ⟶ u.obj X}
    {b : V ⟶ u.obj Y} {s : G.obj (op X)} {t : G.obj (op Y)} (e : u.lanElement G a s = u.lanElement G b t) :
    K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) => ∃ (Z : C) (p : Z ⟶ X) (q : Z ⟶ Y) (c : W ⟶ u.obj Z),
      c ≫ u.map p = h ≫ a ∧ c ≫ u.map q = h ≫ b ∧ G.map p.op s = G.map q.op t := by
  let F := CostructuredArrow.proj u.op (op V) ⋙ G
  have e' : colimit.ι F (CostructuredArrow.mk (Y := op X) a.op) s =
      colimit.ι F (CostructuredArrow.mk (Y := op Y) b.op) t := by
    have h1 := congrArg ((u.isColimitLanCocone G V).desc (colimit.cocone F)) e
    have key : ∀ (j : CostructuredArrow u.op (op V)) (r : F.obj j), (u.isColimitLanCocone G V).desc (colimit.cocone F)
        (((LeftExtension.mk (u.op.lan.obj G) (u.op.lanUnit.app G)).coconeAt (op V)).ι.app j r) =
          colimit.ι F j r := fun j r =>
      congrArg (fun k => (ConcreteCategory.hom k) r) ((u.isColimitLanCocone G V).fac (colimit.cocone F) j)
    exact (key (CostructuredArrow.mk (Y := op X) a.op) s).symm.trans
      (h1.trans (key (CostructuredArrow.mk (Y := op Y) b.op) t))
  have h2 := Types.colimit_eq e'
  -- Induction on the chain of elementary relations.
  have main : ∀ (x y : Σ j, F.obj j), Relation.EqvGen F.ColimitTypeRel x y →
      K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) => ∃ (Z : C) (p : Z ⟶ x.1.left.unop) (q : Z ⟶ y.1.left.unop)
        (c : W ⟶ u.obj Z), c ≫ u.map p = h ≫ x.1.hom.unop ∧ c ≫ u.map q = h ≫ y.1.hom.unop ∧
          G.map p.op x.2 = G.map q.op y.2 := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨f, hf⟩ := hxy
      refine .of_forall fun W h => ⟨y.1.left.unop, f.left.unop, 𝟙 _, h ≫ y.1.hom.unop, ?_, by simp, ?_⟩
      · have h3 : u.op.map f.left ≫ y.1.hom = x.1.hom := CostructuredArrow.w f
        have h4 : y.1.hom.unop ≫ u.map f.left.unop = x.1.hom.unop := congrArg Quiver.Hom.unop h3
        rw [Category.assoc, h4]
      · rw [op_id, Functor.map_id_apply]
        exact hf.symm
    | refl x => exact .of_forall fun W h => ⟨x.1.left.unop, 𝟙 _, 𝟙 _, h ≫ x.1.hom.unop, by simp, by simp, rfl⟩
    | symm x y _ ih => exact ih.mono fun W h ⟨Z, p, q, c, h1, h2, h3⟩ => ⟨Z, q, p, c, h2, h1, h3.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      refine ih1.bind fun W h ⟨Z, p, q, c, h1, h2, h3⟩ => ?_
      refine (ih2.pullback h).bind fun W' h' ⟨Z', p', q', c', h1', h2', h3'⟩ => ?_
      refine (hu.pair (h' ≫ c) c').bind fun W₁ k ⟨Z₁, r, r', d, h4, h5⟩ => ?_
      have e₁ : d ≫ u.map (r ≫ q) = d ≫ u.map (r' ≫ p') := by
        rw [u.map_comp, u.map_comp, reassoc_of% h4, reassoc_of% h5, h2, h1']
        simp
      refine (hu.parallel d (r ≫ q) (r' ≫ p') e₁).mono fun W₂ k' ⟨Z₂, i, d', h6, h7⟩ => ?_
      refine ⟨Z₂, i ≫ r ≫ p, i ≫ r' ≫ q', d', ?_, ?_, ?_⟩
      · rw [u.map_comp, u.map_comp, reassoc_of% h7, reassoc_of% h4, h1]
        simp
      · rw [u.map_comp, u.map_comp, reassoc_of% h7, reassoc_of% h5, h2']
        simp
      · have e2 : G.map (i ≫ r ≫ p).op x.2 = G.map (i ≫ r).op (G.map p.op x.2) := by
          rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
        have e3 : G.map (i ≫ r ≫ q).op y.2 = G.map (i ≫ r).op (G.map q.op y.2) := by
          rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
        have e4 : G.map (i ≫ r' ≫ p').op y.2 = G.map (i ≫ r').op (G.map p'.op y.2) := by
          rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
        have e5 : G.map (i ≫ r' ≫ q').op z.2 = G.map (i ≫ r').op (G.map q'.op z.2) := by
          rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
        rw [e2, h3, ← e3, h6, e4, h3', ← e5]
  exact main _ _ h2

variable (K) in
/-- If `u` is covering-flat, then `u_!` keeps finite limits, up to a locally bijective map. -/
theorem IsCoveringFlat.preservesFiniteLimits_lan (hu : u.IsCoveringFlat K) :
    PreservesFiniteLimits (u.op.lan ⋙ presheafToSheaf K (Type w) : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf K (Type w)) := by
  let L : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w := u.op.lan
  let a := presheafToSheaf K (Type w)
  -- The final object.
  have h1 : PreservesLimitsOfShape (Discrete.{0} PEmpty) (L ⋙ a) := by
    let T : Cᵒᵖ ⥤ Type w := (Functor.const _).obj PUnit
    have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun _ => { app := fun _ => ↾fun _ => PUnit.unit })
      (fun _ _ => by ext; rfl)
    let T' : Dᵒᵖ ⥤ Type w := (Functor.const _).obj PUnit
    have hT' : IsTerminal T' := IsTerminal.ofUniqueHom (fun _ => { app := fun _ => ↾fun _ => PUnit.unit })
      (fun _ _ => by ext; rfl)
    have hW : K.W (hT'.from (L.obj T)) := by
      rw [K.W_iff_isLocallyBijective]
      refine ⟨⟨fun {V} x y _ => ?_⟩, ⟨fun {V} s => ?_⟩⟩
      · obtain ⟨V⟩ := V
        obtain ⟨X, b, s, rfl⟩ := u.exists_lanElement T x
        obtain ⟨Y, c, t, rfl⟩ := u.exists_lanElement T y
        refine mem_of_holdsLocally _ ((hu.pair b c).mono fun W h ⟨Z, p, q, d, h1, h2⟩ => ?_)
        change (L.obj T).map h.op (u.lanElement T b s) = (L.obj T).map h.op (u.lanElement T c t)
        rw [u.map_lanElement, u.map_lanElement, ← h1, ← h2, u.lanElement_comp, u.lanElement_comp]
        rfl
      · exact mem_of_holdsLocally _ ((hu.nonempty V).mono fun W h ⟨X, ⟨b⟩⟩ => ⟨u.lanElement T b PUnit.unit, rfl⟩)
    have hi : IsIso (a.map (hT'.from (L.obj T))) := (K.W_iff _).1 hW
    have hTa : IsTerminal (a.obj T') := hT'.isTerminalObj a
    have hLT : IsTerminal ((L ⋙ a).obj T) := hTa.ofIso (asIso (a.map (hT'.from (L.obj T)))).symm
    have : PreservesLimit (Functor.empty.{0} (Cᵒᵖ ⥤ Type w)) (L ⋙ a) :=
      preservesLimit_of_preserves_limit_cone hT ((isLimitMapConeEmptyConeEquiv (L ⋙ a) T).symm hLT)
    exact ⟨fun {F} => preservesLimit_of_iso_diagram (L ⋙ a) (Functor.uniqueFromEmpty F).symm⟩
  -- Fibre products.
  have h2 : PreservesLimitsOfShape WalkingCospan (L ⋙ a) := by
    refine ⟨fun {F} => ?_⟩
    let f := F.map WalkingCospan.Hom.inl
    let g := F.map WalkingCospan.Hom.inr
    have sq := IsPullback.of_hasPullback f g
    let κ : L.obj (pullback f g) ⟶ pullback (L.map f) (L.map g) :=
      pullback.lift (L.map (pullback.fst f g)) (L.map (pullback.snd f g)) (by
        rw [← L.map_comp, ← L.map_comp, pullback.condition])
    have hκ₁ : κ ≫ pullback.fst _ _ = L.map (pullback.fst f g) := pullback.lift_fst _ _ _
    have hκ₂ : κ ≫ pullback.snd _ _ = L.map (pullback.snd f g) := pullback.lift_snd _ _ _
    have sqD := IsPullback.of_hasPullback (L.map f) (L.map g)
    have hκ₁' : ∀ (V : Dᵒᵖ) (z : (L.obj (pullback f g)).obj V), (pullback.fst (L.map f) (L.map g)).app V (κ.app V z) =
        (L.map (pullback.fst f g)).app V z := fun V z => congrArg (fun k => (ConcreteCategory.hom (k.app V)) z) hκ₁
    have hκ₂' : ∀ (V : Dᵒᵖ) (z : (L.obj (pullback f g)).obj V), (pullback.snd (L.map f) (L.map g)).app V (κ.app V z) =
        (L.map (pullback.snd f g)).app V z := fun V z => congrArg (fun k => (ConcreteCategory.hom (k.app V)) z) hκ₂
    have hW : K.W κ := by
      rw [K.W_iff_isLocallyBijective]
      refine ⟨⟨fun {V} x y hxy => ?_⟩, ⟨fun {V} s => ?_⟩⟩
      · -- Locally injective.
        obtain ⟨V⟩ := V
        obtain ⟨X, b, s, rfl⟩ := u.exists_lanElement _ x
        obtain ⟨Y, c, t, rfl⟩ := u.exists_lanElement _ y
        have e1 := (hκ₁' (op V) (u.lanElement _ b s)).symm.trans
          ((congrArg _ hxy).trans (hκ₁' (op V) (u.lanElement _ c t)))
        have e2 := (hκ₂' (op V) (u.lanElement _ b s)).symm.trans
          ((congrArg _ hxy).trans (hκ₂' (op V) (u.lanElement _ c t)))
        rw [u.lan_map_lanElement, u.lan_map_lanElement] at e1 e2
        refine mem_of_holdsLocally _ ?_
        refine (hu.lanElement_eq e1).bind fun W h ⟨Z, p, q, d, h1, h2, h3⟩ => ?_
        refine ((hu.lanElement_eq e2).pullback h).bind fun W' h' ⟨Z', p', q', d', h1', h2', h3'⟩ => ?_
        refine (hu.pair (h' ≫ d) d').bind fun W₁ k ⟨Z₁, r, r', m, h4, h5⟩ => ?_
        have e₁ : m ≫ u.map (r ≫ p) = m ≫ u.map (r' ≫ p') := by
          rw [u.map_comp, u.map_comp, reassoc_of% h4, reassoc_of% h5, h1, h1']
          simp
        refine (hu.parallel m (r ≫ p) (r' ≫ p') e₁).bind fun W₂ k' ⟨Z₂, i, m', h6, h7⟩ => ?_
        have e₂ : m' ≫ u.map (i ≫ r ≫ q) = m' ≫ u.map (i ≫ r' ≫ q') := by
          rw [u.map_comp, u.map_comp, u.map_comp, u.map_comp, reassoc_of% h7, reassoc_of% h7, reassoc_of% h4,
            reassoc_of% h5, h2, h2']
          simp
        refine (hu.parallel m' (i ≫ r ≫ q) (i ≫ r' ≫ q') e₂).mono fun W₃ k'' ⟨Z₃, i', m'', h8, h9⟩ => ?_
        change (L.obj (pullback f g)).map _ (u.lanElement _ b s) = (L.obj (pullback f g)).map _ (u.lanElement _ c t)
        rw [u.map_lanElement, u.map_lanElement]
        have hb : (k'' ≫ k' ≫ k ≫ h' ≫ h) ≫ b = m'' ≫ u.map (i' ≫ i ≫ r ≫ p) := by
          rw [u.map_comp, u.map_comp, u.map_comp, reassoc_of% h9, reassoc_of% h7, reassoc_of% h4, h1]
          simp
        have hc : (k'' ≫ k' ≫ k ≫ h' ≫ h) ≫ c = m'' ≫ u.map (i' ≫ i ≫ r ≫ q) := by
          rw [u.map_comp, u.map_comp, u.map_comp, reassoc_of% h9, reassoc_of% h7, reassoc_of% h4, h2]
          simp
        refine (congrArg (fun l => u.lanElement _ l s)
          (show _ = m'' ≫ u.map (i' ≫ i ≫ r ≫ p) by simpa using hb)).trans
          (Eq.trans ?_ (congrArg (fun l => u.lanElement _ l t)
            (show _ = m'' ≫ u.map (i' ≫ i ≫ r ≫ q) by simpa using hc)).symm)
        rw [u.lanElement_comp, u.lanElement_comp]
        refine congrArg _ (Types.ext_of_isPullback (sq.map ((evaluation _ _).obj (op Z₃))) ?_ ?_)
        · have n1 : ∀ (l : Z₃ ⟶ X) (z : (pullback f g).obj (op X)), (pullback.fst f g).app (op Z₃)
              ((pullback f g).map l.op z) = (F.obj _).map l.op ((pullback.fst f g).app _ z) := fun l z =>
            congrArg (fun k => (ConcreteCategory.hom k) z) ((pullback.fst f g).naturality l.op)
          have n2 : ∀ (l : Z₃ ⟶ Y) (z : (pullback f g).obj (op Y)), (pullback.fst f g).app (op Z₃)
              ((pullback f g).map l.op z) = (F.obj _).map l.op ((pullback.fst f g).app _ z) := fun l z =>
            congrArg (fun k => (ConcreteCategory.hom k) z) ((pullback.fst f g).naturality l.op)
          refine (n1 _ s).trans (Eq.trans ?_ (n2 _ t).symm)
          have o1 : i' ≫ i ≫ r ≫ p = (i' ≫ i ≫ r) ≫ p := by simp
          have o2 : i' ≫ i ≫ r ≫ q = (i' ≫ i ≫ r) ≫ q := by simp
          rw [o1, o2]
          generalize i' ≫ i ≫ r = l
          rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h3]
        · have n1 : ∀ (l : Z₃ ⟶ X) (z : (pullback f g).obj (op X)), (pullback.snd f g).app (op Z₃)
              ((pullback f g).map l.op z) = (F.obj _).map l.op ((pullback.snd f g).app _ z) := fun l z =>
            congrArg (fun k => (ConcreteCategory.hom k) z) ((pullback.snd f g).naturality l.op)
          have n2 : ∀ (l : Z₃ ⟶ Y) (z : (pullback f g).obj (op Y)), (pullback.snd f g).app (op Z₃)
              ((pullback f g).map l.op z) = (F.obj _).map l.op ((pullback.snd f g).app _ z) := fun l z =>
            congrArg (fun k => (ConcreteCategory.hom k) z) ((pullback.snd f g).naturality l.op)
          refine (n1 _ s).trans (Eq.trans ?_ (n2 _ t).symm)
          have o1 : i' ≫ i ≫ r ≫ p = (i' ≫ i ≫ r') ≫ p' := by rw [h6]; simp
          have o2 : i' ≫ i ≫ r ≫ q = (i' ≫ i ≫ r') ≫ q' := by rw [h8]; simp
          rw [o1, o2]
          generalize i' ≫ i ≫ r' = l
          rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h3']
      · -- Locally surjective.
        obtain ⟨X, b, s₁, hs₁⟩ := u.exists_lanElement _ ((pullback.fst (L.map f) (L.map g)).app (op V) s)
        obtain ⟨Y, c, s₂, hs₂⟩ := u.exists_lanElement _ ((pullback.snd (L.map f) (L.map g)).app (op V) s)
        have e : u.lanElement _ b (f.app _ s₁) = u.lanElement _ c (g.app _ s₂) := by
          rw [← u.lan_map_lanElement, ← u.lan_map_lanElement]
          refine (congrArg ((L.map f).app (op V)) hs₁.symm).trans
            (Eq.trans ?_ (congrArg ((L.map g).app (op V)) hs₂))
          exact congrArg (fun k => (ConcreteCategory.hom (k.app (op V))) s) (pullback.condition (f := L.map f) (g := L.map g))
        refine mem_of_holdsLocally _ ((hu.lanElement_eq e).mono fun W h ⟨Z, p, q, d, h1, h2, h3⟩ => ?_)
        have nf : f.app (op Z) ((F.obj _).map p.op s₁) = g.app (op Z) ((F.obj _).map q.op s₂) :=
          (congrArg (fun k => (ConcreteCategory.hom k) s₁) (f.naturality p.op)).trans
            (h3.trans (congrArg (fun k => (ConcreteCategory.hom k) s₂) (g.naturality q.op)).symm)
        obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj (op Z))) _ _ nf
        refine ⟨u.lanElement _ d z, ?_⟩
        refine Types.ext_of_isPullback (sqD.map ((evaluation _ _).obj (op W))) ?_ ?_
        · refine (hκ₁' (op W) _).trans ((u.lan_map_lanElement _ _ _).trans ?_)
          have n1 : (pullback.fst (L.map f) (L.map g)).app (op W) ((pullback (L.map f) (L.map g)).map h.op s) =
              (L.obj _).map h.op ((pullback.fst (L.map f) (L.map g)).app (op V) s) :=
            congrArg (fun k => (ConcreteCategory.hom k) s) ((pullback.fst (L.map f) (L.map g)).naturality h.op)
          refine Eq.trans ?_ n1.symm
          rw [hs₁]
          refine Eq.trans ?_ (u.map_lanElement _ b s₁ h).symm
          rw [← h1, u.lanElement_comp]
          exact congrArg _ hz₁
        · refine (hκ₂' (op W) _).trans ((u.lan_map_lanElement _ _ _).trans ?_)
          have n1 : (pullback.snd (L.map f) (L.map g)).app (op W) ((pullback (L.map f) (L.map g)).map h.op s) =
              (L.obj _).map h.op ((pullback.snd (L.map f) (L.map g)).app (op V) s) :=
            congrArg (fun k => (ConcreteCategory.hom k) s) ((pullback.snd (L.map f) (L.map g)).naturality h.op)
          refine Eq.trans ?_ n1.symm
          rw [hs₂]
          refine Eq.trans ?_ (u.map_lanElement _ c s₂ h).symm
          rw [← h2, u.lanElement_comp]
          exact congrArg _ hz₂
    have hi : IsIso (a.map κ) := (K.W_iff _).1 hW
    have hsq : IsPullback ((L ⋙ a).map (pullback.fst f g)) ((L ⋙ a).map (pullback.snd f g)) ((L ⋙ a).map f)
        ((L ⋙ a).map g) :=
      (sqD.map a).of_iso (asIso (a.map κ)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          rw [Iso.symm_hom, Iso.eq_inv_comp, asIso_hom, ← a.map_comp_assoc, hκ₁]
          exact Category.comp_id _)
        (by
          rw [Iso.symm_hom, Iso.eq_inv_comp, asIso_hom, ← a.map_comp_assoc, hκ₂]
          exact Category.comp_id _)
        (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
        (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
    have : PreservesLimit (cospan f g) (L ⋙ a) :=
      preservesLimit_of_preserves_limit_cone sq.isLimit
        ((isLimitMapConePullbackConeEquiv (L ⋙ a) sq.w).symm hsq.isLimit)
    exact preservesLimit_of_iso_diagram (L ⋙ a) (diagramIsoCospan F).symm
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks (L ⋙ a)

/-- If `u_!` keeps finite limits up to locally bijective maps, then a compatible family of elements of the `u_! G_j` comes
locally from one object. -/
theorem holdsLocally_of_preservesFiniteLimits_lan
    (hE : PreservesFiniteLimits (u.op.lan ⋙ presheafToSheaf K (Type w) : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf K (Type w)))
    {I : Type} [SmallCategory I] [FinCategory I] (G : I ⥤ Cᵒᵖ ⥤ Type w) {V : D}
    (x : ∀ i, (u.op.lan.obj (G.obj i)).obj (op V))
    (hx : ∀ ⦃i j⦄ (f : i ⟶ j), (u.op.lan.map (G.map f)).app (op V) (x i) = x j) :
    K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) => ∃ (Z : C) (c : W ⟶ u.obj Z) (z : ∀ i, (G.obj i).obj (op Z)),
      (∀ ⦃i j⦄ (f : i ⟶ j), (G.map f).app (op Z) (z i) = z j) ∧
        ∀ i, u.lanElement (G.obj i) c (z i) = (u.op.lan.obj (G.obj i)).map h.op (x i) := by
  let L : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w := u.op.lan
  let a := presheafToSheaf K (Type w)
  let κ : L.obj (limit G) ⟶ limit (G ⋙ L) := limit.post G L
  have hE' : PreservesFiniteLimits (L ⋙ a) := hE
  have hi : IsIso (a.map κ) := by
    have h1 : a.map κ ≫ limit.post (G ⋙ L) a = limit.post G (L ⋙ a) := limit.post_post G L a
    have h2 : IsIso (limit.post (G ⋙ L) a) := inferInstance
    have h3 : IsIso (limit.post G (L ⋙ a)) := inferInstance
    rw [← h1] at h3
    exact IsIso.of_isIso_comp_right _ (limit.post (G ⋙ L) a)
  have hW : K.W κ := (K.W_iff _).2 hi
  have hs : Presheaf.IsLocallySurjective K κ := ((K.W_iff_isLocallyBijective κ).1 hW).2
  -- The element of the limit.
  let ev : (Dᵒᵖ ⥤ Type w) ⥤ Type w := (evaluation _ _).obj (op V)
  let hl : IsLimit (ev.mapCone (limit.cone (G ⋙ L))) := isLimitOfPreserves ev (limit.isLimit (G ⋙ L))
  let s : (limit (G ⋙ L)).obj (op V) := (Types.isLimitEquivSections hl).symm ⟨x, fun f => hx f⟩
  have hsx : ∀ i, (limit.π (G ⋙ L) i).app (op V) s = x i := fun i =>
    Types.isLimitEquivSections_symm_apply hl ⟨x, fun f => hx f⟩ i
  refine ⟨_, Presheaf.imageSieve_mem K κ s, fun W h ⟨y, hy⟩ => ?_⟩
  obtain ⟨Z, c, z, rfl⟩ := u.exists_lanElement (limit G) y
  refine ⟨Z, c, fun i => (limit.π G i).app (op Z) z, fun i j f => ?_, fun i => ?_⟩
  · exact congrArg (fun k => (ConcreteCategory.hom (k.app (op Z))) z) (limit.w G f)
  · have h1 : (L.map (limit.π G i)).app (op W) (u.lanElement (limit G) c z) =
        u.lanElement (G.obj i) c ((limit.π G i).app (op Z) z) := u.lan_map_lanElement _ _ _
    have h2 : κ ≫ limit.π (G ⋙ L) i = L.map (limit.π G i) := limit.post_π G L i
    have h3 : (limit.π (G ⋙ L) i).app (op W) (κ.app (op W) (u.lanElement (limit G) c z)) =
        (L.map (limit.π G i)).app (op W) (u.lanElement (limit G) c z) :=
      congrArg (fun k => (ConcreteCategory.hom (k.app (op W))) (u.lanElement (limit G) c z)) h2
    have h4 : (limit.π (G ⋙ L) i).app (op W) ((limit (G ⋙ L)).map h.op s) =
        ((G ⋙ L).obj i).map h.op ((limit.π (G ⋙ L) i).app (op V) s) :=
      congrArg (fun k => (ConcreteCategory.hom k) s) ((limit.π (G ⋙ L) i).naturality h.op)
    have h5 : κ.app (op W) (u.lanElement (limit G) c z) = (limit (G ⋙ L)).map h.op s := hy
    rw [hsx i] at h4
    exact h1.symm.trans (h3.symm.trans ((congrArg _ h5).trans h4))

variable (u) in
/-- The map `u_! (X) → u(X)` for representable presheaves. -/
theorem eq_of_lanElement_yoneda_eq {V : D} {X Y Z : C} {a : V ⟶ u.obj Y} {b : V ⟶ u.obj Z} (s : Y ⟶ X) (t : Z ⟶ X)
    (e : u.lanElement (yoneda.obj X) a s = u.lanElement (yoneda.obj X) b t) : a ≫ u.map s = b ≫ u.map t := by
  let β : yoneda.obj X ⟶ u.op ⋙ yoneda.obj (u.obj X) := { app := fun Y => ↾fun s => u.map s }
  let δ : u.op.lan.obj (yoneda.obj X) ⟶ yoneda.obj (u.obj X) :=
    (u.op.lan.obj (yoneda.obj X)).descOfIsLeftKanExtension (u.op.lanUnit.app (yoneda.obj X)) _ β
  have key : ∀ {Y : C} (a : V ⟶ u.obj Y) (s : Y ⟶ X),
      δ.app (op V) (u.lanElement (yoneda.obj X) a s) = a ≫ u.map s := by
    intro Y a s
    have h1 : (u.op.lanUnit.app (yoneda.obj X)).app (op Y) ≫ δ.app (op (u.obj Y)) = β.app (op Y) :=
      descOfIsLeftKanExtension_fac_app _ (u.op.lanUnit.app (yoneda.obj X)) _ β (op Y)
    have h2 := congrArg (fun k => (ConcreteCategory.hom k) ((u.op.lanUnit.app (yoneda.obj X)).app (op Y) s))
      (δ.naturality a.op)
    refine h2.trans ?_
    have h3 : δ.app (op (u.obj Y)) ((u.op.lanUnit.app (yoneda.obj X)).app (op Y) s) = u.map s :=
      congrArg (fun k => (ConcreteCategory.hom k) s) h1
    exact congrArg ((yoneda.obj (u.obj X)).map a.op) h3
  rw [← key a s, ← key b t, e]

variable (K) in
/-- If `u_!` keeps finite limits up to locally bijective maps, then `u` is covering-flat. -/
theorem isCoveringFlat_of_preservesFiniteLimits_lan
    (hE : PreservesFiniteLimits (u.op.lan ⋙ presheafToSheaf K (Type w) : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf K (Type w))) :
    u.IsCoveringFlat K where
  nonempty V := by
    refine (holdsLocally_of_preservesFiniteLimits_lan hE (Functor.empty.{0} _) (V := V) (fun i => i.as.elim)
      (fun i => i.as.elim)).mono fun W h ⟨Z, c, _⟩ => ⟨Z, ⟨c⟩⟩
  pair {V X Y} a b := by
    let x : ∀ i : Discrete WalkingPair, (u.op.lan.obj ((pair (yoneda.obj X) (yoneda.obj Y)).obj i)).obj (op V) := fun i =>
      match i with
      | ⟨WalkingPair.left⟩ => u.lanElement (yoneda.obj X) a (𝟙 X)
      | ⟨WalkingPair.right⟩ => u.lanElement (yoneda.obj Y) b (𝟙 Y)
    refine (holdsLocally_of_preservesFiniteLimits_lan hE (pair (yoneda.obj X) (yoneda.obj Y)) x ?_).mono
      fun W h ⟨Z, c, z, hz, hzx⟩ => ?_
    · rintro i j f
      obtain rfl : i = j := Discrete.ext (Discrete.eq_of_hom f)
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    · refine ⟨Z, z ⟨WalkingPair.left⟩, z ⟨WalkingPair.right⟩, c, ?_, ?_⟩
      · have h1 := (hzx ⟨WalkingPair.left⟩).trans (u.map_lanElement (yoneda.obj X) a (𝟙 X) h)
        simpa using u.eq_of_lanElement_yoneda_eq _ _ h1
      · have h1 := (hzx ⟨WalkingPair.right⟩).trans (u.map_lanElement (yoneda.obj Y) b (𝟙 Y) h)
        simpa using u.eq_of_lanElement_yoneda_eq _ _ h1
  parallel {V X Y} a p q e := by
    let G := parallelPair (yoneda.map p) (yoneda.map q)
    let x : ∀ i : WalkingParallelPair, (u.op.lan.obj (G.obj i)).obj (op V) := fun i =>
      match i with
      | WalkingParallelPair.zero => u.lanElement (yoneda.obj X) a (𝟙 X)
      | WalkingParallelPair.one => u.lanElement (yoneda.obj Y) a p
    have hq : u.lanElement (yoneda.obj Y) a q = u.lanElement (yoneda.obj Y) a p := by
      have h1 : ∀ r : X ⟶ Y, u.lanElement (yoneda.obj Y) a r = u.lanElement (yoneda.obj Y) (a ≫ u.map r) (𝟙 Y) := fun r => by
        rw [u.lanElement_comp]
        exact congrArg _ (Category.comp_id r).symm
      rw [h1 p, h1 q, e]
    refine (holdsLocally_of_preservesFiniteLimits_lan hE G x ?_).mono fun W h ⟨Z, c, z, hz, hzx⟩ => ?_
    · rintro i j f
      cases f with
      | left =>
        refine (u.lan_map_lanElement (yoneda.map p) a (𝟙 X)).trans ?_
        exact congrArg _ (Category.id_comp p)
      | right =>
        refine (u.lan_map_lanElement (yoneda.map q) a (𝟙 X)).trans (Eq.trans ?_ hq)
        exact congrArg _ (Category.id_comp q)
      | id i =>
        change (u.op.lan.map (G.map (𝟙 i))).app (op V) (x i) = x i
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        rfl
    · refine ⟨Z, z WalkingParallelPair.zero, c, ?_, ?_⟩
      · exact (hz WalkingParallelPairHom.left).trans (hz WalkingParallelPairHom.right).symm
      · have h1 := (hzx WalkingParallelPair.zero).trans (u.map_lanElement (yoneda.obj X) a (𝟙 X) h)
        simpa using u.eq_of_lanElement_yoneda_eq _ _ h1

variable (u) in
/-- The functors `F ↦ a(u_! F)` and `F ↦ u^s(a F)` are isomorphic. -/
noncomputable def lanPresheafToSheafIso (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K] :
    (u.op.lan ⋙ presheafToSheaf K (Type w) : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf K (Type w)) ≅
      presheafToSheaf J (Type w) ⋙ u.sheafPullback (Type w) J K :=
  ((u.op.lanAdjunction (Type w)).comp (sheafificationAdjunction K (Type w))).leftAdjointUniq
    ((sheafificationAdjunction J (Type w)).comp (u.sheafAdjunctionContinuous (Type w) J K))

/-- A continuous functor between small sites is a morphism of sites if and only if it is covering-flat. -/
theorem isMorphismOfSites_iff_isCoveringFlat (J : GrothendieckTopology C) [u.IsContinuous J K] :
    u.IsMorphismOfSites J K ↔ u.IsCoveringFlat K := by
  rw [isMorphismOfSites_iff_preservesFiniteLimits]
  constructor
  · intro h
    refine isCoveringFlat_of_preservesFiniteLimits_lan K ?_
    have : PreservesFiniteLimits (presheafToSheaf J (Type w) ⋙ u.sheafPullback (Type w) J K) :=
      comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_natIso (u.lanPresheafToSheafIso J K).symm
  · intro h
    have := h.preservesFiniteLimits_lan K
    have h1 : PreservesFiniteLimits (sheafPullbackConstruction.sheafPullback u (Type w) J K) :=
      comp_preservesFiniteLimits (sheafToPresheaf J (Type w)) (u.op.lan ⋙ presheafToSheaf K (Type w))
    exact preservesFiniteLimits_of_natIso (sheafPullbackConstruction.sheafPullbackIso u (Type w) J K).symm

/-- A functor between small sites is a morphism of sites if and only if it is covering-flat and keeps covering sieves. -/
theorem isMorphismOfSites_iff (J : GrothendieckTopology C) :
    u.IsMorphismOfSites J K ↔ u.IsCoveringFlat K ∧ CoverPreserving J K u := by
  constructor
  · intro h
    have := h.isContinuous
    exact ⟨(isMorphismOfSites_iff_isCoveringFlat J).1 h, CoverPreserving.of_isContinuous _ _ _⟩
  · rintro ⟨h, hc⟩
    have := h.isContinuous hc
    exact (isMorphismOfSites_iff_isCoveringFlat J).2 h

end Small

end Functor

end CategoryTheory
