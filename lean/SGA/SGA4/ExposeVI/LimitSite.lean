/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
import SGA.Foundations.Topos.CoveringFlat
import SGA.SGA4.ExposeVI.FibredCategoryColimits
import SGA.SGA4.ExposeVI.TotalSite

/-!
# SGA 4 VI 8.2.2–8.2.5: the limit site of a fibred site

Let `p : C ⥤ I` be a fibred site over a cofiltered category, such that the inverse image functors `f^*` are morphisms of
sites. The limit site is the inductive limit `L` of the fibred category (6.3), with the coarsest topology for which the
functor `Q : C ⥤ L` is continuous.

* 8.2.2: a functor `L ⥤ D` is a morphism of sites iff its restrictions to the fibres are morphisms of sites.
* 8.2.3 1): the functors from the fibres to `L` are morphisms of sites.
* 8.2.3 2): the universal property, for morphisms of sites.

"Morphism of sites" is used in the form: covering-flat, and covering sieves go to covering sieves. This makes sense for
sites of any size. For small sites it is the same as SGA's definition
(`CategoryTheory.Functor.isMorphismOfSites_iff`), and the results are also stated in SGA's words.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Limits Functor SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

/-- A functor that is covering-flat and keeps covering sieves. For small sites this means: a morphism of sites. -/
structure IsSiteFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) : Prop where
  /-- The functor is covering-flat. -/
  flat : u.IsCoveringFlat K
  /-- The functor keeps covering sieves. -/
  cover : CoverPreserving J K u

theorem isSiteFunctor_iff_isMorphismOfSites {C D : Type w} [SmallCategory C] [SmallCategory D] (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) : IsSiteFunctor u J K ↔ u.IsMorphismOfSites J K := by
  rw [Functor.isMorphismOfSites_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem IsSiteFunctor.comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
    [Category.{v₃} E] {u : C ⥤ D} {v : D ⥤ E} {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {L : GrothendieckTopology E} (hu : IsSiteFunctor u J K) (hv : IsSiteFunctor v K L) : IsSiteFunctor (u ⋙ v) J L :=
  ⟨hu.flat.comp hv.flat hv.cover, CoverPreserving.comp _ _ hu.cover hv.cover⟩

theorem IsSiteFunctor.of_iso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {u v : C ⥤ D}
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (hu : IsSiteFunctor u J K) (e : u ≅ v) :
    IsSiteFunctor v J K := by
  refine ⟨hu.flat.of_iso e, ⟨fun {X S} hS => ?_⟩⟩
  refine K.superset_covering ?_ (K.pullback_stable (e.inv.app X) (hu.cover.cover_preserve hS))
  rintro W k ⟨Z, g, a, hg, ha⟩
  refine ⟨Z, g, a ≫ e.hom.app Z, hg, ?_⟩
  rw [Category.assoc, ← e.hom.naturality, ← reassoc_of% ha]
  simp

variable {I : Type u₁} {C : Type u₂} [Category.{v₁} I] [Category.{v₂} C] {p : C ⥤ I}

/-- The transport of a cleavage is a cartesian arrow. -/
theorem cartesianArrows_transport (K : Cleavage p) {i j : I} (f : i ⟶ j) (X : Fiber p j) :
    cartesianArrows p (K.transport f X) := by
  have h := K.transport_isCartesian f X
  have key : ∀ {Y : C} {j : I} (X : Fiber p j) (t : Y ⟶ X.val) (f : i ⟶ j), IsCartesian p f t →
      cartesianArrows p t := by
    rintro Y j ⟨X, rfl⟩ t f ht
    have hY : p.obj Y = i := IsHomLift.domain_eq p f t
    subst hY
    have hf : f = p.map t := IsHomLift.eq_of_isHomLift p f t
    subst hf
    exact ht
  exact key X _ f h

namespace FibredSite

variable (A : FibredSite p)

section Total

variable {D : Type u₃} [Category.{v₃} D] {K : GrothendieckTopology D} {m : C ⥤ D}

theorem coverPreserving_total_iff :
    CoverPreserving A.totalTopology K m ↔
      ∀ i, CoverPreserving (A.topology i) K ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m) := by
  constructor
  · exact fun h i => CoverPreserving.comp _ _ (A.coverPreserving_fiberInclusion i) h
  · intro h
    refine ⟨fun {X S} hS => ?_⟩
    have h1 := (h (p.obj X)).cover_preserve ((A.mem_totalTopology_iff (⟨X, rfl⟩ : Fiber p (p.obj X)) S).1 hS)
    refine K.superset_covering ?_ h1
    rintro W k ⟨Z, g, a, hg, e⟩
    exact ⟨Z.val, g.val, a, hg, e⟩

/-- Flatness on a fibre, second condition, with arrows of `C`. -/
theorem fibre_pair {k : I} (h : ((Fiber.fiberInclusion : Fiber p k ⥤ C) ⋙ m).IsCoveringFlat K) {V : D}
    {X Y : Fiber p k} (a : V ⟶ m.obj X.val) (b : V ⟶ m.obj Y.val) : K.HoldsLocally fun ⦃W⦄ (h' : W ⟶ V) =>
      ∃ (Z : Fiber p k) (p' : Z ⟶ X) (q' : Z ⟶ Y) (c : W ⟶ m.obj Z.val),
        c ≫ m.map p'.val = h' ≫ a ∧ c ≫ m.map q'.val = h' ≫ b :=
  h.pair a b

/-- Flatness on a fibre, third condition, with arrows of `C`. -/
theorem fibre_parallel {k : I} (h : ((Fiber.fiberInclusion : Fiber p k ⥤ C) ⋙ m).IsCoveringFlat K) {V : D}
    {X Y : Fiber p k} (a : V ⟶ m.obj X.val) (u v : X ⟶ Y) (e : a ≫ m.map u.val = a ≫ m.map v.val) :
    K.HoldsLocally fun ⦃W⦄ (h' : W ⟶ V) => ∃ (Z : Fiber p k) (i : Z ⟶ X) (c : W ⟶ m.obj Z.val),
      i ≫ u = i ≫ v ∧ c ≫ m.map i.val = h' ≫ a :=
  h.parallel a u v e

/-- A property that holds locally in a fibre, with arrows of `C`. -/
theorem fibre_factor {k : I} {J : GrothendieckTopology (Fiber p k)}
    (hc : CoverPreserving J K ((Fiber.fiberInclusion : Fiber p k ⥤ C) ⋙ m)) {V : D} {Y : Fiber p k}
    (a : V ⟶ m.obj Y.val) {P : ∀ ⦃W : Fiber p k⦄, (W ⟶ Y) → Prop} (hP : J.HoldsLocally P) :
    K.HoldsLocally fun ⦃W⦄ (h : W ⟶ V) =>
      ∃ (Z : Fiber p k) (l : Z ⟶ Y) (c : W ⟶ m.obj Z.val), P l ∧ c ≫ m.map l.val = h ≫ a :=
  holdsLocally_factor hc a hP

/-- Inverse images exist. -/
theorem exists_fibre_lift (Q : Cleavage p) {X : C} {k : I} (f : k ⟶ p.obj X) :
    ∃ (X' : Fiber p k) (t : X'.val ⟶ X), IsCartesian p f t ∧ cartesianArrows p t :=
  ⟨(Q.pullback f).obj ⟨X, rfl⟩, Q.transport f ⟨X, rfl⟩, Q.transport_isCartesian f _,
    cartesianArrows_transport Q f ⟨X, rfl⟩⟩

/-- Arrows factor through a cartesian arrow. -/
theorem exists_vertical {k j : I} {Z Y' : Fiber p k} {Y : C} (f : k ⟶ j) (s : Y'.val ⟶ Y) (hs : IsCartesian p f s)
    (x : Z.val ⟶ Y) (hx : p.IsHomLift f x) : ∃ x' : Z ⟶ Y', x'.val ≫ s = x :=
  ⟨⟨IsCartesian.map p f s x, inferInstance⟩, IsCartesian.fac p f s x⟩

variable (hm : (cartesianArrows p).IsInvertedBy m)

include A hm in
/-- VI.8.2.2, (iv) ⇒ (ii), flatness. -/
theorem isCoveringFlat_of_fibres [IsCofiltered I]
    (h : ∀ i, ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m).IsCoveringFlat K) : m.IsCoveringFlat K := by
  refine ⟨fun V => ?_, fun {V X Y} a b => ?_, fun {V X Y} a u v e => ?_⟩
  · obtain ⟨i⟩ : Nonempty I := IsCofiltered.nonempty
    exact ((h i).nonempty V).mono fun W _ ⟨X, hX⟩ => ⟨X.val, hX⟩
  · obtain ⟨X', t, -, ht⟩ := exists_fibre_lift A.cleavage (IsCofiltered.minToLeft (p.obj X) (p.obj Y))
    obtain ⟨Y', s, -, hs⟩ := exists_fibre_lift A.cleavage (IsCofiltered.minToRight (p.obj X) (p.obj Y))
    have ht' : IsIso (m.map t) := hm t ht
    have hs' : IsIso (m.map s) := hm s hs
    refine (fibre_pair (h _) (a ≫ inv (m.map t)) (b ≫ inv (m.map s))).mono
      fun W h' ⟨Z, p', q', c, h1, h2⟩ => ⟨Z.val, p'.val ≫ t, q'.val ≫ s, c, ?_, ?_⟩
    · rw [m.map_comp, reassoc_of% h1]
      simp
    · rw [m.map_comp, reassoc_of% h2]
      simp
  · have hf := IsCofiltered.eq_condition (p.map u) (p.map v)
    obtain ⟨X', t, htc, ht⟩ := exists_fibre_lift A.cleavage (IsCofiltered.eqHom (p.map u) (p.map v))
    obtain ⟨Y', s, hsc, hs⟩ := exists_fibre_lift A.cleavage (IsCofiltered.eqHom (p.map u) (p.map v) ≫ p.map u)
    have ht' : IsIso (m.map t) := hm t ht
    have hs' : IsIso (m.map s) := hm s hs
    have hul : p.IsHomLift (p.map u) u := IsHomLift.map p u
    have hvl : p.IsHomLift (p.map v) v := IsHomLift.map p v
    have htl : p.IsHomLift (IsCofiltered.eqHom (p.map u) (p.map v)) t := htc.toIsHomLift
    obtain ⟨u', hu'⟩ := exists_vertical _ s hsc (t ≫ u) inferInstance
    obtain ⟨v', hv'⟩ := exists_vertical _ s hsc (t ≫ v) (by rw [hf]; infer_instance)
    have o : ∀ (x : X' ⟶ Y') (w : X ⟶ Y), x.val ≫ s = t ≫ w →
        ((a ≫ inv (m.map t)) ≫ m.map x.val) ≫ m.map s = a ≫ m.map w := by
      intro x w hx
      have h1 : m.map x.val ≫ m.map s = m.map t ≫ m.map w := by
        rw [← m.map_comp, ← m.map_comp]
        exact congrArg m.map hx
      rw [Category.assoc, h1]
      simp
    have e' : (a ≫ inv (m.map t)) ≫ m.map u'.val = (a ≫ inv (m.map t)) ≫ m.map v'.val := by
      rw [← cancel_mono (m.map s)]
      exact (o u' u hu').trans (e.trans (o v' v hv').symm)
    refine (fibre_parallel (h _) (a ≫ inv (m.map t)) u' v' e').mono
      fun W h' ⟨Z, i, c, h1, h2⟩ => ⟨Z.val, i.val ≫ t, c, ?_, ?_⟩
    · have h1' : i.val ≫ u'.val = i.val ≫ v'.val := congrArg (fun k => k.val) h1
      rw [Category.assoc, Category.assoc, ← hu', ← hv', reassoc_of% h1']
    · rw [m.map_comp, reassoc_of% h2]
      simp

include hm in
/-- VI.8.2.2, (ii) ⇒ (iv), flatness. -/
theorem isCoveringFlat_fibre [IsCofiltered I]
    (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsCoveringFlat (A.topology i))
    (hc : CoverPreserving A.totalTopology K m) (h : m.IsCoveringFlat K) (i : I) :
    ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m).IsCoveringFlat K := by
  have hcf := A.coverPreserving_total_iff.1 hc
  refine ⟨fun V => ?_, fun {V Y₁ Y₂} a b => ?_, fun {V Y₁ Y₂} a u v e => ?_⟩
  · refine (h.nonempty V).bind fun W h' ⟨X, ⟨a⟩⟩ => ?_
    obtain ⟨X', t, -, ht⟩ := exists_fibre_lift A.cleavage (IsCofiltered.minToLeft (p.obj X) i)
    have ht' : IsIso (m.map t) := hm t ht
    refine (fibre_factor (hcf _) (a ≫ inv (m.map t))
      ((hA (IsCofiltered.minToRight (p.obj X) i)).nonempty X')).mono fun W' h'' ⟨Z, l, c, ⟨Y, ⟨b⟩⟩, _⟩ => ?_
    exact ⟨Y, ⟨c ≫ m.map (b.val ≫ A.cleavage.transport _ Y)⟩⟩
  · change V ⟶ m.obj Y₁.val at a
    change V ⟶ m.obj Y₂.val at b
    refine (h.pair a b).bind fun W h' ⟨X, u₁, u₂, c, h1, h2⟩ => ?_
    obtain ⟨b₁, hb₁⟩ := exists_isHomLift (⟨X, rfl⟩ : Fiber p (p.obj X)) Y₁ u₁
    obtain ⟨b₂, hb₂⟩ := exists_isHomLift (⟨X, rfl⟩ : Fiber p (p.obj X)) Y₂ u₂
    have hf := IsCofiltered.eq_condition b₁ b₂
    obtain ⟨X', t, htc, ht⟩ := exists_fibre_lift A.cleavage (X := X) (IsCofiltered.eqHom b₁ b₂)
    have ht' : IsIso (m.map t) := hm t ht
    have htl : p.IsHomLift (IsCofiltered.eqHom b₁ b₂) t := htc.toIsHomLift
    obtain ⟨g, hg₁, hg₂⟩ : ∃ g, g = IsCofiltered.eqHom b₁ b₂ ≫ b₁ ∧ g = IsCofiltered.eqHom b₁ b₂ ≫ b₂ :=
      ⟨_, rfl, hf⟩
    have hl₁ : p.IsHomLift g (t ≫ u₁) := by
      rw [hg₁]
      exact @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ _ b₁ t u₁ htl hb₁
    have hl₂ : p.IsHomLift g (t ≫ u₂) := by
      rw [hg₂]
      exact @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ _ b₂ t u₂ htl hb₂
    obtain ⟨v₁, hv₁⟩ := exists_vertical g _ (A.cleavage.transport_isCartesian g Y₁) (t ≫ u₁) hl₁
    obtain ⟨v₂, hv₂⟩ := exists_vertical g _ (A.cleavage.transport_isCartesian g Y₂) (t ≫ u₂) hl₂
    refine (fibre_factor (hcf _) (c ≫ inv (m.map t)) ((hA g).pair v₁ v₂)).mono
      fun W' h'' ⟨Z, l, d, ⟨Z', p', q', r, h3, h4⟩, h5⟩ => ?_
    have h3' : r.val ≫ ((A.cleavage.pullback g).map p').val = l.val ≫ v₁.val := congrArg (fun k => k.val) h3
    have h4' : r.val ≫ ((A.cleavage.pullback g).map q').val = l.val ≫ v₂.val := congrArg (fun k => k.val) h4
    refine ⟨Z', p', q', d ≫ m.map (r.val ≫ A.cleavage.transport g Z'), ?_, ?_⟩
    · change (d ≫ m.map (r.val ≫ A.cleavage.transport g Z')) ≫ m.map p'.val = (h'' ≫ h') ≫ a
      have o : (r.val ≫ A.cleavage.transport g Z') ≫ p'.val = l.val ≫ t ≫ u₁ := by
        rw [Category.assoc, ← A.cleavage.transport_natural, reassoc_of% h3', hv₁]
      rw [Category.assoc, ← m.map_comp, o, m.map_comp, m.map_comp, reassoc_of% h5]
      simp [h1]
    · change (d ≫ m.map (r.val ≫ A.cleavage.transport g Z')) ≫ m.map q'.val = (h'' ≫ h') ≫ b
      have o : (r.val ≫ A.cleavage.transport g Z') ≫ q'.val = l.val ≫ t ≫ u₂ := by
        rw [Category.assoc, ← A.cleavage.transport_natural, reassoc_of% h4', hv₂]
      rw [Category.assoc, ← m.map_comp, o, m.map_comp, m.map_comp, reassoc_of% h5]
      simp [h2]
  · change V ⟶ m.obj Y₁.val at a
    refine (h.parallel a u.val v.val e).bind fun W h' ⟨X, j, c, h1, h2⟩ => ?_
    obtain ⟨X₀, t, htX, hX₀⟩ : ∃ (X₀ : Fiber p (p.obj X)) (t : X₀.val ⟶ X), IsIso (m.map t) ∧
        p.IsHomLift (𝟙 (p.obj X)) t := ⟨⟨X, rfl⟩, 𝟙 X, inferInstance, inferInstance⟩
    obtain ⟨g, hg⟩ := exists_isHomLift X₀ Y₁ (t ≫ j)
    have h1' : (t ≫ j) ≫ u.val = (t ≫ j) ≫ v.val := by rw [Category.assoc, h1, Category.assoc]
    obtain ⟨j', hj'⟩ := exists_vertical g _ (A.cleavage.transport_isCartesian g Y₁) (t ≫ j) hg
    have e' : j' ≫ (A.cleavage.pullback g).map u = j' ≫ (A.cleavage.pullback g).map v := by
      refine Subtype.ext ?_
      have hl : ∀ q : X₀ ⟶ (A.cleavage.pullback g).obj Y₂, p.IsHomLift (𝟙 _) q.val := fun q => q.2
      have hl₁ := hl (j' ≫ (A.cleavage.pullback g).map u)
      have hl₂ := hl (j' ≫ (A.cleavage.pullback g).map v)
      refine IsCartesian.ext p g (A.cleavage.transport g Y₂) _ _ ?_
      rw [fiber_comp_val, fiber_comp_val, Category.assoc, Category.assoc, A.cleavage.transport_natural,
        A.cleavage.transport_natural, reassoc_of% hj', reassoc_of% hj']
      simpa using h1'
    refine (fibre_factor (hcf _) (c ≫ inv (m.map t)) ((hA g).parallel j' u v e')).mono
      fun W' h'' ⟨Z, l, d, ⟨Z', i', r, h3, h4⟩, h5⟩ => ?_
    have h4' : r.val ≫ ((A.cleavage.pullback g).map i').val = l.val ≫ j'.val := congrArg (fun k => k.val) h4
    refine ⟨Z', i', d ≫ m.map (r.val ≫ A.cleavage.transport g Z'), h3, ?_⟩
    change (d ≫ m.map (r.val ≫ A.cleavage.transport g Z')) ≫ m.map i'.val = (h'' ≫ h') ≫ a
    have o : (r.val ≫ A.cleavage.transport g Z') ≫ i'.val = l.val ≫ t ≫ j := by
      rw [Category.assoc, ← A.cleavage.transport_natural, reassoc_of% h4', hj']
    rw [Category.assoc, ← m.map_comp, o, m.map_comp, m.map_comp, reassoc_of% h5]
    simp [h2]

include hm in
/-- VI.8.2.2, (ii) ⇔ (iv): a functor on the total site that inverts the cartesian arrows is a morphism of sites iff its
restrictions to the fibres are morphisms of sites. -/
theorem isSiteFunctor_total_iff [IsCofiltered I]
    (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsCoveringFlat (A.topology i)) :
    IsSiteFunctor m A.totalTopology K ↔
      ∀ i, IsSiteFunctor ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m) (A.topology i) K := by
  constructor
  · exact fun h i => ⟨A.isCoveringFlat_fibre hm hA h.cover h.flat i, A.coverPreserving_total_iff.1 h.cover i⟩
  · exact fun h => ⟨A.isCoveringFlat_of_fibres hm fun i => (h i).flat, A.coverPreserving_total_iff.2 fun i => (h i).cover⟩

end Total

/-! ### The limit site -/

section Limit

variable [p.IsFibered] {L : Type u₃} [Category.{v₃} L] (Q : C ⥤ L)

/-- VI.8.2.2, 8.2.3: the topology of the limit site. It is the coarsest topology for which `Q` keeps covering sieves. See
`isContinuous_limitTopology` and `limitTopology_le` for SGA's words: the coarsest topology for which `Q` is continuous. -/
def limitTopology : GrothendieckTopology L where
  sieves X := {S | ∀ T : GrothendieckTopology L, CoverPreserving A.totalTopology T Q → S ∈ T X}
  top_mem' X T _ := T.top_mem X
  pullback_stable' _ _ _ f hS T hT := T.pullback_stable f (hS T hT)
  transitive' _ _ hS R hR T hT := T.transitive (hS T hT) R fun _ _ hf => hR hf T hT

omit [p.IsFibered] in
theorem coverPreserving_limitTopology : CoverPreserving A.totalTopology (A.limitTopology Q) Q :=
  ⟨fun hS _ hT => hT.cover_preserve hS⟩

omit [p.IsFibered] in
/-- The topology of the limit site is coarser than each topology for which `Q` is continuous. -/
theorem limitTopology_le (T : GrothendieckTopology L) [Q.IsContinuous A.totalTopology T] : A.limitTopology Q ≤ T :=
  fun _ _ hS => hS T (CoverPreserving.of_isContinuous _ _ _)

variable [IsCofiltered I] [Q.IsLocalization (cartesianArrows p)]

/-- VI.8.2.3 1): `Q` is a morphism from the limit site to the total site. -/
theorem isSiteFunctor_localization : IsSiteFunctor Q A.totalTopology (A.limitTopology Q) := by
  have : RepresentablyFlat Q := representablyFlat_of_fractions (cartesianArrows p) Q
  exact ⟨Functor.isCoveringFlat_of_representablyFlat Q _, A.coverPreserving_limitTopology Q⟩

/-- `Q` is continuous for the topology of the limit site. -/
theorem isContinuous_limitTopology : Q.IsContinuous A.totalTopology (A.limitTopology Q) :=
  (A.isSiteFunctor_localization Q).flat.isContinuous (A.isSiteFunctor_localization Q).cover

omit [p.IsFibered] [IsCofiltered I] [Q.IsLocalization (cartesianArrows p)] in
/-- VI.8.2.4 2): the topology of the limit site is the coarsest one for which the functors from the fibres are
continuous. -/
theorem limitTopology_le_of_fibres (T : GrothendieckTopology L)
    (hT : ∀ i, ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q).IsContinuous (A.topology i) T) : A.limitTopology Q ≤ T := by
  have := (A.isContinuous_totalTopology_iff T Q).2 hT
  exact A.limitTopology_le Q T

variable {D : Type u₄} [Category.{v₄} D] {K : GrothendieckTopology D} (n : L ⥤ D)

omit A in
include p in
/-- VI.8.2.2, (ii) ⇒ (i), flatness. -/
theorem isCoveringFlat_of_localization (h : (Q ⋙ n).IsCoveringFlat K) : n.IsCoveringFlat K := by
  have := Localization.essSurj Q (cartesianArrows p)
  refine ⟨fun V => ?_, fun {V y₁ y₂} a b => ?_, fun {V y₁ y₂} a u v e => ?_⟩
  · exact (h.nonempty V).mono fun W _ ⟨X, hX⟩ => ⟨Q.obj X, hX⟩
  · let e₁ := Q.objObjPreimageIso y₁
    let e₂ := Q.objObjPreimageIso y₂
    refine (h.pair (X := Q.objPreimage y₁) (Y := Q.objPreimage y₂) (a ≫ n.map e₁.inv) (b ≫ n.map e₂.inv)).mono
      fun W h' ⟨Z, p', q', c, h1, h2⟩ => ⟨Q.obj Z, Q.map p' ≫ e₁.hom, Q.map q' ≫ e₂.hom, c, ?_, ?_⟩
    · have h1' : c ≫ n.map (Q.map p') = h' ≫ a ≫ n.map e₁.inv := h1
      rw [n.map_comp, reassoc_of% h1', ← n.map_comp, Iso.inv_hom_id, n.map_id, Category.comp_id]
    · have h2' : c ≫ n.map (Q.map q') = h' ≫ b ≫ n.map e₂.inv := h2
      rw [n.map_comp, reassoc_of% h2', ← n.map_comp, Iso.inv_hom_id, n.map_id, Category.comp_id]
  · let e₁ := Q.objObjPreimageIso y₁
    let e₂ := Q.objObjPreimageIso y₂
    -- Write both arrows as fractions with one denominator `s`.
    obtain ⟨X', s, f, f', hs, hu', hv'⟩ : ∃ (X' : C) (s : X' ⟶ Q.objPreimage y₁) (f f' : X' ⟶ Q.objPreimage y₂)
        (_ : IsIso (Q.map s)), Q.map s ≫ e₁.hom ≫ u ≫ e₂.inv = Q.map f ∧
          Q.map s ≫ e₁.hom ≫ v ≫ e₂.inv = Q.map f' := by
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) (e₁.hom ≫ u ≫ e₂.inv)
      obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q (cartesianArrows p)
        (Q.map φ.s ≫ e₁.hom ≫ v ≫ e₂.inv)
      have h1 : Q.map φ.s ≫ e₁.hom ≫ u ≫ e₂.inv = Q.map φ.f := by
        rw [hφ]
        exact φ.map_s_comp_map Q _
      have h2 : Q.map ψ.s ≫ Q.map φ.s ≫ e₁.hom ≫ v ≫ e₂.inv = Q.map ψ.f := by
        rw [hψ]
        exact ψ.map_s_comp_map Q _
      refine ⟨ψ.X', ψ.s ≫ φ.s, ψ.s ≫ φ.f, ψ.f, ?_, ?_, ?_⟩
      · exact Localization.inverts Q (cartesianArrows p) _
          ((cartesianArrows p).comp_mem _ _ ψ.hs φ.hs)
      · rw [Q.map_comp, Q.map_comp, Category.assoc, h1]
      · rw [Q.map_comp, Category.assoc, h2]
    let a' : V ⟶ n.obj (Q.obj X') := a ≫ n.map e₁.inv ≫ n.map (inv (Q.map s))
    have ha' : a' ≫ n.map (Q.map s ≫ e₁.hom) = a := by
      simp only [a', Category.assoc, ← n.map_comp]
      simp
    have e' : a' ≫ (Q ⋙ n).map f = a' ≫ (Q ⋙ n).map f' := by
      change a' ≫ n.map (Q.map f) = a' ≫ n.map (Q.map f')
      rw [← hu', ← hv']
      have o : ∀ w : y₁ ⟶ y₂, a' ≫ n.map (Q.map s ≫ e₁.hom ≫ w ≫ e₂.inv) = (a ≫ n.map w) ≫ n.map e₂.inv := by
        intro w
        rw [show Q.map s ≫ e₁.hom ≫ w ≫ e₂.inv = (Q.map s ≫ e₁.hom) ≫ w ≫ e₂.inv by simp, n.map_comp,
          reassoc_of% ha', n.map_comp, Category.assoc]
      rw [o u, o v, e]
    refine (h.parallel a' f f' e').mono fun W h' ⟨Z, i, c, h1, h2⟩ => ⟨Q.obj Z, Q.map (i ≫ s) ≫ e₁.hom, c, ?_, ?_⟩
    · have o1 : (Q.map (i ≫ s) ≫ e₁.hom) ≫ u = Q.map (i ≫ f) ≫ e₂.hom := by
        rw [← cancel_mono e₂.inv, Q.map_comp, Q.map_comp, ← hu']
        simp
      have o2 : (Q.map (i ≫ s) ≫ e₁.hom) ≫ v = Q.map (i ≫ f') ≫ e₂.hom := by
        rw [← cancel_mono e₂.inv, Q.map_comp, Q.map_comp, ← hv']
        simp
      rw [o1, o2, h1]
    · have h2' : c ≫ n.map (Q.map i) = h' ≫ a' := h2
      rw [Q.map_comp, Category.assoc, n.map_comp, reassoc_of% h2', ha']

/-- VI.8.2.2, (i) ⇔ (ii): a functor on the limit site is a morphism of sites iff its composite with `Q` is a morphism of
sites on the total site. -/
theorem isSiteFunctor_limit_iff_total :
    IsSiteFunctor n (A.limitTopology Q) K ↔ IsSiteFunctor (Q ⋙ n) A.totalTopology K := by
  constructor
  · exact fun h => (A.isSiteFunctor_localization Q).comp h
  · intro h
    have hn := isCoveringFlat_of_localization (p := p) Q n h.flat
    refine ⟨hn, ⟨fun {X S} hS => ?_⟩⟩
    refine hS hn.inducedTopology ⟨fun {X S} hS => ?_⟩
    rw [hn.mem_inducedTopology_iff, ← Sieve.functorPushforward_comp]
    exact h.cover.cover_preserve hS

/-- VI.8.2.2, (i) ⇔ (iv): a functor on the limit site is a morphism of sites iff its restrictions to the fibres are
morphisms of sites. -/
theorem isSiteFunctor_limit_iff
    (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsCoveringFlat (A.topology i)) :
    IsSiteFunctor n (A.limitTopology Q) K ↔
      ∀ i, IsSiteFunctor ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q ⋙ n) (A.topology i) K := by
  rw [A.isSiteFunctor_limit_iff_total Q n]
  refine A.isSiteFunctor_total_iff ?_ hA
  intro X Y f hf
  have := Localization.inverts Q (cartesianArrows p) f hf
  exact inferInstanceAs (IsIso (n.map (Q.map f)))

/-- VI.8.2.3 1): the functors from the fibres to the limit site are morphisms of sites. -/
theorem isSiteFunctor_fibre
    (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsCoveringFlat (A.topology i)) (i : I) :
    IsSiteFunctor ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q) (A.topology i) (A.limitTopology Q) := by
  refine (A.isSiteFunctor_limit_iff Q (𝟭 L) hA).1 ⟨?_, ⟨fun {X S} hS => ?_⟩⟩ i
  · exact Functor.isCoveringFlat_of_representablyFlat _ _
  · rwa [Sieve.functorPushforward_id]

variable (K) in
/-- The functors from the limit site to `D` that are morphisms of sites. -/
def limitSiteFunctors : ObjectProperty (L ⥤ D) := fun n => IsSiteFunctor n (A.limitTopology Q) K

variable (K) in
/-- The functors from the fibred site to `D` that invert the cartesian arrows and are morphisms of sites on the fibres.
These are the cartesian morphisms of fibred sites from `D × I` to `C`: see `invertingEquivCartesian`. -/
def fibredSiteFunctors : ObjectProperty (C ⥤ D) := fun m => (cartesianArrows p).IsInvertedBy m ∧
  ∀ i, IsSiteFunctor ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ m) (A.topology i) K

variable (K) in
/-- VI.8.2.3 2): the functor that sends a morphism from a site `D` to the limit site to the family of its components. -/
def limitSiteRestriction
    (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsCoveringFlat (A.topology i)) :
    (A.limitSiteFunctors Q K).FullSubcategory ⥤ (A.fibredSiteFunctors K).FullSubcategory :=
  (A.fibredSiteFunctors K).lift ((A.limitSiteFunctors Q K).ι ⋙ (whiskeringLeft C L D).obj Q) fun n => by
    refine ⟨fun X Y f hf => ?_, (A.isSiteFunctor_limit_iff Q n.obj hA).1 n.property⟩
    have := Localization.inverts Q (cartesianArrows p) f hf
    exact inferInstanceAs (IsIso (n.obj.map (Q.map f)))

/-- VI.8.2.3 2): the limit site is the limit of the fibres, in the 2-category of sites. The morphisms from a site `D` to the
limit site are the same as the compatible families of morphisms from `D` to the fibres. (SGA says this with topoi. A
topos is a site, with its canonical topology.) -/
theorem isEquivalence_limitSiteRestriction
    (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsCoveringFlat (A.topology i)) :
    (A.limitSiteRestriction Q K hA).IsEquivalence where
  faithful := ⟨fun {n n'} a b h => by
    have := Localization.faithful_whiskeringLeft Q (cartesianArrows p) D
    refine ObjectProperty.hom_ext _ (((whiskeringLeft C L D).obj Q).map_injective ?_)
    exact congrArg (fun k => k.hom) h⟩
  full := ⟨fun {n n'} a => by
    have := Localization.full_whiskeringLeft Q (cartesianArrows p) D
    obtain ⟨b, hb⟩ := ((whiskeringLeft C L D).obj Q).map_surjective a.hom
    exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ hb⟩⟩
  essSurj := ⟨fun m => by
    let n : L ⥤ D := Localization.lift m.obj m.property.1 Q
    let e : Q ⋙ n ≅ m.obj := Localization.fac m.obj m.property.1 Q
    have hn : IsSiteFunctor n (A.limitTopology Q) K := by
      rw [A.isSiteFunctor_limit_iff Q n hA]
      exact fun i => (m.property.2 i).of_iso (isoWhiskerLeft _ e.symm)
    exact ⟨⟨n, hn⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

end Limit

/-! ### Small sites -/

section Small

variable {C : Type w} [SmallCategory C] {p : C ⥤ I} [p.IsFibered] [IsCofiltered I] (A : FibredSite p)
  (hA : ∀ ⦃i j : I⦄ (f : i ⟶ j), (A.cleavage.pullback f).IsMorphismOfSites (A.topology j) (A.topology i))

omit [p.IsFibered] [IsCofiltered I] in
include hA in
theorem isCoveringFlat_pullback ⦃i j : I⦄ (f : i ⟶ j) : (A.cleavage.pullback f).IsCoveringFlat (A.topology i) :=
  (Functor.isMorphismOfSites_iff (A.topology j)).1 (hA f) |>.1

include hA in
/-- VI.8.2.2, (i) ⇔ (ii) ⇔ (iv), in SGA's words: all the sites are small, and in one universe. For (iii), see
`invertingEquivCartesian`. -/
theorem tfae_limit_isMorphismOfSites {D : Type w} [SmallCategory D] (K : GrothendieckTopology D)
    (n : FibredColimit p ⥤ D) :
    List.TFAE [n.IsMorphismOfSites (A.limitTopology (cartesianArrows p).Q) K,
      ((cartesianArrows p).Q ⋙ n).IsMorphismOfSites A.totalTopology K,
      ∀ i, ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ (cartesianArrows p).Q ⋙ n).IsMorphismOfSites (A.topology i) K] := by
  have hA' := A.isCoveringFlat_pullback hA
  simp only [← isSiteFunctor_iff_isMorphismOfSites]
  tfae_have 1 ↔ 2 := A.isSiteFunctor_limit_iff_total _ n
  tfae_have 1 ↔ 3 := A.isSiteFunctor_limit_iff _ n hA'
  tfae_finish

include hA in
/-- VI.8.2.3 1), in SGA's words: the functors from the fibres to the limit site are morphisms of sites. -/
theorem isMorphismOfSites_fibre (i : I) :
    ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ (cartesianArrows p).Q).IsMorphismOfSites (A.topology i)
      (A.limitTopology (cartesianArrows p).Q) := by
  rw [← isSiteFunctor_iff_isMorphismOfSites]
  exact A.isSiteFunctor_fibre _ (A.isCoveringFlat_pullback hA) i

end Small

end FibredSite

end SGA.SGA4.ExposeVI
