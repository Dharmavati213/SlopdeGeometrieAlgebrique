/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Comparing `Ext` groups along an exact functor, up to restriction

Let `r : E ⥤ E'` be an exact functor between abelian categories, where `E` has enough injectives. Let `P X` in `E` and `P' X` in
`E'` be objects that depend on an object `X` of a category `C`, with maps `u : P' X ⟶ r (P X)`. Then there are maps
`Ext^q(P X, G) → Ext^q(P' X, r G)` (`compareExt`).

Suppose that, in degree 0, these maps become bijective after restriction along arrows `X' ⟶ X` of a class `W`, and that
`Ext^q(P' X, r J) = 0` for injective `J` and `q ≥ 1`. Then the same is true in every degree (`compareExt_spec`). This is the
usual argument of shifting degrees. It is used for the cohomology of a limit of sites (SGA 4 VI 8.7).
-/

universe w w' v v' u u' v₁ u₁

open CategoryTheory CategoryTheory.Abelian Limits

namespace SGA.SGA4.ExposeVI

variable {E : Type u} [Category.{v} E] [Abelian E] [HasExt.{w} E] {E' : Type u'} [Category.{v'} E'] [Abelian E']
  [HasExt.{w'} E'] {r : E ⥤ E'} [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]
  {C : Type u₁} [Category.{v₁} C] {P : C ⥤ E} {P' : C ⥤ E'} (u : P' ⟶ P ⋙ r)

/-- The map `Ext^q(P X, G) → Ext^q(P' X, r G)`. -/
noncomputable def compareExt {X : C} {G : E} {q : ℕ} (x : Ext (P.obj X) G q) : Ext (P'.obj X) (r.obj G) q :=
  (Ext.mk₀ (u.app X)).comp (x.mapExactFunctor r) (zero_add q)

theorem compareExt_add {X : C} {G : E} {q : ℕ} (x y : Ext (P.obj X) G q) :
    compareExt u (x + y) = compareExt u x + compareExt u y := by
  rw [compareExt, Ext.mapExactFunctor_add, Ext.comp_add, compareExt, compareExt]

/-- Composition of `Ext` classes is compatible with differences. -/
theorem ext_comp_sub {X Y Z : E} {a b c : ℕ} (α : Ext X Y a) (β₁ β₂ : Ext Y Z b) (h : a + b = c) :
    α.comp (β₁ - β₂) h = α.comp β₁ h - α.comp β₂ h := by
  rw [sub_eq_add_neg, sub_eq_add_neg, Ext.comp_add, Ext.comp_neg]

theorem compareExt_sub {X : C} {G : E} {q : ℕ} (x y : Ext (P.obj X) G q) :
    compareExt u (x - y) = compareExt u x - compareExt u y := by
  rw [eq_sub_iff_add_eq, ← compareExt_add, sub_add_cancel]

theorem compareExt_zero {X : C} {G : E} {q : ℕ} : compareExt u (0 : Ext (P.obj X) G q) = 0 := by
  rw [compareExt, Ext.mapExactFunctor_zero, Ext.comp_zero]

theorem compareExt_mk₀ {X : C} {G : E} (y : P.obj X ⟶ G) :
    compareExt u (Ext.mk₀ y) = Ext.mk₀ (u.app X ≫ r.map y) := by
  rw [compareExt, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- The comparison map is compatible with restriction. -/
theorem compareExt_restrict {X X' : C} (t : X' ⟶ X) {G : E} {q : ℕ} (x : Ext (P.obj X) G q) :
    compareExt u ((Ext.mk₀ (P.map t)).comp x (zero_add q)) = (Ext.mk₀ (P'.map t)).comp (compareExt u x) (zero_add q) := by
  rw [compareExt, compareExt, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  exact congrArg (fun k => (Ext.mk₀ k).comp _ _) (u.naturality t).symm

/-- The comparison map is compatible with maps of the second variable. -/
theorem compareExt_comp_mk₀ {X : C} {G G' : E} (f : G ⟶ G') {q : ℕ} (x : Ext (P.obj X) G q) :
    compareExt u (x.comp (Ext.mk₀ f) (add_zero q)) = (compareExt u x).comp (Ext.mk₀ (r.map f)) (add_zero q) := by
  rw [compareExt, compareExt, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

/-- The comparison map is compatible with the connecting maps. -/
theorem compareExt_comp_extClass {X : C} {S : ShortComplex E} (hS : S.ShortExact) {q q' : ℕ} (h : q + 1 = q')
    (x : Ext (P.obj X) S.X₃ q) :
    compareExt u (x.comp hS.extClass h) = (compareExt u x).comp (hS.map_of_exact r).extClass h := by
  rw [compareExt, compareExt, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.comp_assoc _ _ _ _ h (by omega)]

variable (W : MorphismProperty C) [W.IsStableUnderComposition] [EnoughInjectives E]
  (hA : ∀ (G : E) (X : C) (x : P'.obj X ⟶ r.obj G), ∃ (X' : C) (t : X' ⟶ X) (y : P.obj X' ⟶ G),
    W t ∧ u.app X' ≫ r.map y = P'.map t ≫ x)
  (hB : ∀ (G : E) (X : C) (y : P.obj X ⟶ G), u.app X ≫ r.map y = 0 → ∃ (X' : C) (t : X' ⟶ X), W t ∧ P.map t ≫ y = 0)
  (hJ : ∀ (J : E) [Injective J] (X : C) (q : ℕ), 1 ≤ q → Subsingleton (Ext (P'.obj X) (r.obj J) q))

include hA hB hJ in
/-- If the comparison maps become bijective after restriction in degree 0, and the images of the injective objects are acyclic,
then they become bijective after restriction in every degree. -/
theorem compareExt_spec (q : ℕ) :
    (∀ (G : E) (X : C) (x : Ext (P'.obj X) (r.obj G) q), ∃ (X' : C) (t : X' ⟶ X) (y : Ext (P.obj X') G q),
      W t ∧ compareExt u y = (Ext.mk₀ (P'.map t)).comp x (zero_add q)) ∧
    (∀ (G : E) (X : C) (y : Ext (P.obj X) G q), compareExt u y = 0 →
      ∃ (X' : C) (t : X' ⟶ X), W t ∧ (Ext.mk₀ (P.map t)).comp y (zero_add q) = 0) := by
  induction q with
  | zero =>
    constructor
    · intro G X x
      obtain ⟨x, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      obtain ⟨X', t, y, ht, hy⟩ := hA G X x
      exact ⟨X', t, Ext.mk₀ y, ht, by rw [compareExt_mk₀, hy, Ext.mk₀_comp_mk₀]⟩
    · intro G X y hy
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [compareExt_mk₀] at hy
      obtain ⟨X', t, ht, h⟩ := hB G X y ((Ext.mk₀_bijective _ _).1 (hy.trans (Ext.mk₀_zero _ _).symm))
      exact ⟨X', t, ht, by rw [Ext.mk₀_comp_mk₀, h, Ext.mk₀_zero]⟩
  | succ q ih =>
    obtain ⟨ihA, ihB⟩ := ih
    constructor
    · intro G X x
      let S : ShortComplex E := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_cokernel _
          mono_f := inferInstanceAs (Mono (Injective.ι G))
          epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι G))) }
      have h0 : x.comp (Ext.mk₀ (S.map r).f) (add_zero (q + 1)) = 0 :=
        (hJ (Injective.under G) X (q + 1) (by omega)).elim _ _
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ (hS.map_of_exact r) x h0 (n₀ := q) rfl
      obtain ⟨X', t, y, ht, hy⟩ := ihA S.X₃ X z
      refine ⟨X', t, y.comp hS.extClass rfl, ht, ?_⟩
      rw [compareExt_comp_extClass, hy, ← hz]
      exact Ext.comp_assoc _ _ _ _ _ (by omega)
    · intro G X y hy
      let S : ShortComplex E := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_cokernel _
          mono_f := inferInstanceAs (Mono (Injective.ι G))
          epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι G))) }
      have hinj : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
      have h0 : y.comp (Ext.mk₀ S.f) (add_zero (q + 1)) = 0 := (Ext.subsingleton_of_injective _ S.X₂ q).elim _ _
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hS y h0 (n₀ := q) rfl
      have h1 : (compareExt u z).comp (hS.map_of_exact r).extClass (rfl : q + 1 = q + 1) = 0 := by
        rw [← compareExt_comp_extClass u hS, hz, hy]
      obtain ⟨z', hz'⟩ := Ext.covariant_sequence_exact₃ _ (hS.map_of_exact r) _ _ h1
      obtain ⟨X', t, z'', ht, hz''⟩ := ihA S.X₂ X z'
      obtain ⟨X'', t', ht', h2⟩ := ihB S.X₃ X' ((Ext.mk₀ (P.map t)).comp z (zero_add q) -
        z''.comp (Ext.mk₀ S.g) (add_zero q)) (by
          rw [compareExt_sub, compareExt_restrict, compareExt_comp_mk₀, hz'', ← hz']
          have h3 : ((Ext.mk₀ (P'.map t)).comp z' (zero_add q)).comp (Ext.mk₀ (r.map S.g)) (add_zero q) =
              (Ext.mk₀ (P'.map t)).comp (z'.comp (Ext.mk₀ (S.map r).g) (add_zero q)) (zero_add q) :=
            Ext.comp_assoc_of_third_deg_zero _ _ _ _
          exact sub_eq_zero.2 h3.symm)
      refine ⟨X'', t' ≫ t, W.comp_mem _ _ ht' ht, ?_⟩
      rw [ext_comp_sub, sub_eq_zero] at h2
      have h4 : (Ext.mk₀ (P.map t')).comp ((Ext.mk₀ (P.map t)).comp y (zero_add (q + 1))) (zero_add (q + 1)) =
          (((Ext.mk₀ (P.map t')).comp (z''.comp (Ext.mk₀ S.g) (add_zero q)) (zero_add q))).comp hS.extClass rfl := by
        rw [← h2, ← hz, Ext.comp_assoc _ _ hS.extClass (zero_add q) rfl (by omega),
          Ext.comp_assoc _ _ hS.extClass (zero_add q) rfl (by omega)]
      rw [P.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h4,
        Ext.comp_assoc _ _ hS.extClass (zero_add q) rfl (by omega), Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero, Ext.comp_zero]

include hA hB hJ in
/-- The special case without restriction: if `W` contains only isomorphisms, then the comparison maps are bijective. -/
theorem compareExt_bijective (hW : ∀ ⦃X Y : C⦄ (t : X ⟶ Y), W t → IsIso t) (G : E) (X : C) (q : ℕ) :
    Function.Bijective (compareExt u : Ext (P.obj X) G q → Ext (P'.obj X) (r.obj G) q) := by
  obtain ⟨h1, h2⟩ := compareExt_spec u W hA hB hJ q
  constructor
  · intro a b hab
    have h3 : compareExt u (a - b) = 0 := by rw [compareExt_sub, hab, sub_self]
    obtain ⟨X', t, ht, h4⟩ := h2 G X _ h3
    have := hW t ht
    have h5 := congrArg (fun k => (Ext.mk₀ (inv (P.map t))).comp k (zero_add q)) h4
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.mk₀_id_comp, Ext.comp_zero] at h5
    exact sub_eq_zero.1 h5
  · intro x
    obtain ⟨X', t, y, ht, hy⟩ := h1 G X x
    have := hW t ht
    refine ⟨(Ext.mk₀ (P.map (inv t))).comp y (zero_add q), ?_⟩
    rw [compareExt_restrict, hy, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← P'.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]

end SGA.SGA4.ExposeVI
