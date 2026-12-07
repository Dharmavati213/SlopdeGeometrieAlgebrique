/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# `Ext` and filtered colimits

Let `F : I ⥤ A` be a filtered diagram in an abelian category. We say with elements that the map
`colim Ext^q(X, F_i) → Ext^q(X, colim F_i)` is bijective: every class over the colimit comes from
some `F_i`, and a class over `F_i` that dies over the colimit dies over some `F_j`.

* `Ext.isIso_colimit_post_iff`: this is the same as `IsIso (colimit.post F (extFunctorObj X q))`.
* `Ext.isIso_colimit_post_of_shortExact`: if `0 → X → Y → Z → 0` is exact and `Ext^q(X, -)`,
  `Ext^q(Y, -)` commute with the colimit for all `q`, then so does `Ext^q(Z, -)`.
* `Ext.CommutesWithColimit.subsingleton`: a filtered colimit of objects with `Ext^q(X, F_i) = 0` has
  `Ext^q(X, colim F_i) = 0`.
-/

universe w v u

namespace CategoryTheory.Abelian.Ext

open Limits

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {I : Type w} [SmallCategory I]
  [IsFiltered I] (F : I ⥤ A) [HasColimit F]

/-- The map `Ext^q(X, F_i) → Ext^q(X, colim F)`. -/
noncomputable def toColimit (X : A) (q : ℕ) (i : I) (x : Ext.{w} X (F.obj i) q) :
    Ext.{w} X (colimit F) q :=
  x.comp (mk₀ (colimit.ι F i)) (add_zero q)

/-- The map `Ext^q(X, F_i) → Ext^q(X, F_j)` of an arrow `i → j`. -/
noncomputable def transition (X : A) (q : ℕ) {i j : I} (a : i ⟶ j) (x : Ext.{w} X (F.obj i) q) :
    Ext.{w} X (F.obj j) q :=
  x.comp (mk₀ (F.map a)) (add_zero q)

omit [IsFiltered I] in
theorem toColimit_transition {X : A} {q : ℕ} {i j : I} (a : i ⟶ j) (x : Ext.{w} X (F.obj i) q) :
    toColimit F X q j (transition F X q a x) = toColimit F X q i x := by
  rw [toColimit, transition, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, colimit.w]
  rfl

omit [IsFiltered I] [HasColimit F] in
theorem transition_transition {X : A} {q : ℕ} {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (x : Ext.{w} X (F.obj i) q) :
    transition F X q b (transition F X q a x) = transition F X q (a ≫ b) x := by
  rw [transition, transition, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, ← F.map_comp]
  rfl

/-- `Ext^q(X, -)` commutes with the colimit of `F`, said with elements. -/
structure CommutesWithColimit (X : A) (q : ℕ) : Prop where
  exists_rep (x : Ext.{w} X (colimit F) q) : ∃ i y, toColimit F X q i y = x
  exists_eq_zero {i : I} (x : Ext.{w} X (F.obj i) q) (hx : toColimit F X q i x = 0) :
    ∃ (j : I) (a : i ⟶ j), transition F X q a x = 0

/-- The definition with elements agrees with the one with `colimit.post`. -/
theorem isIso_colimit_post_iff (X : A) (q : ℕ) :
    IsIso (colimit.post F (extFunctorObj.{w} X q)) ↔ CommutesWithColimit F X q := by
  have hι (i : I) (y : Ext.{w} X (F.obj i) q) :
      colimit.post F (extFunctorObj.{w} X q) (colimit.ι (F ⋙ extFunctorObj.{w} X q) i y) =
        toColimit F X q i y :=
    ConcreteCategory.congr_hom (colimit.ι_post F (extFunctorObj.{w} X q) i) y
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x ↦ ?_, fun {i} x hx ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hsurj x
      obtain ⟨i, y, rfl⟩ := Concrete.colimit_exists_rep (F ⋙ extFunctorObj.{w} X q) z
      exact ⟨i, y, (hι i y).symm.trans hz⟩
    · have h0 : colimit.ι (F ⋙ extFunctorObj.{w} X q) i x =
          colimit.ι (F ⋙ extFunctorObj.{w} X q) i 0 :=
        hinj ((hι i x).trans (hx.trans ((map_zero _).symm.trans
          (congrArg _ (map_zero (colimit.ι (F ⋙ extFunctorObj.{w} X q) i).hom).symm))))
      obtain ⟨j, a, b, hab⟩ := Concrete.colimit_exists_of_rep_eq (F ⋙ extFunctorObj.{w} X q) _ _ h0
      exact ⟨j, a, hab.trans (map_zero ((F ⋙ extFunctorObj.{w} X q).map b).hom)⟩
  · intro h
    constructor
    · refine (injective_iff_map_eq_zero (colimit.post F (extFunctorObj.{w} X q)).hom).2 fun z hz ↦
        ?_
      obtain ⟨i, y, rfl⟩ := Concrete.colimit_exists_rep (F ⋙ extFunctorObj.{w} X q) z
      obtain ⟨j, a, ha⟩ := h.exists_eq_zero y ((hι i y).symm.trans hz)
      have hw := ConcreteCategory.congr_hom (colimit.w (F ⋙ extFunctorObj.{w} X q) a) y
      refine hw.symm.trans ?_
      exact (congrArg (colimit.ι (F ⋙ extFunctorObj.{w} X q) j) ha).trans
        (map_zero (colimit.ι (F ⋙ extFunctorObj.{w} X q) j).hom)
    · intro x
      obtain ⟨i, y, hy⟩ := h.exists_rep x
      exact ⟨colimit.ι (F ⋙ extFunctorObj.{w} X q) i y, (hι i y).trans hy⟩

variable {F}

omit [IsFiltered I] in
/-- If `Ext^q(X, F_i) = 0` for all `i` and `Ext^q(X, -)` commutes with the colimit, then
`Ext^q(X, colim F) = 0`. -/
theorem CommutesWithColimit.subsingleton {X : A} {q : ℕ} (h : CommutesWithColimit F X q)
    (h0 : ∀ i, Subsingleton (Ext.{w} X (F.obj i) q)) : Subsingleton (Ext.{w} X (colimit F) q) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := h.exists_rep x
  have := h0 i
  rw [Subsingleton.elim y 0, toColimit, zero_comp]

omit [IsFiltered I] in
/-- `Ext^q(X, -)` and `Ext^q(X', -)` commute with the same colimits if `X` and `X'` are isomorphic.
-/
theorem CommutesWithColimit.of_iso {X X' : A} (e : X ≅ X') {q : ℕ} (h : CommutesWithColimit F X q) :
    CommutesWithColimit F X' q where
  exists_rep x := by
    obtain ⟨i, y, hy⟩ := h.exists_rep ((mk₀ e.hom).comp x (zero_add q))
    refine ⟨i, (mk₀ e.inv).comp y (zero_add q), ?_⟩
    rw [toColimit] at hy ⊢
    rw [comp_assoc_of_third_deg_zero, hy, ← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀,
      e.inv_hom_id, mk₀_id_comp]
  exists_eq_zero {i} x hx := by
    obtain ⟨j, a, ha⟩ := h.exists_eq_zero ((mk₀ e.hom).comp x (zero_add q)) (by
      rw [toColimit] at hx ⊢
      rw [comp_assoc_of_third_deg_zero, hx, comp_zero])
    refine ⟨j, a, ?_⟩
    rw [transition] at ha ⊢
    rw [comp_assoc_of_third_deg_zero] at ha
    have h₁ := congrArg (fun z ↦ (mk₀ e.inv).comp z (zero_add q)) ha
    simp only [comp_zero] at h₁
    rwa [← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, e.inv_hom_id, mk₀_id_comp] at h₁

section ShortExact

variable {S : ShortComplex A} (hS : S.ShortExact)

omit [IsFiltered I] in
theorem toColimit_precomp {X Y : A} (f : X ⟶ Y) {q : ℕ} {i : I} (x : Ext.{w} Y (F.obj i) q) :
    toColimit F X q i ((mk₀ f).comp x (zero_add q)) =
      (mk₀ f).comp (toColimit F Y q i x) (zero_add q) := by
  rw [toColimit, toColimit, comp_assoc_of_third_deg_zero]

omit [IsFiltered I] [HasColimit F] in
theorem transition_precomp {X Y : A} (f : X ⟶ Y) {q : ℕ} {i j : I} (a : i ⟶ j)
    (x : Ext.{w} Y (F.obj i) q) : transition F X q a ((mk₀ f).comp x (zero_add q)) =
      (mk₀ f).comp (transition F Y q a x) (zero_add q) := by
  rw [transition, transition, comp_assoc_of_third_deg_zero]

omit [IsFiltered I] in
theorem toColimit_extClass {q q' : ℕ} (hq : 1 + q = q') {i : I} (x : Ext.{w} S.X₁ (F.obj i) q) :
    toColimit F S.X₃ q' i (hS.extClass.comp x hq) =
      hS.extClass.comp (toColimit F S.X₁ q i x) hq := by
  rw [toColimit, toColimit, comp_assoc_of_third_deg_zero]

omit [IsFiltered I] [HasColimit F] in
theorem transition_extClass {q q' : ℕ} (hq : 1 + q = q') {i j : I} (a : i ⟶ j)
    (x : Ext.{w} S.X₁ (F.obj i) q) : transition F S.X₃ q' a (hS.extClass.comp x hq) =
      hS.extClass.comp (transition F S.X₁ q a x) hq := by
  rw [transition, transition, comp_assoc_of_third_deg_zero]

omit [IsFiltered I] [HasColimit F] in
theorem transition_add {X : A} {q : ℕ} {i j : I} (a : i ⟶ j) (x y : Ext.{w} X (F.obj i) q) :
    transition F X q a (x + y) = transition F X q a x + transition F X q a y := by
  rw [transition, add_comp]
  rfl

omit [IsFiltered I] [HasColimit F] in
theorem transition_sub {X : A} {q : ℕ} {i j : I} (a : i ⟶ j) (x y : Ext.{w} X (F.obj i) q) :
    transition F X q a (x - y) = transition F X q a x - transition F X q a y := by
  rw [eq_sub_iff_add_eq, ← transition_add, sub_add_cancel]

omit [IsFiltered I] [HasColimit F] in
theorem transition_zero {X : A} {q : ℕ} {i j : I} (a : i ⟶ j) :
    transition F X q a (0 : Ext.{w} X (F.obj i) q) = 0 :=
  zero_comp _ _ _ _ _

omit [IsFiltered I] in
theorem toColimit_sub {X : A} {q : ℕ} {i : I} (x y : Ext.{w} X (F.obj i) q) :
    toColimit F X q i (x - y) = toColimit F X q i x - toColimit F X q i y := by
  rw [eq_sub_iff_add_eq, toColimit, toColimit, toColimit, ← add_comp, sub_add_cancel]

omit [IsFiltered I] in
theorem toColimit_add {X : A} {q : ℕ} {i : I} (x y : Ext.{w} X (F.obj i) q) :
    toColimit F X q i (x + y) = toColimit F X q i x + toColimit F X q i y := by
  rw [toColimit, add_comp]
  rfl

/-- Two classes over `F_i` and `F_j` with the same image in the colimit. -/
theorem CommutesWithColimit.exists_eq {X : A} {q : ℕ} (h : CommutesWithColimit F X q) {i j : I}
    (x : Ext.{w} X (F.obj i) q) (y : Ext.{w} X (F.obj j) q)
    (hxy : toColimit F X q i x = toColimit F X q j y) :
    ∃ (k : I) (a : i ⟶ k) (b : j ⟶ k), transition F X q a x = transition F X q b y := by
  let m := IsFiltered.max i j
  obtain ⟨k, c, hc⟩ := h.exists_eq_zero
    (transition F X q (IsFiltered.leftToMax i j) x - transition F X q (IsFiltered.rightToMax i j) y)
    (by rw [toColimit_sub, toColimit_transition, toColimit_transition, hxy, sub_self])
  refine ⟨k, IsFiltered.leftToMax i j ≫ c, IsFiltered.rightToMax i j ≫ c, ?_⟩
  rw [transition_sub, sub_eq_zero, transition_transition, transition_transition] at hc
  exact hc

include hS in
/-- If `0 → X → Y → Z → 0` is exact, and the functors `Ext^q(X, -)`, `Ext^q(Y, -)` commute with the
colimit for all `q`, then so do the functors `Ext^q(Z, -)`. -/
theorem CommutesWithColimit.of_shortExact (h₁ : ∀ q, CommutesWithColimit F S.X₁ q)
    (h₂ : ∀ q, CommutesWithColimit F S.X₂ q) (q : ℕ) : CommutesWithColimit F S.X₃ q where
  exists_rep x := by
    -- the image of `x` in `Ext^q(Y, -)` comes from some `F_i`, and then from `Ext^q(Z, F_j)`
    obtain ⟨i, y, hy⟩ := (h₂ q).exists_rep ((mk₀ S.g).comp x (zero_add q))
    obtain ⟨j, a, ha⟩ := (h₁ q).exists_eq_zero ((mk₀ S.f).comp y (zero_add q)) (by
      rw [toColimit_precomp, hy, ← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, S.zero, mk₀_zero,
        zero_comp])
    rw [transition_precomp] at ha
    obtain ⟨z, hz⟩ := contravariant_sequence_exact₂ hS (F.obj j) (transition F S.X₂ q a y) ha
    -- the rest comes from `Ext^{q-1}(X, -)`
    have hxz : (mk₀ S.g).comp (x - toColimit F S.X₃ q j z) (zero_add q) = 0 := by
      rw [sub_eq_add_neg, comp_add, comp_neg, ← toColimit_precomp, hz, toColimit_transition, hy,
        add_neg_cancel]
    obtain _ | q := q
    · have : Epi S.g := hS.epi_g
      obtain ⟨t, ht⟩ := (mk₀_bijective _ _).2 (x - toColimit F S.X₃ 0 j z)
      rw [← ht, mk₀_comp_mk₀, ← mk₀_zero] at hxz
      have ht0 : t = 0 := by
        rw [← cancel_epi S.g, Limits.comp_zero]
        exact (mk₀_bijective _ _).1 hxz
      rw [ht0, mk₀_zero] at ht
      exact ⟨j, z, (sub_eq_zero.1 ht.symm).symm⟩
    · obtain ⟨w, hw⟩ := contravariant_sequence_exact₃ hS (colimit F) _ hxz (add_comm 1 q)
      obtain ⟨k, w', rfl⟩ := (h₁ q).exists_rep w
      refine ⟨IsFiltered.max j k, transition F _ _ (IsFiltered.leftToMax j k) z +
        hS.extClass.comp (transition F _ _ (IsFiltered.rightToMax j k) w') (add_comm 1 q), ?_⟩
      rw [toColimit_add, toColimit_transition, toColimit_extClass, toColimit_transition, hw,
        add_sub_cancel]
  exists_eq_zero {i} x hx := by
    obtain ⟨j, a, ha⟩ := (h₂ q).exists_eq_zero ((mk₀ S.g).comp x (zero_add q)) (by
      rw [toColimit_precomp, hx, comp_zero])
    rw [transition_precomp] at ha
    obtain _ | q := q
    · have : Epi S.g := hS.epi_g
      refine ⟨j, a, ?_⟩
      obtain ⟨t, ht⟩ := (mk₀_bijective _ _).2 (transition F S.X₃ 0 a x)
      rw [← ht, mk₀_comp_mk₀, ← mk₀_zero] at ha
      have ht0 : t = 0 := by
        rw [← cancel_epi S.g, Limits.comp_zero]
        exact (mk₀_bijective _ _).1 ha
      rw [← ht, ht0, mk₀_zero]
    · obtain ⟨w, hw⟩ := contravariant_sequence_exact₃ hS (F.obj j) _ ha (add_comm 1 q)
      -- over the colimit, `w` extends to `Y`
      obtain ⟨v, hv⟩ := contravariant_sequence_exact₁ hS (colimit F) (toColimit F _ _ j w)
        (add_comm 1 q) (by rw [← toColimit_extClass, hw, toColimit_transition, hx])
      obtain ⟨k, v', rfl⟩ := (h₂ q).exists_rep v
      rw [← toColimit_precomp] at hv
      obtain ⟨l, b, c, hbc⟩ := (h₁ q).exists_eq _ _ hv
      refine ⟨l, a ≫ c, ?_⟩
      rw [← transition_transition, ← hw, transition_extClass, ← hbc, transition_precomp]
      exact hS.extClass_comp_assoc _

include hS in
/-- If `0 → X → Y → Z → 0` is exact, and the functors `Ext^q(X, -)`, `Ext^q(Y, -)` commute with the
colimit for all `q`, then so do the functors `Ext^q(Z, -)`. -/
theorem isIso_colimit_post_of_shortExact
    (h₁ : ∀ q, IsIso (colimit.post F (extFunctorObj.{w} S.X₁ q)))
    (h₂ : ∀ q, IsIso (colimit.post F (extFunctorObj.{w} S.X₂ q))) (q : ℕ) :
    IsIso (colimit.post F (extFunctorObj.{w} S.X₃ q)) :=
  (isIso_colimit_post_iff F _ q).2 (CommutesWithColimit.of_shortExact hS
    (fun q ↦ (isIso_colimit_post_iff F _ q).1 (h₁ q))
    (fun q ↦ (isIso_colimit_post_iff F _ q).1 (h₂ q)) q)

end ShortExact

end CategoryTheory.Abelian.Ext
