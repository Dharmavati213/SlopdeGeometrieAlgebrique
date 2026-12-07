/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperGood
import SGA.SGA1.ExposeXII.GAGAProperFiniteness

/-!
# SGA 1, Exposé XII, 4.4: functions take countably many values at bad points

Let `X` be proper over `ℂ`, `𝓕` a coherent analytic sheaf on `X^an`, and suppose that every coherent
analytic sheaf on every closed subscheme `Z ≠ X` is algebraic. A function on an affine open `V`
takes
only countably many values at the points of `V^an` which are not good for `𝓕`
(`exists_countable_value`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

section Value

/-- The value of a function at a point of `X^an`. -/
def val {V : X.Opens} (a : Γ(X, V)) (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) : ℂ :=
  SchemePoints.value a (pointsHomeomorph X x) (by rwa [pt_pointsHomeomorph])

/-- The constant `c` on `V`. -/
def cstOn (V : X.Opens) (c : ℂ) : Γ(X, V) :=
  X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (constHom X c)

lemma val_sub {V : X.Opens} (a b : Γ(X, V)) (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) :
    val (a - b) x hx = val a x hx - val b x hx := by
  rw [val, val, val, SchemePoints.value, SchemePoints.value, SchemePoints.value, map_sub, map_sub]

lemma val_mul {V : X.Opens} (a b : Γ(X, V)) (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) :
    val (a * b) x hx = val a x hx * val b x hx := by
  rw [val, val, val, SchemePoints.value, SchemePoints.value, SchemePoints.value, map_mul, map_mul]

lemma val_one {V : X.Opens} (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) :
    val (1 : Γ(X, V)) x hx = 1 := by
  rw [val, SchemePoints.value, map_one, map_one]

lemma val_map {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ W) :
    val (X.presheaf.map (homOfLE h).op a) x hx = val a x (h hx) :=
  SchemePoints.value_res h a _ _

omit [IsProper (X ↘ Spec (.of ℂ))] in
/-- The constant `c` is the image of `c` in the `ℂ`-algebra `Γ(X, V)`. -/
lemma cstOn_eq (V : X.Opens) (c : ℂ) : cstOn V c = algebraMap ℂ Γ(X, V) c := rfl

/-- On an affine open, the value at a point is an algebra map. -/
lemma exists_val_eq {V : X.Opens} (hV : IsAffineOpen V) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ V) : ∃ χ : Points ℂ Γ(X, V),
      pointsHomeomorph X x = SchemePoints.chart hV χ ∧ ∀ a : Γ(X, V), val a x hx = χ a := by
  obtain ⟨χ, hχ⟩ := SchemePoints.exists_chart_eq (K := ℂ) hV (pointsHomeomorph X x)
    (by rwa [pt_pointsHomeomorph])
  refine ⟨χ, hχ.symm, fun a ↦ ?_⟩
  have key : ∀ (p : SchemePoints ℂ X) (hp : p.pt ∈ V), p = SchemePoints.chart hV χ →
      SchemePoints.value a p hp = χ a := by
    rintro p hp rfl
    have h₂ : X.presheaf.map (homOfLE (le_refl V)).op a = a :=
      ConcreteCategory.congr_hom (X.presheaf.map_id (op V)) _
    rw [SchemePoints.value_chart hV (le_refl V), h₂]
  exact key _ _ hχ.symm

/-- The value of a constant. -/
lemma val_cstOn {V : X.Opens} (hV : IsAffineOpen V) (c : ℂ) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ V) : val (cstOn V c) x hx = c := by
  obtain ⟨χ, -, hχ⟩ := exists_val_eq hV x hx
  rw [hχ, cstOn_eq]
  exact χ.commutes c

/-- The germ of a constant. -/
lemma anGerm_cstOn (V : X.Opens) (c : ℂ) (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) :
    anGerm (cstOn V c) x hx = cstGerm c x := by
  rw [cstOn, anGerm_map (le_top : V ≤ ⊤) (constHom X c) x hx, cstGerm, anConstHom_apply]
  exact LocallyRingedSpace.stalkMap_germ_apply (toScheme X) ⊤ x trivial (constHom X c)

/-- A function with the value zero is not invertible at the point. -/
lemma anGerm_mem_maximalIdeal {V : X.Opens} (a : Γ(X, V)) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ V) (h : val a x hx = 0) :
    anGerm a x hx ∈ IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hloc : IsLocalHom ((toScheme X).stalkMap x).hom := inferInstance
  have hu' : IsUnit (X.presheaf.germ V _ hx a) := isUnit_of_map_unit _ _ hu
  have hb : (toScheme X).base x ∈ X.basicOpen a := (Scheme.mem_basicOpen X a _ hx).mpr hu'
  have hres : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) :=
    X.toRingedSpace.isUnit_res_basicOpen a
  obtain ⟨b, hb'⟩ := hres.exists_right_inv
  have e := congrArg (fun z ↦ val z x hb) hb'
  simp only [val_mul, val_one, val_map (X.basicOpen_le a) a x hb, h, zero_mul] at e
  exact zero_ne_one e

/-- The germ of a function minus its value is in the maximal ideal. -/
lemma anGerm_sub_mem {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V)) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ V) : anGerm a x hx - cstGerm (val a x hx) x ∈
      IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) := by
  have h := anGerm_mem_maximalIdeal (a - cstOn V (val a x hx)) x hx (by
    rw [val_sub, val_cstOn hV, sub_self])
  have e : anGerm (a - cstOn V (val a x hx)) x hx = anGerm a x hx - cstGerm (val a x hx) x := by
    rw [← anGerm_cstOn V _ x hx, anGerm, map_sub, map_sub]
    rfl
  rwa [e] at h

end Value

/-- **Values at bad points.** Suppose that every coherent analytic sheaf on every closed subscheme
`Z ≠ X` is algebraic. A function on an affine open `V` takes countably many values at the points of
`V^an` which are not good for `𝓕`. -/
theorem exists_countable_value (hX : AllAlgebraicOnClosed X) (𝓕 : (analyticSpace X).Modules)
    [𝓕.IsFinitePresentation] {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V)) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ (x : analyticSpace X) (hx : (toScheme X).base x ∈ V),
      ¬ GoodAt 𝓕 x → val a x hx ∈ D := by
  by_cases hc : ∃ c, a = cstOn V c
  · obtain ⟨c, rfl⟩ := hc
    exact ⟨{c}, Set.countable_singleton c, fun x hx _ ↦ val_cstOn hV c x hx⟩
  push Not at hc
  by_cases hne : (V : Set X).Nonempty
  swap
  · exact ⟨∅, Set.countable_empty, fun x hx _ ↦ hne ⟨_, hx⟩⟩
  obtain ⟨y, hy⟩ := hne
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨(V : Set X)ᶜ,
      V.2.isClosed_compl⟩
  have hI : (I.support.compl : X.Opens) = V := by
    ext x
    change x ∉ (I.support : Set X) ↔ x ∈ V
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact not_not
  have key : ∀ (W : X.Opens) (_ : (I.support.compl : X.Opens) = W) (_ : IsAffineOpen W)
      (a : Γ(X, W)) (_ : ∀ c, a ≠ cstOn W c),
      ∃ D : Set ℂ, D.Countable ∧ ∀ (x : analyticSpace X) (hx : (toScheme X).base x ∈ W),
        ¬ GoodAt 𝓕 x → val a x hx ∈ D := by
    rintro _ rfl hW a ha
    have hy' : y ∉ I.support := by
      have : y ∈ (I.support.compl : X.Opens) := hI ▸ hy
      exact this
    obtain ⟨D, hD, h⟩ := exists_countable_goodAt hX hW hy' a ha 𝓕
    refine ⟨D, hD, fun x hx hbad ↦ ?_⟩
    by_contra hv
    exact hbad (h _ hv x hx (anGerm_sub_mem hW a x hx))
  exact key V hI hV a hc

end AnalyticGluing

end SGA.SGA1.ExposeXII
