/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.NonProperDescentCounterexample
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.RingTheory.Flat.Localization

/-!
# SGA 1, IX.6.10: the descent theorem IX.6.7 fails for universally open morphisms

IX.6.10 says that the conclusion of IX.6.7 holds when "`f` proper" is replaced by "`f` universally
open of finite presentation", at least if the fibres of `f` are geometrically irreducible. (The
footnote cites SGA 4 XV 1.15 for geometrically connected fibres.) **This is false.** SGA 4 XV 1.15
needs more for torsors: `f` must be locally `0`-acyclic, for example flat with geometrically reduced
fibres.

The counterexample. Let `A` be a discrete valuation ring with uniformizer `t` and `2 ∈ Aˣ`. Let

`X = Spec A[y, u, z] / (u² - t u - t³ y, z (1 + 4 t y) - 1)`.

* The special fibre of `X` is `Spec k[y, u] / (u²)`, a double line.
* On the generic fibre put `u = t x`. Then `t y = x² - x` and `1 + 4 t y = (1 - 2 x)²`. So the generic
  fibre is the affine line minus the point `x = 1/2`.
* `X` is flat of finite presentation over `A`, hence universally open.

The scheme `X̃ = Spec A[x, y, z] / (t y - x² + x, z (1 + 4 t y) - 1)` is smooth over `A`, and its
special fibre consists of the two disjoint lines `x = 0` and `x = 1`. The map `X̃ ⟶ X` glues these two
lines, so `X` has two branches along its special fibre.

Let `X'` be the étale double covering `w² = 1 + 4 t y` of `X`. It is trivial on the special fibre,
where it is `w² = 1`, and on the generic fibre, where it is `w² = (1 - 2 x)²`. It does not come from
`S = Spec A`: otherwise `1 + 4 t y` is a square on `X`, hence on `X̃`. There the square root is
`± (1 - 2 x)`, which has opposite signs on the two lines that are glued.

The main result is `exists_universallyOpen_and_not_exists_iso_pullback`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

namespace UniversallyOpenDescent

open NonProperDescent

section TheRing

open Polynomial

variable (A : Type u) [CommRing A] (t : A)

/-- The polynomial `u² - t u - t³ y` in `u`, over `A[y]`. -/
noncomputable def pinchPoly : A[X][X] := X ^ 2 + (- C (C t) * X - C (C (t ^ 3) * X))

lemma monic_pinchPoly : (pinchPoly A t).Monic := by
  refine monic_X_pow_add ?_
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · rw [neg_mul, degree_neg]
    exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
  · exact lt_of_le_of_lt degree_C_le (by norm_num)

/-- The ring `A[y, u] / (u² - t u - t³ y)`. -/
abbrev PinchRing₀ : Type u := AdjoinRoot (pinchPoly A t)

/-- The function `1 + 4 t y`. -/
noncomputable def pinchUnit : PinchRing₀ A t := 1 + 4 * AdjoinRoot.of _ (C t * X)

/-- The ring `A[y, u, z] / (u² - t u - t³ y, z (1 + 4 t y) - 1)`. -/
abbrev PinchRing : Type u := Localization.Away (pinchUnit A t)

instance : Module.Free A[X] (PinchRing₀ A t) := (monic_pinchPoly A t).free_adjoinRoot

instance : Module.Finite A[X] (PinchRing₀ A t) := (monic_pinchPoly A t).finite_adjoinRoot

instance : Algebra.FinitePresentation A[X] (PinchRing₀ A t) :=
  AdjoinRoot.finitePresentation _

instance : Algebra.FinitePresentation A (PinchRing₀ A t) :=
  Algebra.FinitePresentation.trans A A[X] (PinchRing₀ A t)

instance : Module.Flat A (PinchRing₀ A t) := Module.Flat.trans A A[X] (PinchRing₀ A t)

namespace PinchRing

/-- The structure homomorphism. -/
noncomputable def of : A →+* PinchRing A t := algebraMap A (PinchRing A t)

/-- The coordinate `y`. -/
noncomputable def y : PinchRing A t :=
  algebraMap (PinchRing₀ A t) (PinchRing A t) (AdjoinRoot.of _ X)

/-- The coordinate `u`. -/
noncomputable def u : PinchRing A t :=
  algebraMap (PinchRing₀ A t) (PinchRing A t) (AdjoinRoot.root _)

/-- The coordinate `z`. -/
noncomputable def z : PinchRing A t := IsLocalization.Away.invSelf (pinchUnit A t)

lemma algebraMap_of_C (a : A) :
    algebraMap (PinchRing₀ A t) (PinchRing A t) (AdjoinRoot.of _ (C a)) = of A t a := by
  rw [of, IsScalarTower.algebraMap_apply A (PinchRing₀ A t) (PinchRing A t),
    IsScalarTower.algebraMap_apply A A[X] (PinchRing₀ A t)]
  rfl

lemma rel₁ : u A t ^ 2 = of A t t * u A t + of A t t ^ 3 * y A t := by
  have h₀ : AdjoinRoot.mk (pinchPoly A t) (X ^ 2 + (- C (C t) * X - C (C (t ^ 3) * X))) = 0 :=
    AdjoinRoot.mk_self
  rw [map_add, map_pow, map_sub, map_mul, map_neg, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.mk_C, map_mul] at h₀
  have h := congrArg (algebraMap (PinchRing₀ A t) (PinchRing A t)) h₀
  rw [map_add, map_pow, map_sub, map_mul, map_neg, map_mul, algebraMap_of_C, algebraMap_of_C,
    map_zero, map_pow] at h
  have h' : u A t ^ 2 + (-of A t t * u A t - of A t t ^ 3 * y A t) = 0 := h
  linear_combination h'

lemma algebraMap_pinchUnit :
    algebraMap (PinchRing₀ A t) (PinchRing A t) (pinchUnit A t) = 1 + 4 * (of A t t * y A t) := by
  have e : pinchUnit A t = 1 + 4 * AdjoinRoot.of _ (C t * X) := rfl
  refine (congrArg (algebraMap (PinchRing₀ A t) (PinchRing A t)) e).trans ?_
  rw [map_add, map_one, map_mul, map_ofNat, map_mul, map_mul, algebraMap_of_C]
  rfl

lemma rel₂ : (1 + 4 * (of A t t * y A t)) * z A t = 1 := by
  rw [← algebraMap_pinchUnit]
  exact IsLocalization.Away.mul_invSelf (S := PinchRing A t) (pinchUnit A t)

variable {A t} {D : Type*} [CommRing D]

/-- Homomorphisms from the ring are given by solutions of the equations. -/
noncomputable def lift (φ : A →+* D) (b c d : D) (h₁ : c ^ 2 = φ t * c + φ t ^ 3 * b)
    (h₂ : d * (1 + 4 * (φ t * b)) = 1) : PinchRing A t →+* D :=
  IsLocalization.Away.lift (pinchUnit A t) (g := AdjoinRoot.lift (eval₂RingHom φ b) c (by
      simp only [pinchPoly, eval₂_add, eval₂_pow, eval₂_X, eval₂_sub, eval₂_mul, eval₂_neg, eval₂_C,
        coe_eval₂RingHom, map_pow]
      linear_combination h₁))
    (IsUnit.of_mul_eq_one d (by
      simp only [pinchUnit, map_add, map_one, map_mul, map_ofNat, AdjoinRoot.lift_of,
        coe_eval₂RingHom, eval₂_C, eval₂_X]
      linear_combination h₂))

variable (φ : A →+* D) (b c d : D) (h₁ : c ^ 2 = φ t * c + φ t ^ 3 * b)
    (h₂ : d * (1 + 4 * (φ t * b)) = 1)

@[simp] lemma lift_of (r : A) : lift φ b c d h₁ h₂ (of A t r) = φ r := by
  rw [← algebraMap_of_C, lift, IsLocalization.Away.lift_eq]
  simp

@[simp] lemma lift_y : lift φ b c d h₁ h₂ (y A t) = b := by
  rw [y, lift, IsLocalization.Away.lift_eq]
  simp

@[simp] lemma lift_u : lift φ b c d h₁ h₂ (u A t) = c := by
  rw [u, lift, IsLocalization.Away.lift_eq]
  simp

@[simp] lemma lift_z : lift φ b c d h₁ h₂ (z A t) = d := by
  have h := congrArg (lift φ b c d h₁ h₂) (rel₂ A t)
  simp only [map_mul, map_add, map_one, map_ofNat, lift_of, lift_y] at h
  linear_combination d * h - lift φ b c d h₁ h₂ (z A t) * h₂

@[simp] lemma lift_comp_of : (lift φ b c d h₁ h₂).comp (of A t) = φ :=
  RingHom.ext fun r ↦ lift_of φ b c d h₁ h₂ r

lemma hom_ext {f g : PinchRing A t →+* D} (h : f.comp (of A t) = g.comp (of A t))
    (hy : f (y A t) = g (y A t)) (hu : f (u A t) = g (u A t)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (pinchUnit A t)) ?_
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) hy) hu
  have e := RingHom.congr_fun h a
  simp only [RingHom.comp_apply, ← algebraMap_of_C] at e
  exact e

end PinchRing

end TheRing

section Base

variable {A : Type u} [CommRing A] (t : A)

/-- The structure morphism `X ⟶ Spec A` of the example. -/
noncomputable abbrev pinchToBase : Spec (.of (PinchRing A t)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (PinchRing.of A t))

instance flat_pinchToBase : Flat (pinchToBase t) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  have : Module.Flat (PinchRing₀ A t) (PinchRing A t) :=
    IsLocalization.flat _ (Submonoid.powers (pinchUnit A t))
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans A (PinchRing₀ A t) (PinchRing A t))

instance locallyOfFinitePresentation_pinchToBase : LocallyOfFinitePresentation (pinchToBase t) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  have : Algebra.FinitePresentation (PinchRing₀ A t) (PinchRing A t) :=
    IsLocalization.Away.finitePresentation (pinchUnit A t)
  exact (RingHom.finitePresentation_algebraMap (A := A) (B := PinchRing A t)).mpr
    (Algebra.FinitePresentation.trans A (PinchRing₀ A t) (PinchRing A t))

/-- The section `y = u = 0` of the example. -/
noncomputable def pinchSection : PinchRing A t →+* A :=
  PinchRing.lift (RingHom.id A) 0 0 1 (by simp) (by simp)

/-- The section `y = u = 0` of the example, as a morphism. -/
noncomputable def pinchToBaseSection : Spec (.of A) ⟶ Spec (.of (PinchRing A t)) :=
  Spec.map (CommRingCat.ofHom (pinchSection t))

lemma pinchToBaseSection_comp : pinchToBaseSection t ≫ pinchToBase t = 𝟙 _ := by
  rw [pinchToBaseSection, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pinchSection,
    PinchRing.lift_comp_of]
  exact Spec.map_id _

instance surjective_pinchToBase : Surjective (pinchToBase t) :=
  ⟨fun s ↦ ⟨pinchToBaseSection t s, by
    rw [← Scheme.Hom.comp_apply, pinchToBaseSection_comp]
    rfl⟩⟩

omit t in
/-- A criterion for `Spec (B ⊗_A K)` to be irreducible: there is a domain `D` over it such that every
point with values in a field lifts to `D`. -/
lemma irreducibleSpace_of_isPullback {B K D : Type u} [CommRing B] [Field K] [CommRing D] [IsDomain D]
    (f : A →+* B) (ψ : A →+* K) (d : B →+* D) (e : K →+* D) (hde : d.comp f = e.comp ψ)
    (H : ∀ (L : Type u) [Field L] (α : B →+* L) (β : K →+* L), α.comp f = β.comp ψ →
      ∃ θ : D →+* L, θ.comp d = α ∧ θ.comp e = β)
    {Z : Scheme.{u}} {fst : Z ⟶ Spec (.of B)} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom ψ))) :
    IrreducibleSpace Z := by
  let δ : Spec (.of D) ⟶ Z := h.lift (Spec.map (CommRingCat.ofHom d))
    (Spec.map (CommRingCat.ofHom e)) (by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        hde])
  have hsurj : Function.Surjective δ := fun z ↦ by
    let i := Z.fromSpecResidueField z
    obtain ⟨α, hα⟩ := Spec.map_surjective (i ≫ fst)
    obtain ⟨β, hβ⟩ := Spec.map_surjective (i ≫ snd)
    have hαβ : α.hom.comp f = β.hom.comp ψ := by
      have : CommRingCat.ofHom f ≫ α = CommRingCat.ofHom ψ ≫ β := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_comp, hα, hβ, Category.assoc, Category.assoc, h.w]
      exact congrArg CommRingCat.Hom.hom this
    obtain ⟨θ, h₁, h₂⟩ := H (Z.residueField z) α.hom β.hom hαβ
    have hθ : Spec.map (CommRingCat.ofHom θ) ≫ δ = i := by
      refine h.hom_ext ?_ ?_
      · rw [Category.assoc, h.lift_fst, ← Spec.map_comp, ← hα, ← CommRingCat.ofHom_comp, h₁]
        rfl
      · rw [Category.assoc, h.lift_snd, ← Spec.map_comp, ← hβ, ← CommRingCat.ofHom_comp, h₂]
        rfl
    have hz : i (IsLocalRing.closedPoint (Z.residueField z)) = z :=
      Scheme.fromSpecResidueField_apply z _
    refine ⟨Spec.map (CommRingCat.ofHom θ) (IsLocalRing.closedPoint (Z.residueField z)), ?_⟩
    rw [← hθ] at hz
    exact hz
  have h₁ := (IrreducibleSpace.isIrreducible_univ (Spec (.of D))).image δ δ.continuous.continuousOn
  rw [Set.image_univ, hsurj.range_eq] at h₁
  exact (irreducibleSpace_def _).mpr h₁

open Polynomial in
/-- The fibre of the example at a point where `t = 0`: a double line. -/
lemma irreducibleSpace_of_eq_zero {K : Type u} [Field K] (ψ : A →+* K) (ht : ψ t = 0)
    {Z : Scheme.{u}} {fst : Z ⟶ Spec (.of (PinchRing A t))} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd (pinchToBase t) (Spec.map (CommRingCat.ofHom ψ))) :
    IrreducibleSpace Z := by
  refine irreducibleSpace_of_isPullback (D := K[X]) (PinchRing.of A t) ψ
    (PinchRing.lift (C.comp ψ) X 0 1 (by simp [ht]) (by simp [ht])) C (PinchRing.lift_comp_of ..)
    (fun L _ α β hαβ ↦ ?_) h
  have h0 : α (PinchRing.of A t t) = 0 := by
    have := RingHom.congr_fun hαβ t
    simpa [ht] using this
  refine ⟨eval₂RingHom β (α (PinchRing.y A t)), PinchRing.hom_ext ?_ ?_ ?_,
    RingHom.ext fun r ↦ by simp⟩
  · rw [hαβ, RingHom.comp_assoc, PinchRing.lift_comp_of]
    ext r
    simp
  · simp
  · have hu := congrArg α (PinchRing.rel₁ A t)
    simp only [map_mul, map_add, map_pow, h0] at hu
    have hu' : α (PinchRing.u A t) = 0 := by
      refine pow_eq_zero_iff (n := 2) two_ne_zero |>.mp ?_
      rw [hu]
      ring
    simp [hu']

open Polynomial in
/-- The fibre of the example at a point where `t ≠ 0`: a line, minus at most one point. -/
lemma irreducibleSpace_of_ne_zero {K : Type u} [Field K] (ψ : A →+* K) (ht : ψ t ≠ 0)
    {Z : Scheme.{u}} {fst : Z ⟶ Spec (.of (PinchRing A t))} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd (pinchToBase t) (Spec.map (CommRingCat.ofHom ψ))) :
    IrreducibleSpace Z := by
  let p : K[X] := 1 - 2 * X
  let D := Localization.Away p
  have hp : p ≠ 0 := fun hp ↦ by
    have := congrArg (eval 0) hp
    simp [p] at this
  have : IsDomain D := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  let s : K[X] →+* D := algebraMap _ _
  obtain ⟨q, hq⟩ : ∃ q : D, s p * q = 1 :=
    (IsLocalization.Away.algebraMap_isUnit (S := D) p).exists_right_inv
  have hpe : s p = 1 - 2 * s X := by simp only [p, map_sub, map_one, map_mul, map_ofNat]
  have hτ : s (C (ψ t)) * s (C (ψ t)⁻¹) = 1 := by
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ ht, C_1, map_one]
  rw [hpe] at hq
  -- `u = t x`, `y = (x² - x) / t`, `z = 1 / (1 - 2 x)²`
  have e₁ : (s (C (ψ t)) * s X) ^ 2 = (s.comp C).comp ψ t * (s (C (ψ t)) * s X) +
      (s.comp C).comp ψ t ^ 3 * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)) := by
    simp only [RingHom.comp_apply]
    linear_combination (-(s (C (ψ t)) ^ 2 * (s X ^ 2 - s X))) * hτ
  have e₂ : q ^ 2 * (1 + 4 * ((s.comp C).comp ψ t * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)))) = 1 := by
    simp only [RingHom.comp_apply]
    linear_combination (4 * q ^ 2 * (s X ^ 2 - s X)) * hτ + (q * (1 - 2 * s X) + 1) * hq
  refine irreducibleSpace_of_isPullback (D := D) (PinchRing.of A t) ψ
    (PinchRing.lift ((s.comp C).comp ψ) _ _ _ e₁ e₂) (s.comp C) (PinchRing.lift_comp_of ..)
    (fun L _ α β hαβ ↦ ?_) h
  have h0 : α (PinchRing.of A t t) = β (ψ t) := RingHom.congr_fun hαβ t
  have hβ : β (ψ t) ≠ 0 := by simpa using ht
  have hβt : β (ψ t) * β (ψ t)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht, map_one]
  let x : L := β (ψ t)⁻¹ * α (PinchRing.u A t)
  have hux : α (PinchRing.u A t) = β (ψ t) * x := by
    simp only [x]
    linear_combination (-α (PinchRing.u A t)) * hβt
  have hxy : β (ψ t) * α (PinchRing.y A t) = x ^ 2 - x := by
    have hr := congrArg α (PinchRing.rel₁ A t)
    simp only [map_mul, map_add, map_pow, h0, hux] at hr
    refine mul_left_cancel₀ (pow_ne_zero 2 hβ) ?_
    linear_combination -hr
  have hz := congrArg α (PinchRing.rel₂ A t)
  simp only [map_mul, map_add, map_one, map_ofNat, h0] at hz
  have hsq : (1 - 2 * x) ^ 2 * α (PinchRing.z A t) = 1 := by
    linear_combination hz - 4 * α (PinchRing.z A t) * hxy
  let e : K[X] →+* L := eval₂RingHom β x
  have hep : e p = 1 - 2 * x := by simp [e, p]
  have hepu : IsUnit (e p) := by
    rw [hep]
    refine IsUnit.of_mul_eq_one ((1 - 2 * x) * α (PinchRing.z A t)) ?_
    linear_combination hsq
  let θ : D →+* L := IsLocalization.Away.lift p hepu
  have hθ (r : K[X]) : θ (s r) = e r := IsLocalization.Away.lift_eq p hepu r
  refine ⟨θ, PinchRing.hom_ext ?_ ?_ ?_, RingHom.ext fun r ↦ by simp [hθ, e]⟩
  · rw [hαβ, RingHom.comp_assoc, PinchRing.lift_comp_of]
    ext r
    simp [hθ, e]
  · have : θ (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)) = β (ψ t)⁻¹ * (x ^ 2 - x) := by
      simp [hθ, e]
    rw [RingHom.comp_apply, PinchRing.lift_y, this, ← hxy]
    linear_combination (α (PinchRing.y A t)) * hβt
  · rw [RingHom.comp_apply, PinchRing.lift_u, map_mul, hθ, hθ, hux]
    simp [e]

/-- The fibres of `X ⟶ Spec A` are geometrically irreducible: double lines where `t = 0`, lines minus
at most one point where `t ≠ 0`. -/
instance geometricallyIrreducible_pinchToBase : GeometricallyIrreducible (pinchToBase t) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  by_cases ht : ψ.hom t = 0
  · exact irreducibleSpace_of_eq_zero t ψ.hom ht h
  · exact irreducibleSpace_of_ne_zero t ψ.hom ht h

end Base

section Cover

variable {A : Type u} [CommRing A] (t : A) {w : A} (hw : 2 * w = 1)

include hw in
lemma two_mul_pinch_of : 2 * PinchRing.of A t w = 1 := by
  rw [← map_ofNat (PinchRing.of A t), ← map_mul, hw, map_one]

/-- The étale double covering `w² = 1 + 4 t y` of `X`. -/
noncomputable abbrev pinchCover : MorphismProperty.Over FEt ⊤ (Spec (.of (PinchRing A t))) :=
  cover (PinchRing.rel₂ A t) (two_mul_pinch_of t hw)

-- `pb j` and the composites of `pb` are compared through `MorphismProperty.Over.pullbackComp`.
set_option backward.isDefEq.respectTransparency false in
/-- The covering is geometrically trivial on every fibre. -/
theorem isGeometricallyTrivial_pinchCover (s : Spec (.of A)) :
    IsGeometricallyTrivial ((pinchToBase t).fiberToSpecResidueField s)
      ((pb ((pinchToBase t).fiberι s)).obj (pinchCover t hw)) := by
  let j := (pinchToBase t).fiberι s
  let i := (Spec (.of A)).fromSpecResidueField s
  have hij : j ≫ pinchToBase t = (pinchToBase t).fiberToSpecResidueField s ≫ i := pullback.condition
  -- a function `h` on the fibre with `1 + 4 t y = h²`
  obtain ⟨h, hh⟩ : ∃ h : Γ((pinchToBase t).fiber s, ⊤),
      toHom j (1 + 4 * (PinchRing.of A t t * PinchRing.y A t)) = h ^ 2 := by
    let τ : (Spec (.of A)).residueField s :=
      (Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).hom (toHom i t)
    have hτ : toHom j (PinchRing.of A t t) = ((pinchToBase t).fiberToSpecResidueField s).appTop.hom
        ((Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).inv τ) := by
      have e1 : toHom j (PinchRing.of A t t) = toHom (j ≫ pinchToBase t) t :=
        (RingHom.congr_fun (toHom_comp_map j (PinchRing.of A t)) t).symm
      rw [e1, hij, toHom_comp]
      simp [τ]
    by_cases h0 : τ = 0
    · refine ⟨1, ?_⟩
      rw [h0, map_zero, map_zero] at hτ
      rw [map_add, map_one, map_mul, map_mul, hτ, zero_mul, mul_zero, add_zero, one_pow]
    · have hu : ((pinchToBase t).fiberToSpecResidueField s).appTop.hom
          ((Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).inv τ⁻¹) *
          toHom j (PinchRing.of A t t) = 1 := by
        rw [hτ, ← map_mul, ← map_mul, inv_mul_cancel₀ h0, map_one, map_one]
      generalize ((pinchToBase t).fiberToSpecResidueField s).appTop.hom
          ((Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).inv τ⁻¹) = r at hu
      refine ⟨1 - 2 * (r * toHom j (PinchRing.u A t)), ?_⟩
      have hr := congrArg (toHom j) (PinchRing.rel₁ A t)
      simp only [map_mul, map_add, map_pow] at hr
      simp only [map_mul, map_add, map_one, map_ofNat]
      generalize toHom j (PinchRing.of A t t) = T at hu hr
      generalize toHom j (PinchRing.u A t) = U at hr
      generalize toHom j (PinchRing.y A t) = Y at hr
      linear_combination (-4 * r ^ 2) * hr - (4 * r * U + 4 * T * Y * (r * T + 1)) * hu
  have he : h * (h * toHom j (PinchRing.z A t)) = 1 := by
    rw [← mul_assoc, ← sq, ← hh, ← map_mul, PinchRing.rel₂, map_one]
  let c₁ : MorphismProperty.Over FEt ⊤ (Spec (.of A)) := cover (u := 1) (v := 1) (one_mul 1) hw
  let e₁ : (pb (j ≫ pinchToBase t)).obj c₁ ≅ (pb j).obj (pinchCover t hw) :=
    coverIso (j ≫ pinchToBase t) j _ _ _ _ h _ (by rw [hh, map_one, mul_one]) he
  let e₂ : (pb ((pinchToBase t).fiberToSpecResidueField s)).obj ((pb i).obj c₁) ≅
      (pb (j ≫ pinchToBase t)).obj c₁ :=
    ((MorphismProperty.Over.pullbackComp ((pinchToBase t).fiberToSpecResidueField s) i).app c₁).symm ≪≫
      (MorphismProperty.Over.pullbackCongr hij.symm).app c₁
  exact ⟨(pb i).obj c₁, ⟨e₂ ≪≫ e₁⟩⟩

/-- The homomorphism `u ↦ t x` to the ring of `NonProperDescentCounterexample`. -/
noncomputable def toTheRing : PinchRing A t →+* TheRing A t :=
  PinchRing.lift (TheRing.of A t) (TheRing.y A t) (TheRing.of A t t * TheRing.x A t) (TheRing.z A t)
    (by linear_combination (-TheRing.of A t t) * TheRing.rel₁ A t)
    (by rw [mul_comm, TheRing.rel₂])

/-- `1 + 4 t y` has no square root on `X`. -/
theorem pinch_not_exists_sq_eq [IsDomain A] (ht : t ≠ 0) (m : Ideal A) [m.IsMaximal] (htm : t ∈ m)
    (h2 : (2 : A) ∉ m) (g : PinchRing A t) :
    g ^ 2 ≠ 1 + 4 * (PinchRing.of A t t * PinchRing.y A t) := fun hg ↦ by
  refine not_exists_sq_eq t ht m htm h2 (toTheRing t g) ?_
  rw [← map_pow, hg, map_add, map_one, map_mul, map_mul, map_ofNat]
  simp [toTheRing]

open Polynomial in
/-- The covering does not come from the base. -/
theorem pinch_not_exists_iso_pullback [IsDomain A] (ht : t ≠ 0) (htu : ¬ IsUnit t) :
    ¬ ∃ (S' : Scheme.{u}) (q : S' ⟶ Spec (.of A))
      (e : (pinchCover t hw).left ≅ pullback (pinchToBase t) q),
      e.hom ≫ pullback.fst (pinchToBase t) q = (pinchCover t hw).hom := by
  rintro ⟨S', q, e, he⟩
  obtain ⟨m, hm, htm⟩ := exists_max_ideal_of_mem_nonunits htu
  have h2 : (2 : A) ∉ m := fun h ↦ hm.ne_top (m.eq_top_of_isUnit_mem h (IsUnit.of_mul_eq_one w hw))
  -- the section `y = u = 0` lifts to the covering: there `1 + 4 t y = 1`
  let l : DoubleCover (PinchRing A t) (1 + 4 * (PinchRing.of A t t * PinchRing.y A t)) →+* A :=
    DoubleCover.lift (pinchSection t) 1 (by simp [pinchSection])
  let σ : Spec (.of A) ⟶ (pinchCover t hw).left := Spec.map (CommRingCat.ofHom l)
  have hσ : σ ≫ (pinchCover t hw).hom = pinchToBaseSection t := by
    change Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom _) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, DoubleCover.lift_comp_of, pinchToBaseSection]
  -- hence `S'` has a section, and the covering has a section over `X`
  let τ : Spec (.of A) ⟶ S' := σ ≫ e.hom ≫ pullback.snd (pinchToBase t) q
  have hτ : τ ≫ q = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% he, reassoc_of% hσ,
      pinchToBaseSection_comp]
  let ρ : Spec (.of (PinchRing A t)) ⟶ (pinchCover t hw).left :=
    pullback.lift (𝟙 _) (pinchToBase t ≫ τ) (by rw [Category.assoc, hτ, Category.comp_id,
      Category.id_comp]) ≫ e.inv
  have hρ : ρ ≫ (pinchCover t hw).hom = 𝟙 _ := by
    rw [← he, Category.assoc, e.inv_hom_id_assoc, pullback.lift_fst]
  obtain ⟨r, hr⟩ := Spec.map_surjective (R := .of (DoubleCover (PinchRing A t)
    (1 + 4 * (PinchRing.of A t t * PinchRing.y A t)))) (S := .of (PinchRing A t)) ρ
  have hr' : r.hom.comp (AdjoinRoot.of _) = RingHom.id _ := by
    have h1 : CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (1 + 4 *
        (PinchRing.of A t t * PinchRing.y A t)) : (PinchRing A t)[X])) ≫ r = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_id, hr]
      exact hρ
    exact congrArg CommRingCat.Hom.hom h1
  refine pinch_not_exists_sq_eq t ht m htm h2 (r.hom (AdjoinRoot.root _)) ?_
  rw [← map_pow, root_sq, ← RingHom.comp_apply, hr', RingHom.id_apply]

end Cover

end UniversallyOpenDescent

open UniversallyOpenDescent

/-- IX.6.10, the last claim, is **false**: the conclusion of IX.6.7 does not hold for `f : X ⟶ S`
universally open of finite presentation, even if the fibres are geometrically irreducible. For every
discrete valuation ring `A` in which `2` is invertible there are a flat, surjective morphism of finite
presentation `f : X ⟶ S = Spec A` (so `f` is universally open) with geometrically irreducible fibres,
with `X` affine and with a section, and an étale covering `Y` of `X` that is trivial on every fibre
`X_s` but is not isomorphic over `X` to `X ×_S S'` for any `S`-scheme `S'` (étale or not).

SGA says that the case of geometrically irreducible fibres holds, and cites SGA 4 XV 1.15 for the
general case. That theorem needs a local condition for torsors (`f` locally `0`-acyclic). It fails
here: `X` has two branches along its special fibre, which is not reduced. -/
theorem exists_universallyOpen_and_not_exists_iso_pullback (A : Type u) [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] (h2 : IsUnit (2 : A)) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) (Y : MorphismProperty.Over FEt ⊤ X),
      IsAffine X ∧ Flat f ∧ LocallyOfFinitePresentation f ∧ UniversallyOpen f ∧ Surjective f ∧
      GeometricallyIrreducible f ∧ (∃ σ : Spec (.of A) ⟶ X, σ ≫ f = 𝟙 _) ∧
      (∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y)) ∧
      ¬ ∃ (S' : Scheme.{u}) (q : S' ⟶ Spec (.of A)) (e : Y.left ≅ pullback f q),
        e.hom ≫ pullback.fst f q = Y.hom := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  exact ⟨_, pinchToBase t, pinchCover t hw, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨pinchToBaseSection t, pinchToBaseSection_comp t⟩,
    isGeometricallyTrivial_pinchCover t hw,
    pinch_not_exists_iso_pullback t hw ht.ne_zero ht.not_isUnit⟩

end SGA.SGA1.ExposeIX
