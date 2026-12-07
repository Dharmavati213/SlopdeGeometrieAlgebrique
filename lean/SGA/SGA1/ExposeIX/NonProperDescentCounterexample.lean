/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.StandardEtale
import SGA.SGA1.ExposeIX.ExactSequence

/-!
# SGA 1, IX.6.10: the descent theorem IX.6.7 needs properness

IX.6.10: the conclusion of IX.6.7 fails when "`f` proper" is replaced by "`X` is of finite type
over `S` and has a section over `S`", even when `S` is the spectrum of a discrete valuation ring
and `X'` is an étale covering of `X`.

SGA's example is a degenerating conic together with the plane that contains the degenerate conic,
minus a point. We use a simpler, affine example of the same kind. Let `A` be a discrete valuation
ring with uniformizer `t` and `2 ∈ Aˣ`. Let

`X = Spec A[x, y, z] / (t (t y - x² + x), z (1 + 4 t y) - 1)`.

* The special fibre of `X` is the plane `Spec k[x, y]` (`t = 0`, `z = 1`).
* On the generic fibre `y = (x² - x) / t` and `1 + 4 t y = (1 - 2 x)²`: it is the affine line minus
  the point `x = 1/2`.

Let `X'` be the double covering `w² = 1 + 4 t y` of `X`. It is trivial on the special fibre, where
it is `w² = 1`, and on the generic fibre, where it is `w² = (1 - 2 x)²`. It does not come from `S`:
otherwise it has a section, that is a square root `w` of `1 + 4 t y` on `X`; on the special fibre
`w` is a constant, so it takes the same value at `x = 0` and at `x = 1` (with `y = 0`), but
on the generic fibre `w = ± (1 - 2 x)` takes opposite values there.

The main result is `exists_isGeometricallyTrivial_and_not_exists_iso_pullback`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

namespace NonProperDescent

section DoubleCover

open Polynomial

variable (R : Type*) [CommRing R] (u v w : R)

/-- `R[w] / (w² - u)`. -/
abbrev DoubleCover : Type _ := AdjoinRoot (X ^ 2 - C u : R[X])

/-- The standard étale pair `(X² - u, 1)`, for `u` and `2` invertible. -/
noncomputable def doubleCoverPair (huv : u * v = 1) (hw : 2 * w = 1) : StandardEtalePair R where
  f := X ^ 2 - C u
  monic_f := monic_X_pow_sub_C u two_ne_zero
  g := 1
  cond := ⟨C (w * v) * X, - C v, 0, by
    have h1 : (C u * C v : R[X]) = 1 := by rw [← C_mul, huv, C_1]
    have h2 : (2 * C w : R[X]) = 1 := by
      rw [show (2 : R[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, hw, C_1]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_mul, pow_zero,
      Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination h1 + (X ^ 2 * C v) * h2⟩

lemma etale_doubleCover (huv : u * v = 1) (hw : 2 * w = 1) :
    Algebra.Etale R (DoubleCover R u) := by
  let P := doubleCoverPair R u v w huv hw
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]
    exact isUnit_one
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit _ _ (AdjoinRoot.mk P.f P.g) hu).symm.restrictScalars R))

instance finite_doubleCover : Module.Finite R (DoubleCover R u) :=
  (monic_X_pow_sub_C u two_ne_zero).finite_adjoinRoot

lemma root_sq : AdjoinRoot.root (X ^ 2 - C u : R[X]) ^ 2 = AdjoinRoot.of _ u := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C u : R[X])
  simpa [sub_eq_zero] using this

variable {R u}

/-- A ring homomorphism from `R[w] / (w² - u)` is given by a square root of `u`. -/
noncomputable def DoubleCover.lift {D : Type*} [CommRing D] (φ : R →+* D) (r : D)
    (hr : r ^ 2 = φ u) : DoubleCover R u →+* D :=
  AdjoinRoot.lift φ r (by simp [hr])

@[simp]
lemma DoubleCover.lift_root {D : Type*} [CommRing D] (φ : R →+* D) (r : D) (hr : r ^ 2 = φ u) :
    DoubleCover.lift φ r hr (AdjoinRoot.root _) = r :=
  AdjoinRoot.lift_root _

@[simp]
lemma DoubleCover.lift_comp_of {D : Type*} [CommRing D] (φ : R →+* D) (r : D) (hr : r ^ 2 = φ u) :
    (DoubleCover.lift φ r hr).comp (AdjoinRoot.of _) = φ :=
  AdjoinRoot.lift_comp_of _

end DoubleCover

section ToSpec

variable {Z W : Scheme.{u}} {R R' : Type u} [CommRing R] [CommRing R']

/-- The ring homomorphism `R → Γ(Z)` of a morphism `Z ⟶ Spec R`. -/
noncomputable def toHom (a : Z ⟶ Spec (.of R)) : R →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ a.appTop).hom

/-- The morphism `Z ⟶ Spec R` of a ring homomorphism `R → Γ(Z)`. -/
noncomputable def ofHom (φ : R →+* Γ(Z, ⊤)) : Z ⟶ Spec (.of R) :=
  Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

lemma toHom_comp (g : W ⟶ Z) (a : Z ⟶ Spec (.of R)) :
    toHom (g ≫ a) = g.appTop.hom.comp (toHom a) := rfl

lemma toHom_comp_map (a : Z ⟶ Spec (.of R)) (ψ : R' →+* R) :
    toHom (a ≫ Spec.map (CommRingCat.ofHom ψ)) = (toHom a).comp ψ := by
  have h : (Scheme.ΓSpecIso (.of R')).inv ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of R)).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [toHom, Scheme.Hom.comp_appTop, ← Category.assoc, h]
  rfl

@[simp]
lemma toHom_ofHom (φ : R →+* Γ(Z, ⊤)) : toHom (ofHom φ) = φ := by
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso Γ(Z, ⊤)).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [toHom, ofHom, Scheme.Hom.comp_appTop, ← Category.assoc, h, Scheme.toSpecΓ_appTop]
  simp

lemma toHom_injective : Function.Injective (toHom : (Z ⟶ Spec (.of R)) → _) := fun a b h ↦ by
  apply ext_of_isAffine
  have h' : (Scheme.ΓSpecIso (.of R)).inv ≫ a.appTop = (Scheme.ΓSpecIso (.of R)).inv ≫ b.appTop :=
    CommRingCat.hom_ext h
  simpa using h'

end ToSpec

section Iso

open Polynomial

/-- The morphism `Spec B[w] / (w² - u) ⟶ Spec B`. -/
noncomputable def coverHom {B : Type u} [CommRing B] (u : B) :
    Spec (.of (DoubleCover B u)) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C u : B[X])))

/-- The covering `w² = u` of `Spec B`. -/
noncomputable def cover {B : Type u} [CommRing B] {u v w : B} (huv : u * v = 1) (hw : 2 * w = 1) :
    MorphismProperty.Over FEt ⊤ (Spec (.of B)) :=
  MorphismProperty.Over.mk ⊤ (coverHom u)
    ⟨by
      rw [coverHom, IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr (finite_doubleCover B u), by
      rw [coverHom, HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr (etale_doubleCover B u v w huv hw)⟩

variable {B B' : Type u} [CommRing B] [CommRing B'] {u : B} {u' : B'} {Z : Scheme.{u}}
  (j : Z ⟶ Spec (.of B)) (j' : Z ⟶ Spec (.of B'))

lemma toHom_comp_coverHom {P : Scheme.{u}} (a : P ⟶ Spec (.of (DoubleCover B u))) :
    toHom (a ≫ coverHom u) = (toHom a).comp (AdjoinRoot.of _) :=
  toHom_comp_map _ _

lemma toHom_root_sq {P : Scheme.{u}} (a : P ⟶ Spec (.of (DoubleCover B u))) :
    toHom a (AdjoinRoot.root _) ^ 2 = toHom (a ≫ coverHom u) u := by
  rw [toHom_comp_coverHom, RingHom.comp_apply, ← root_sq, map_pow]

lemma mul_root_sq (h : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u) :
    ((pullback.snd (coverHom u) j).appTop.hom h *
      toHom (pullback.fst (coverHom u) j) (AdjoinRoot.root _)) ^ 2 =
      toHom (pullback.snd (coverHom u) j ≫ j') u' := by
  rw [mul_pow, toHom_root_sq, pullback.condition, toHom_comp, toHom_comp, RingHom.comp_apply,
    RingHom.comp_apply, hh, map_mul, map_pow]

/-- The first component of `coverMap`. -/
noncomputable def coverMapFst (h : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u) :
    pullback (coverHom u) j ⟶ Spec (.of (DoubleCover B' u')) :=
  ofHom (DoubleCover.lift (toHom (pullback.snd (coverHom u) j ≫ j')) _ (mul_root_sq j j' h hh))

lemma coverMapFst_comp (h : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u) :
    coverMapFst j j' h hh ≫ coverHom u' = pullback.snd (coverHom u) j ≫ j' := by
  apply toHom_injective
  rw [toHom_comp_coverHom, coverMapFst, toHom_ofHom, DoubleCover.lift_comp_of]

/-- A morphism between the inverse images on `Z` of the coverings `w² = u` of `Spec B` and
`w² = u'` of `Spec B'`, given by a function `h` on `Z` with `u' = h² u` on `Z`. -/
noncomputable def coverMap (h : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u) :
    pullback (coverHom u) j ⟶ pullback (coverHom u') j' :=
  pullback.lift (coverMapFst j j' h hh) (pullback.snd _ _) (coverMapFst_comp j j' h hh)

lemma coverMap_snd (h : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u) :
    coverMap j j' h hh ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

lemma toHom_coverMap_fst (h : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u) :
    toHom (coverMap j j' h hh ≫ pullback.fst _ _) (AdjoinRoot.root _) =
      (pullback.snd (coverHom u) j).appTop.hom h *
        toHom (pullback.fst (coverHom u) j) (AdjoinRoot.root _) := by
  rw [coverMap, pullback.lift_fst, coverMapFst, toHom_ofHom, DoubleCover.lift_root]

lemma cover_hom_ext {W : Scheme.{u}} {a b : W ⟶ pullback (coverHom u) j}
    (h₁ : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _)
    (h₂ : toHom (a ≫ pullback.fst _ _) (AdjoinRoot.root _) =
      toHom (b ≫ pullback.fst _ _) (AdjoinRoot.root _)) : a = b := by
  refine pullback.hom_ext (toHom_injective ?_) h₁
  refine AdjoinRoot.ringHom_ext ?_ h₂
  rw [← toHom_comp_coverHom, ← toHom_comp_coverHom, Category.assoc, Category.assoc,
    pullback.condition, reassoc_of% h₁]

lemma coverMap_comp_coverMap (h h' : Γ(Z, ⊤)) (hh : toHom j' u' = h ^ 2 * toHom j u)
    (hh' : toHom j u = h' ^ 2 * toHom j' u') (e : h * h' = 1) :
    coverMap j j' h hh ≫ coverMap j' j h' hh' = 𝟙 _ := by
  refine cover_hom_ext j ?_ ?_
  · rw [Category.assoc, coverMap_snd, coverMap_snd, Category.id_comp]
  · have h1 : (coverMap j j' h hh).appTop.hom ((pullback.snd (coverHom u') j').appTop.hom h') =
        (pullback.snd (coverHom u) j).appTop.hom h' := by
      rw [← coverMap_snd j j' h hh, Scheme.Hom.comp_appTop]
      rfl
    rw [Category.assoc, toHom_comp, RingHom.comp_apply, toHom_coverMap_fst, map_mul, h1,
      ← RingHom.comp_apply, ← toHom_comp, toHom_coverMap_fst, ← mul_assoc, ← map_mul,
      mul_comm h', e, map_one, one_mul, Category.id_comp]

/-- If `u' = h² u` on `Z` with `h` invertible, the coverings `w² = u` and `w² = u'` become
isomorphic on `Z`. -/
noncomputable def coverIso {v w : B} {v' w' : B'} (huv : u * v = 1) (hw : 2 * w = 1)
    (huv' : u' * v' = 1) (hw' : 2 * w' = 1) (h h' : Γ(Z, ⊤))
    (hh : toHom j' u' = h ^ 2 * toHom j u) (e : h * h' = 1) :
    (pb j).obj (cover huv hw) ≅ (pb j').obj (cover huv' hw') :=
  have hh' : toHom j u = h' ^ 2 * toHom j' u' := by
    rw [hh, ← mul_assoc, ← mul_pow, mul_comm h', e, one_pow, one_mul]
  MorphismProperty.Over.isoMk
    { hom := coverMap j j' h hh
      inv := coverMap j' j h' hh'
      hom_inv_id := coverMap_comp_coverMap _ _ _ _ _ _ e
      inv_hom_id := coverMap_comp_coverMap _ _ _ _ _ _ (by rw [mul_comm, e]) }
    (coverMap_snd j j' h hh)

end Iso

section TheRing

open MvPolynomial

variable (A : Type u) [CommRing A] (t : A)

/-- The equations of the example: `t (t y - x² + x) = 0` and `z (1 + 4 t y) = 1`. -/
def relations : Set (MvPolynomial (Fin 3) A) :=
  {C t * (C t * X 1 - X 0 ^ 2 + X 0), X 2 * (1 + 4 * (C t * X 1)) - 1}

/-- The ring `A[x, y, z] / (t (t y - x² + x), z (1 + 4 t y) - 1)`. -/
abbrev TheRing : Type u := MvPolynomial (Fin 3) A ⧸ Ideal.span (relations A t)

namespace TheRing

/-- The structure homomorphism. -/
noncomputable def of : A →+* TheRing A t := (Ideal.Quotient.mk _).comp C

/-- The coordinate `x`. -/
noncomputable def x : TheRing A t := Ideal.Quotient.mk _ (X 0)

/-- The coordinate `y`. -/
noncomputable def y : TheRing A t := Ideal.Quotient.mk _ (X 1)

/-- The coordinate `z`. -/
noncomputable def z : TheRing A t := Ideal.Quotient.mk _ (X 2)

lemma rel₁ : of A t t * (of A t t * y A t - x A t ^ 2 + x A t) = 0 := by
  have := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (s := relations A t) (Set.mem_insert _ _))
  simpa [of, x, y] using this

lemma rel₂ : (1 + 4 * (of A t t * y A t)) * z A t = 1 := by
  have := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (s := relations A t) (Set.mem_insert_of_mem _ rfl))
  simp only [map_sub, map_mul, map_add, map_one, map_ofNat] at this
  rw [mul_comm]
  exact sub_eq_zero.mp this

variable {A t} {D : Type*} [CommRing D]

/-- Homomorphisms from the ring are given by solutions of the equations. -/
noncomputable def lift (φ : A →+* D) (a b c : D) (h₁ : φ t * (φ t * b - a ^ 2 + a) = 0)
    (h₂ : c * (1 + 4 * (φ t * b)) = 1) : TheRing A t →+* D :=
  Ideal.Quotient.lift _ (eval₂Hom φ ![a, b, c]) fun p hp ↦ by
    have : Ideal.span (relations A t) ≤ RingHom.ker (eval₂Hom φ ![a, b, c]) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · simpa [RingHom.mem_ker] using h₁
      · simpa [RingHom.mem_ker, sub_eq_zero] using h₂
    exact this hp

variable (φ : A →+* D) (a b c : D) (h₁ : φ t * (φ t * b - a ^ 2 + a) = 0)
    (h₂ : c * (1 + 4 * (φ t * b)) = 1)

@[simp] lemma lift_of (r : A) : lift φ a b c h₁ h₂ (of A t r) = φ r :=
  (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
@[simp] lemma lift_x : lift φ a b c h₁ h₂ (x A t) = a :=
  (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
@[simp] lemma lift_y : lift φ a b c h₁ h₂ (y A t) = b :=
  (Ideal.Quotient.lift_mk _ _ _).trans (by simp)
@[simp] lemma lift_z : lift φ a b c h₁ h₂ (z A t) = c :=
  (Ideal.Quotient.lift_mk _ _ _).trans (by simp)

@[simp] lemma lift_comp_of : (lift φ a b c h₁ h₂).comp (of A t) = φ :=
  RingHom.ext fun r ↦ lift_of φ a b c h₁ h₂ r

lemma hom_ext {f g : TheRing A t →+* D} (h : f.comp (of A t) = g.comp (of A t))
    (hx : f (x A t) = g (x A t)) (hy : f (y A t) = g (y A t)) (hz : f (z A t) = g (z A t)) :
    f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r ↦ RingHom.congr_fun h r)
    fun i ↦ ?_)
  fin_cases i
  exacts [hx, hy, hz]

end TheRing

end TheRing

section Connected

variable {A : Type u} [CommRing A] (t : A)

/-- The structure morphism `X ⟶ Spec A` of the example. -/
noncomputable abbrev toBase : Spec (.of (TheRing A t)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (TheRing.of A t))

omit t in
/-- A criterion for `Spec (B ⊗_A K)` to be connected: there is a domain `D` over it such that every
point with values in a field lifts to `D`. -/
lemma connectedSpace_of_isPullback {B K D : Type u} [CommRing B] [Field K] [CommRing D] [IsDomain D]
    (f : A →+* B) (ψ : A →+* K) (d : B →+* D) (e : K →+* D) (hde : d.comp f = e.comp ψ)
    (H : ∀ (L : Type u) [Field L] (α : B →+* L) (β : K →+* L), α.comp f = β.comp ψ →
      ∃ θ : D →+* L, θ.comp d = α ∧ θ.comp e = β)
    {Z : Scheme.{u}} {fst : Z ⟶ Spec (.of B)} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom ψ))) :
    ConnectedSpace Z := by
  let δ : Spec (.of D) ⟶ Z := h.lift (Spec.map (CommRingCat.ofHom d))
    (Spec.map (CommRingCat.ofHom e)) (by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        hde])
  refine Function.Surjective.connectedSpace (f := δ) (fun z ↦ ?_) δ.continuous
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

/-- The fibre of the example at a point where `t = 0`. -/
lemma connectedSpace_of_eq_zero {K : Type u} [Field K] (ψ : A →+* K) (ht : ψ t = 0)
    {Z : Scheme.{u}} {fst : Z ⟶ Spec (.of (TheRing A t))} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd (toBase t) (Spec.map (CommRingCat.ofHom ψ))) : ConnectedSpace Z := by
  refine connectedSpace_of_isPullback (D := MvPolynomial (Fin 2) K) (TheRing.of A t) ψ
    (TheRing.lift (MvPolynomial.C.comp ψ) (MvPolynomial.X 0) (MvPolynomial.X 1) 1 (by simp [ht])
      (by simp [ht])) MvPolynomial.C (TheRing.lift_comp_of ..) (fun L _ α β hαβ ↦ ?_) h
  refine ⟨MvPolynomial.eval₂Hom β ![α (TheRing.x A t), α (TheRing.y A t)],
    TheRing.hom_ext ?_ ?_ ?_ ?_, RingHom.ext fun r ↦ by simp⟩
  · rw [hαβ, RingHom.comp_assoc, TheRing.lift_comp_of]
    ext r
    simp
  · simp
  · simp
  · have hz := congrArg α (TheRing.rel₂ A t)
    have h0 : α (TheRing.of A t t) = 0 := by
      have := RingHom.congr_fun hαβ t
      simpa [ht] using this
    simp only [map_mul, map_add, map_one, h0, zero_mul, mul_zero, add_zero, one_mul] at hz
    simp [hz]

open Polynomial in
/-- The fibre of the example at a point where `t ≠ 0`. -/
lemma connectedSpace_of_ne_zero {K : Type u} [Field K] (ψ : A →+* K) (ht : ψ t ≠ 0)
    {Z : Scheme.{u}} {fst : Z ⟶ Spec (.of (TheRing A t))} {snd : Z ⟶ Spec (.of K)}
    (h : IsPullback fst snd (toBase t) (Spec.map (CommRingCat.ofHom ψ))) : ConnectedSpace Z := by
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
  have e₁ : (s.comp C).comp ψ t * ((s.comp C).comp ψ t * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)) -
      s X ^ 2 + s X) = 0 := by
    simp only [RingHom.comp_apply]
    linear_combination (s (C (ψ t)) * (s X ^ 2 - s X)) * hτ
  have e₂ : q ^ 2 * (1 + 4 * ((s.comp C).comp ψ t * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)))) = 1 := by
    simp only [RingHom.comp_apply]
    linear_combination (4 * q ^ 2 * (s X ^ 2 - s X)) * hτ + (q * (1 - 2 * s X) + 1) * hq
  refine connectedSpace_of_isPullback (D := D) (TheRing.of A t) ψ
    (TheRing.lift ((s.comp C).comp ψ) (s X) _ _ e₁ e₂) (s.comp C) (TheRing.lift_comp_of ..)
    (fun L _ α β hαβ ↦ ?_) h
  have h0 : α (TheRing.of A t t) = β (ψ t) := RingHom.congr_fun hαβ t
  have hβ : β (ψ t) ≠ 0 := by simpa using ht
  have hxy : β (ψ t) * α (TheRing.y A t) = α (TheRing.x A t) ^ 2 - α (TheRing.x A t) := by
    have hr := congrArg α (TheRing.rel₁ A t)
    simp only [map_mul, map_add, map_sub, map_pow, map_zero, h0] at hr
    have := (mul_eq_zero.mp hr).resolve_left hβ
    linear_combination this
  have hz := congrArg α (TheRing.rel₂ A t)
  simp only [map_mul, map_add, map_one, map_ofNat, h0] at hz
  have hsq : (1 - 2 * α (TheRing.x A t)) ^ 2 * α (TheRing.z A t) = 1 := by
    linear_combination hz - 4 * α (TheRing.z A t) * hxy
  let e : K[X] →+* L := eval₂RingHom β (α (TheRing.x A t))
  have hep : e p = 1 - 2 * α (TheRing.x A t) := by simp [e, p]
  have hepu : IsUnit (e p) := by
    rw [hep]
    refine IsUnit.of_mul_eq_one ((1 - 2 * α (TheRing.x A t)) * α (TheRing.z A t)) ?_
    linear_combination hsq
  let θ : D →+* L := IsLocalization.Away.lift p hepu
  have hθ (r : K[X]) : θ (s r) = e r := IsLocalization.Away.lift_eq p hepu r
  have hqθ : (1 - 2 * α (TheRing.x A t)) * θ q = 1 := by
    have := congrArg θ hq
    rwa [← hpe, map_mul, hθ, hep, map_one] at this
  refine ⟨θ, TheRing.hom_ext ?_ ?_ ?_ ?_, RingHom.ext fun r ↦ by simp [hθ, e]⟩
  · rw [hαβ, RingHom.comp_assoc, TheRing.lift_comp_of]
    ext r
    simp [hθ, e]
  · simp [hθ, e]
  · have hβt : β (ψ t)⁻¹ * β (ψ t) = 1 := by rw [← map_mul, inv_mul_cancel₀ ht, map_one]
    have : θ (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)) = β (ψ t)⁻¹ *
        (α (TheRing.x A t) ^ 2 - α (TheRing.x A t)) := by
      simp [hθ, e]
    rw [RingHom.comp_apply, TheRing.lift_y, this, ← hxy, ← mul_assoc, hβt, one_mul]
  · rw [RingHom.comp_apply, TheRing.lift_z, map_pow]
    linear_combination (- θ q ^ 2) * hsq +
      α (TheRing.z A t) * ((1 - 2 * α (TheRing.x A t)) * θ q + 1) * hqθ

/-- The fibres of `X ⟶ Spec A` are geometrically connected: planes where `t = 0`, lines minus at
most one point where `t ≠ 0`. -/
instance geometricallyConnected_toBase : GeometricallyConnected (toBase t) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  by_cases ht : ψ.hom t = 0
  · exact connectedSpace_of_eq_zero t ψ.hom ht h
  · exact connectedSpace_of_ne_zero t ψ.hom ht h

end Connected

section Cover

variable {A : Type u} [CommRing A] (t : A) {w : A} (hw : 2 * w = 1)

include hw in
lemma two_mul_of : 2 * TheRing.of A t w = 1 := by
  rw [← map_ofNat (TheRing.of A t), ← map_mul, hw, map_one]

/-- The étale double covering `w² = 1 + 4 t y` of `X`. -/
noncomputable abbrev theCover : MorphismProperty.Over FEt ⊤ (Spec (.of (TheRing A t))) :=
  cover (TheRing.rel₂ A t) (two_mul_of t hw)

-- `pb j` and the composites of `pb` are compared through `MorphismProperty.Over.pullbackComp`.
set_option backward.isDefEq.respectTransparency false in
/-- The covering is geometrically trivial on every fibre. -/
theorem isGeometricallyTrivial_theCover (s : Spec (.of A)) :
    IsGeometricallyTrivial ((toBase t).fiberToSpecResidueField s)
      ((pb ((toBase t).fiberι s)).obj (theCover t hw)) := by
  let j := (toBase t).fiberι s
  let i := (Spec (.of A)).fromSpecResidueField s
  have hij : j ≫ toBase t = (toBase t).fiberToSpecResidueField s ≫ i := pullback.condition
  -- a function `h` on the fibre with `1 + 4 t y = h²`
  obtain ⟨h, hh⟩ : ∃ h : Γ((toBase t).fiber s, ⊤),
      toHom j (1 + 4 * (TheRing.of A t t * TheRing.y A t)) = h ^ 2 := by
    let τ : (Spec (.of A)).residueField s :=
      (Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).hom (toHom i t)
    have hτ : toHom j (TheRing.of A t t) = ((toBase t).fiberToSpecResidueField s).appTop.hom
        ((Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).inv τ) := by
      have e1 : toHom j (TheRing.of A t t) = toHom (j ≫ toBase t) t :=
        (RingHom.congr_fun (toHom_comp_map j (TheRing.of A t)) t).symm
      rw [e1, hij, toHom_comp]
      simp [τ]
    by_cases h0 : τ = 0
    · refine ⟨1, ?_⟩
      rw [h0, map_zero, map_zero] at hτ
      rw [map_add, map_one, map_mul, map_mul, hτ, zero_mul, mul_zero, add_zero, one_pow]
    · refine ⟨1 - 2 * toHom j (TheRing.x A t), ?_⟩
      have hu : ((toBase t).fiberToSpecResidueField s).appTop.hom
          ((Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).inv τ⁻¹) *
          toHom j (TheRing.of A t t) = 1 := by
        rw [hτ, ← map_mul, ← map_mul, inv_mul_cancel₀ h0, map_one, map_one]
      have hr := congrArg (toHom j) (TheRing.rel₁ A t)
      simp only [map_mul, map_add, map_sub, map_pow, map_zero] at hr
      simp only [map_mul, map_add, map_one, map_ofNat]
      generalize ((toBase t).fiberToSpecResidueField s).appTop.hom
          ((Scheme.ΓSpecIso ((Spec (.of A)).residueField s)).inv τ⁻¹) = r at hu
      linear_combination (4 * r) * hr - (4 * (toHom j (TheRing.of A t t) * toHom j (TheRing.y A t) -
        toHom j (TheRing.x A t) ^ 2 + toHom j (TheRing.x A t))) * hu
  have he : h * (h * toHom j (TheRing.z A t)) = 1 := by
    rw [← mul_assoc, ← sq, ← hh, ← map_mul, TheRing.rel₂, map_one]
  let c₁ : MorphismProperty.Over FEt ⊤ (Spec (.of A)) := cover (u := 1) (v := 1) (one_mul 1) hw
  let e₁ : (pb (j ≫ toBase t)).obj c₁ ≅ (pb j).obj (theCover t hw) :=
    coverIso (j ≫ toBase t) j _ _ _ _ h _ (by rw [hh, map_one, mul_one]) he
  let e₂ : (pb ((toBase t).fiberToSpecResidueField s)).obj ((pb i).obj c₁) ≅
      (pb (j ≫ toBase t)).obj c₁ :=
    ((MorphismProperty.Over.pullbackComp ((toBase t).fiberToSpecResidueField s) i).app c₁).symm ≪≫
      (MorphismProperty.Over.pullbackCongr hij.symm).app c₁
  exact ⟨(pb i).obj c₁, ⟨e₂ ≪≫ e₁⟩⟩

/-- The section `(0, 0)` of `X ⟶ Spec A`. -/
noncomputable def section₀ : TheRing A t →+* A :=
  TheRing.lift (RingHom.id A) 0 0 1 (by simp) (by simp)

/-- The section `(1, 0)` of `X ⟶ Spec A`. -/
noncomputable def section₁ : TheRing A t →+* A :=
  TheRing.lift (RingHom.id A) 1 0 1 (by simp) (by simp)

/-- The section `(0, 0)` of `X ⟶ Spec A`, as a morphism. -/
noncomputable def toBaseSection : Spec (.of A) ⟶ Spec (.of (TheRing A t)) :=
  Spec.map (CommRingCat.ofHom (section₀ t))

lemma toBaseSection_comp : toBaseSection t ≫ toBase t = 𝟙 _ := by
  rw [toBaseSection, ← Spec.map_comp, ← CommRingCat.ofHom_comp, section₀, TheRing.lift_comp_of]
  exact Spec.map_id _

end Cover

section NotSquare

open Polynomial

variable {A : Type u} [CommRing A] [IsDomain A] (t : A)

/-- A square root `g` of `1 + 4 t y` takes the opposite values `± 1` at the sections `(0, 0)` and
`(1, 0)`, because `g = ± (1 - 2 x)` on the generic fibre. -/
lemma exists_generic_value (ht : t ≠ 0) (g : TheRing A t)
    (hg : g ^ 2 = 1 + 4 * (TheRing.of A t t * TheRing.y A t)) :
    ∃ ε : A, ε ^ 2 = 1 ∧ section₀ t g = ε ∧ section₁ t g = -ε := by
  let K := FractionRing A
  let ψ : A →+* K := algebraMap A K
  have hψ : Function.Injective ψ := IsFractionRing.injective A K
  have htK : ψ t ≠ 0 := fun h ↦ ht (hψ (h.trans (map_zero ψ).symm))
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
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ htK, C_1, map_one]
  rw [hpe] at hq
  have e₁ : (s.comp C).comp ψ t * ((s.comp C).comp ψ t * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)) -
      s X ^ 2 + s X) = 0 := by
    simp only [RingHom.comp_apply]
    linear_combination (s (C (ψ t)) * (s X ^ 2 - s X)) * hτ
  have e₂ : q ^ 2 * (1 + 4 * ((s.comp C).comp ψ t * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X)))) = 1 := by
    simp only [RingHom.comp_apply]
    linear_combination (4 * q ^ 2 * (s X ^ 2 - s X)) * hτ + (q * (1 - 2 * s X) + 1) * hq
  let d : TheRing A t →+* D := TheRing.lift ((s.comp C).comp ψ) (s X) _ _ e₁ e₂
  have hdg : (d g - s p) * (d g + s p) = 0 := by
    have h1 : d g ^ 2 = 1 + 4 * (s (C (ψ t)) * (s (C (ψ t)⁻¹) * (s X ^ 2 - s X))) := by
      rw [← map_pow, hg, map_add, map_one, map_mul, map_mul, map_ofNat, TheRing.lift_of,
        TheRing.lift_y]
      rfl
    rw [hpe]
    linear_combination h1 + (4 * (s X ^ 2 - s X)) * hτ
  -- evaluation at `c = 0` and `c = 1`
  have hev (c : K) (hc : c = 0 ∨ c = 1) : IsUnit (evalRingHom c p) := by
    rcases hc with rfl | rfl
    · simp [p]
    · have : evalRingHom (1 : K) p = -1 := by
        simp only [p, coe_evalRingHom, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]
        ring
      rw [this]
      exact isUnit_one.neg
  let θ₀ : D →+* K := IsLocalization.Away.lift p (hev 0 (Or.inl rfl))
  let θ₁ : D →+* K := IsLocalization.Away.lift p (hev 1 (Or.inr rfl))
  have hθ₀ (r : K[X]) : θ₀ (s r) = eval 0 r := IsLocalization.Away.lift_eq p (hev 0 (Or.inl rfl)) r
  have hθ₁ (r : K[X]) : θ₁ (s r) = eval 1 r := IsLocalization.Away.lift_eq p (hev 1 (Or.inr rfl)) r
  have hq₀ : θ₀ q = 1 := by
    have := congrArg θ₀ hq
    rw [← hpe, map_mul, hθ₀] at this
    simpa [p] using this
  have hq₁ : θ₁ q ^ 2 = 1 := by
    have := congrArg θ₁ hq
    rw [← hpe, map_mul, hθ₁] at this
    have h1 : eval 1 p = -1 := by
      simp only [p, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]
      ring
    rw [h1, map_one] at this
    linear_combination (1 - θ₁ q) * this
  have h₀ : θ₀.comp d = ψ.comp (section₀ t) :=
    TheRing.hom_ext (by ext r; simp [d, section₀, hθ₀]) (by simp [d, section₀, hθ₀])
      (by simp [d, section₀, hθ₀]) (by simp [d, section₀, hq₀])
  have h₁ : θ₁.comp d = ψ.comp (section₁ t) :=
    TheRing.hom_ext (by ext r; simp [d, section₁, hθ₁]) (by simp [d, section₁, hθ₁])
      (by simp [d, section₁, hθ₁]) (by simp [d, section₁, hq₁])
  have e0 := RingHom.congr_fun h₀ g
  have e1 := RingHom.congr_fun h₁ g
  simp only [RingHom.comp_apply] at e0 e1
  have hp₀ : θ₀ (s p) = 1 := by rw [hθ₀]; simp [p]
  have hp₁ : θ₁ (s p) = -1 := by
    rw [hθ₁]
    simp only [p, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]
    ring
  have main : section₁ t g = - section₀ t g ∧ section₀ t g ^ 2 = 1 := by
    rcases mul_eq_zero.mp hdg with h | h
    · rw [sub_eq_zero] at h
      rw [h, hp₀] at e0
      rw [h, hp₁] at e1
      exact ⟨hψ (by rw [map_neg, ← e0, ← e1]), hψ (by rw [map_pow, ← e0, one_pow, map_one])⟩
    · have h' : d g = - s p := by linear_combination h
      rw [h', map_neg, hp₀] at e0
      rw [h', map_neg, hp₁] at e1
      exact ⟨hψ (by rw [map_neg, ← e0, ← e1]), hψ (by rw [map_pow, ← e0, neg_one_sq, map_one])⟩
  exact ⟨section₀ t g, main.2, rfl, main.1⟩

/-- `1 + 4 t y` has no square root on `X`, if `t` is a nonzero non-unit and `2` is not in some
maximal ideal containing `t`. -/
theorem not_exists_sq_eq (ht : t ≠ 0) (m : Ideal A) [m.IsMaximal] (htm : t ∈ m) (h2 : (2 : A) ∉ m)
    (g : TheRing A t) : g ^ 2 ≠ 1 + 4 * (TheRing.of A t t * TheRing.y A t) := by
  intro hg
  let k := A ⧸ m
  let _ : Field k := Ideal.Quotient.field m
  let q : A →+* k := Ideal.Quotient.mk m
  have hqt : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr htm
  -- on the special fibre `g` is a constant `ε = ± 1`
  let f : TheRing A t →+* MvPolynomial (Fin 2) k :=
    TheRing.lift (MvPolynomial.C.comp q) (MvPolynomial.X 0) (MvPolynomial.X 1) 1 (by simp [hqt])
      (by simp [hqt])
  have hf : f g ^ 2 = 1 := by
    rw [← map_pow, hg]
    simp [f, hqt]
  have h₀ : (MvPolynomial.eval₂Hom (RingHom.id k) ![0, 0]).comp f = q.comp (section₀ t) :=
    TheRing.hom_ext (by ext r; simp [f, section₀]) (by simp [f, section₀]) (by simp [f, section₀])
      (by simp [f, section₀])
  have h₁ : (MvPolynomial.eval₂Hom (RingHom.id k) ![1, 0]).comp f = q.comp (section₁ t) :=
    TheRing.hom_ext (by ext r; simp [f, section₁]) (by simp [f, section₁]) (by simp [f, section₁])
      (by simp [f, section₁])
  have hspecial : q (section₀ t g) = q (section₁ t g) := by
    have e₀ := RingHom.congr_fun h₀ g
    have e₁ := RingHom.congr_fun h₁ g
    simp only [RingHom.comp_apply] at e₀ e₁
    rw [← e₀, ← e₁]
    rcases mul_self_eq_one_iff.mp ((sq _).symm.trans hf) with h | h <;> simp [h]
  -- on the generic fibre `g = ± (1 - 2 x)`
  obtain ⟨ε, hε, h0, h1⟩ := exists_generic_value t ht g hg
  rw [h0, h1, map_neg] at hspecial
  have hq2 : q 2 = 0 := by
    have hqε : q ε ^ 2 = 1 := by rw [← map_pow, hε, map_one]
    have h3 : 2 * q ε = 0 := by linear_combination hspecial
    rw [map_ofNat]
    linear_combination q ε * h3 - 2 * hqε
  exact h2 (Ideal.Quotient.eq_zero_iff_mem.mp hq2)

end NotSquare

section Conclusion

open Polynomial

/-- The covering does not come from the base. -/
theorem not_exists_iso_pullback {A : Type u} [CommRing A] [IsDomain A] (t : A) {w : A}
    (hw : 2 * w = 1) (ht : t ≠ 0) (htu : ¬ IsUnit t) :
    ¬ ∃ (S' : Scheme.{u}) (q : S' ⟶ Spec (.of A))
      (e : (theCover t hw).left ≅ pullback (toBase t) q),
      e.hom ≫ pullback.fst (toBase t) q = (theCover t hw).hom := by
  rintro ⟨S', q, e, he⟩
  obtain ⟨m, hm, htm⟩ := exists_max_ideal_of_mem_nonunits htu
  have h2 : (2 : A) ∉ m := fun h ↦ hm.ne_top (m.eq_top_of_isUnit_mem h (IsUnit.of_mul_eq_one w hw))
  -- the section `(0, 0)` lifts to the covering: there `1 + 4 t y = 1`
  let l : DoubleCover (TheRing A t) (1 + 4 * (TheRing.of A t t * TheRing.y A t)) →+* A :=
    DoubleCover.lift (section₀ t) 1 (by simp [section₀])
  let σ : Spec (.of A) ⟶ (theCover t hw).left := Spec.map (CommRingCat.ofHom l)
  have hσ : σ ≫ (theCover t hw).hom = toBaseSection t := by
    change Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom _) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, DoubleCover.lift_comp_of, toBaseSection]
  -- hence `S'` has a section, and the covering has a section over `X`
  let τ : Spec (.of A) ⟶ S' := σ ≫ e.hom ≫ pullback.snd (toBase t) q
  have hτ : τ ≫ q = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% he, reassoc_of% hσ,
      toBaseSection_comp]
  let ρ : Spec (.of (TheRing A t)) ⟶ (theCover t hw).left :=
    pullback.lift (𝟙 _) (toBase t ≫ τ) (by rw [Category.assoc, hτ, Category.comp_id,
      Category.id_comp]) ≫ e.inv
  have hρ : ρ ≫ (theCover t hw).hom = 𝟙 _ := by
    rw [← he, Category.assoc, e.inv_hom_id_assoc, pullback.lift_fst]
  obtain ⟨r, hr⟩ := Spec.map_surjective (R := .of (DoubleCover (TheRing A t)
    (1 + 4 * (TheRing.of A t t * TheRing.y A t)))) (S := .of (TheRing A t)) ρ
  have hr' : r.hom.comp (AdjoinRoot.of _) = RingHom.id _ := by
    have h1 : CommRingCat.ofHom (AdjoinRoot.of (X ^ 2 - C (1 + 4 *
        (TheRing.of A t t * TheRing.y A t)) : (TheRing A t)[X])) ≫ r = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_id, hr]
      exact hρ
    exact congrArg CommRingCat.Hom.hom h1
  refine not_exists_sq_eq t ht m htm h2 (r.hom (AdjoinRoot.root _)) ?_
  rw [← map_pow, root_sq, ← RingHom.comp_apply, hr', RingHom.id_apply]

end Conclusion

end NonProperDescent

open NonProperDescent

/-- IX.6.10: the conclusion of IX.6.7 fails for `f : X ⟶ S` of finite type with a section, instead
of proper. For every discrete valuation ring `A` in which `2` is invertible there are a morphism
of finite presentation `f : X ⟶ S = Spec A` (with `X` affine) with geometrically connected fibres
and a section, and an étale covering `Y` of `X` that is geometrically trivial on every fibre `X_s`
but is not isomorphic over `X` to `X ×_S S'` for any `S`-scheme `S'` (étale or not).

SGA's example is the complement of a point in the union of a degenerating conic and the plane of
its special fibre. The one used here is simpler (see the module docstring). SGA also notes that
the fibres in its example are geometrically simply connected; here the generic fibre is a line
minus a point. The end of the remark, on universally open morphisms, is
false: see `exists_universallyOpen_and_not_exists_iso_pullback`. -/
theorem exists_isGeometricallyTrivial_and_not_exists_iso_pullback (A : Type u) [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] (h2 : IsUnit (2 : A)) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) (Y : MorphismProperty.Over FEt ⊤ X),
      IsAffine X ∧ LocallyOfFinitePresentation f ∧ GeometricallyConnected f ∧
      (∃ σ : Spec (.of A) ⟶ X, σ ≫ f = 𝟙 _) ∧
      (∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y)) ∧
      ¬ ∃ (S' : Scheme.{u}) (q : S' ⟶ Spec (.of A)) (e : Y.left ≅ pullback f q),
        e.hom ≫ pullback.fst f q = Y.hom := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  refine ⟨_, toBase t, theCover t hw, inferInstance, ?_, inferInstance,
    ⟨toBaseSection t, toBaseSection_comp t⟩, isGeometricallyTrivial_theCover t hw,
    not_exists_iso_pullback t hw ht.ne_zero ht.not_isUnit⟩
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  refine RingHom.FinitePresentation.comp (RingHom.FinitePresentation.of_surjective _
    Ideal.Quotient.mk_surjective ?_) ?_
  · rw [Ideal.mk_ker]
    exact Submodule.fg_span ((Set.finite_singleton _).insert _)
  · exact (RingHom.finitePresentation_algebraMap (A := A) (B := MvPolynomial (Fin 3) A)).mpr
      inferInstance

end SGA.SGA1.ExposeIX

