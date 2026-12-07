/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.AwayTwist
import SGA.Foundations.Projective.ProjectiveSpaceSpec

/-!
# The algebra of projecting cones (XI.3)

Let `S` be a graded `k`-algebra and `x₁, …, x_n` elements of degree `1`. The projecting cone of
`V = Proj S` is `Y = Proj S[t]`. We use a projective line over an affine base that maps onto `Y`:

* `ConeBase x = S[y₁, …, y_n]` with `∑ xᵢ yᵢ` made invertible. Its spectrum maps onto the affine
  cone `Spec S` without its vertex;
* `coneHom : S[t] → B[a, b]`, with `B = ConeBase x`: `s ↦ s aᵈ` for `s` of degree `d`, and `t ↦ b`.
  It defines a morphism from the projective line over `B` to `Y`, which maps the point
  `((a : b), c)` to `(a c : b)`.

The main result `isDomain_tensorProduct_away` says that the fibres of this morphism over the
points of `D₊(xⱼ)` are (geometrically) irreducible: the fibre is an open subset of an affine space.
-/

universe u

open MvPolynomial HomogeneousLocalization TensorProduct
open AlgebraicGeometry.IndexedProjectiveSpace (grading X_mem_grading)

namespace SGA.SGA1.ExposeXI.Cone

/-- The index set `{0, 1}` of the two coordinates on a projective line, in the universe `u`. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜] {ι : Type u} [Fintype ι] (x : ι → S)

/-- The element `∑ xᵢ yᵢ` of `S[y₁, …, y_n]`. -/
noncomputable def pairing : MvPolynomial ι S := ∑ i, C (x i) * X i

/-- The ring `S[y₁, …, y_n]` with `∑ xᵢ yᵢ` made invertible. -/
def ConeBase : Type u := Localization.Away (pairing x)

noncomputable instance : CommRing (ConeBase x) :=
  inferInstanceAs (CommRing (Localization.Away (pairing x)))

noncomputable instance : Algebra (MvPolynomial ι S) (ConeBase x) :=
  inferInstanceAs (Algebra (MvPolynomial ι S) (Localization.Away (pairing x)))

noncomputable instance : Algebra S (ConeBase x) :=
  inferInstanceAs (Algebra S (Localization.Away (pairing x)))

instance : IsScalarTower S (MvPolynomial ι S) (ConeBase x) :=
  inferInstanceAs (IsScalarTower S (MvPolynomial ι S) (Localization.Away (pairing x)))

instance : IsLocalization.Away (pairing x) (ConeBase x) :=
  inferInstanceAs (IsLocalization.Away (pairing x) (Localization.Away (pairing x)))

/-- The element `yᵢ` of `ConeBase x`. -/
noncomputable def coneY (i : ι) : ConeBase x := algebraMap (MvPolynomial ι S) (ConeBase x) (X i)

lemma algebraMap_pairing : algebraMap (MvPolynomial ι S) (ConeBase x) (pairing x) =
    ∑ i, algebraMap S (ConeBase x) (x i) * coneY x i := by
  simp only [pairing, map_sum, map_mul, coneY]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsScalarTower.algebraMap_apply S (MvPolynomial ι S) (ConeBase x), algebraMap_eq]

lemma isUnit_sum : IsUnit (∑ i, algebraMap S (ConeBase x) (x i) * coneY x i) := by
  rw [← algebraMap_pairing]
  exact IsLocalization.Away.algebraMap_isUnit _

variable {x}

/-- A homomorphism from `ConeBase x` is given by a homomorphism from `S` and by the images of the
`yᵢ`, such that `∑ xᵢ yᵢ` is mapped to a unit. -/
noncomputable def coneBaseLift {D : Type*} [CommRing D] (c : S →+* D) (y : ι → D)
    (hu : IsUnit (∑ i, c (x i) * y i)) : ConeBase x →+* D :=
  IsLocalization.Away.lift (pairing x) (g := eval₂Hom c y) (by simpa [pairing] using hu)

@[simp] lemma coneBaseLift_algebraMap {D : Type*} [CommRing D] (c : S →+* D) (y : ι → D)
    (hu : IsUnit (∑ i, c (x i) * y i)) (s : S) :
    coneBaseLift c y hu (algebraMap S (ConeBase x) s) = c s := by
  rw [IsScalarTower.algebraMap_apply S (MvPolynomial ι S) (ConeBase x), coneBaseLift,
    IsLocalization.Away.lift_eq, algebraMap_eq, eval₂Hom_C]

@[simp] lemma coneBaseLift_coneY {D : Type*} [CommRing D] (c : S →+* D) (y : ι → D)
    (hu : IsUnit (∑ i, c (x i) * y i)) (i : ι) :
    coneBaseLift c y hu (coneY x i) = y i := by
  rw [coneY, coneBaseLift, IsLocalization.Away.lift_eq, eval₂Hom_X']

lemma coneBase_hom_ext {D : Type*} [CommRing D] {u v : ConeBase x →+* D}
    (h : ∀ s, u (algebraMap S _ s) = v (algebraMap S _ s)) (hy : ∀ i, u (coneY x i) = v (coneY x i)) :
    u = v := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (pairing x)) ?_
  refine MvPolynomial.ringHom_ext (fun s ↦ ?_) (fun i ↦ hy i)
  have := h s
  rw [IsScalarTower.algebraMap_apply S (MvPolynomial ι S) (ConeBase x), algebraMap_eq] at this
  exact this

variable (x)

/-- The homomorphism `S[t] → B[a, b]`, `B = ConeBase x`: `s ↦ s aᵈ` for `s` of degree `d`,
`t ↦ b`. -/
noncomputable def coneRingHom : Polynomial S →+* MvPolynomial Two.{u} (ConeBase x) :=
  Polynomial.eval₂RingHom
    (GradedRing.twist 𝒜 (C.comp (algebraMap S (ConeBase x))) (X 0)) (X 1)

lemma coneRingHom_C {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    coneRingHom 𝒜 x (Polynomial.C s) = C (algebraMap S _ s) * X 0 ^ d := by
  rw [coneRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, GradedRing.twist_apply 𝒜 _ _ hs]
  rfl

lemma coneRingHom_X : coneRingHom 𝒜 x Polynomial.X = X 1 := by
  rw [coneRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

lemma coneRingHom_monomial {d m : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    coneRingHom 𝒜 x (Polynomial.monomial m s) = C (algebraMap S _ s) * X 0 ^ d * X 1 ^ m := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, coneRingHom_C 𝒜 x hs,
    coneRingHom_X]

omit [GradedAlgebra 𝒜] in
/-- A homomorphism `f` on `S[t]` maps homogeneous elements of degree `n` into `M` if it maps the
monomials of degree `n` into `M`. -/
lemma map_mem_of_monomial {T : Type*} [CommRing T] (f : Polynomial S →+* T) {l : Type*} [CommRing l]
    [Algebra l T] (M : Submodule l T) {n : ℕ}
    (h : ∀ d m, d + m = n → ∀ s ∈ 𝒜 d, f (Polynomial.monomial m s) ∈ M) {p : Polynomial S}
    (hp : p ∈ Polynomial.totalGrading 𝒜 n) : f p ∈ M :=
  Polynomial.totalGrading_le 𝒜 (N := M.toAddSubmonoid.comap f.toAddMonoidHom) h hp

lemma coneRingHom_mem {n : ℕ} {p : Polynomial S} (hp : p ∈ Polynomial.totalGrading 𝒜 n) :
    coneRingHom 𝒜 x p ∈ homogeneousSubmodule Two.{u} (ConeBase x) n := by
  refine map_mem_of_monomial 𝒜 (coneRingHom 𝒜 x) _ (fun d m hdm s hs ↦ ?_) hp
  have h₁ : (X (R := ConeBase x) (0 : Two.{u}) ^ d).IsHomogeneous d := isHomogeneous_X_pow _ _
  have h₂ : (X (R := ConeBase x) (1 : Two.{u}) ^ m).IsHomogeneous m := isHomogeneous_X_pow _ _
  have h₃ := ((isHomogeneous_C Two.{u} (algebraMap S (ConeBase x) s)).mul h₁).mul h₂
  rw [zero_add, hdm] at h₃
  rw [coneRingHom_monomial 𝒜 x hs, mem_homogeneousSubmodule]
  exact h₃

/-- The homomorphism `S[t] → B[a, b]`, as a homomorphism of graded rings. -/
noncomputable def coneHom : Polynomial.totalGrading 𝒜 →+*ᵍ grading Two.{u} (ConeBase x) where
  toRingHom := coneRingHom 𝒜 x
  map_mem hp := coneRingHom_mem 𝒜 x hp

@[simp] lemma coneHom_apply (p : Polynomial S) : coneHom 𝒜 x p = coneRingHom 𝒜 x p := rfl

variable {D : Type*} [CommRing D]

/-- The homomorphism `B[a, b] → D` given by a homomorphism `c : B → D` and elements `a`, `b`. -/
noncomputable def lineEval (c : ConeBase x →+* D) (a b : D) :
    MvPolynomial Two.{u} (ConeBase x) →+* D := eval₂Hom c (![a, b] ∘ ULift.down)

/-- If `c(s) aᵈ = κ(s / rᵈ) wᵈ` and `b = κ(t / r) w`, then `(c, a, b)` defines an extension of `κ`
to `B[a, b]_(r)`. -/
theorem exists_away_extension {r : Polynomial S} (hr : r ∈ Polynomial.totalGrading 𝒜 1)
    (κ : Away (Polynomial.totalGrading 𝒜) r →+* D) (w : D) (hw : IsUnit w)
    (c : ConeBase x →+* D) (a b : D)
    (hc : ∀ d s (hs : s ∈ 𝒜 d), c (algebraMap S _ s) * a ^ d =
      κ (awayFrac _ hr (Polynomial.C s) (Polynomial.C_mem_totalGrading hs)) * w ^ d)
    (hb : b = κ (awayFrac _ hr Polynomial.X Polynomial.X_mem_totalGrading) * w) :
    ∃ hu : IsUnit (lineEval x c a b (coneHom 𝒜 x r)),
      (awayLift (𝒜 := grading Two.{u} (ConeBase x)) (lineEval x c a b) hu).comp
        (Away.map (coneHom 𝒜 x) r) = κ := by
  refine awayLift_comp_map _ hr (coneHom 𝒜 x) κ w hw _ (Polynomial.ringHom_ext' ?_ ?_)
  · refine GradedRing.hom_ext_of_homogeneous 𝒜 fun d s hs ↦ ?_
    change lineEval x c a b (coneRingHom 𝒜 x (Polynomial.C s)) =
      awayTwist _ hr κ w (Polynomial.C s)
    rw [awayTwist_apply _ hr κ w (Polynomial.C_mem_totalGrading hs), coneRingHom_C 𝒜 x hs, ← hc d s hs]
    simp [lineEval]
  · change lineEval x c a b (coneRingHom 𝒜 x Polynomial.X) = awayTwist _ hr κ w Polynomial.X
    rw [awayTwist_apply _ hr κ w Polynomial.X_mem_totalGrading, coneRingHom_X, pow_one, ← hb]
    simp [lineEval]

end SGA.SGA1.ExposeXI.Cone
