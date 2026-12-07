/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.LinearCombination
import SGA.Foundations.GroupScheme.PolynomialEquations

/-!
# SGA 1, Exposé XI.4.6: the algebra of a counterexample

Let `f` be an element of a ring `B`. We study three groups which depend on `f` (if `2` is invertible they are étale):

* `KPt f`: the elements `d` with `d (2 - f d) = 0`. The map `d ↦ 1 - f d` goes to the square roots of `1`. It is bijective
  where `f` is invertible, and `d = 0` is the only element where `f = 0`.
* `CPt f`: the square roots of `1` in `B[x] / (x² - (1 - f))`, written `p + q x`.
* `GPt f`: the pairs of a square root `a` of `1` in `B` and an element `p + q x` of `CPt f`, with a reason `d` why `a = p + q`
  where `f = 0`.

Further, `QPt f` is the set of the `d` with `d (2 - f d) = 1`. Here `x = 1 - f d` is a square root of `1 - f` such that
`1 + x` is invertible. The group `KPt f` acts on `QPt f` simply transitively.
-/

universe u

namespace SGA.SGA1.ExposeXI.FiniteCoverExample

variable {B B' : Type*} [CommRing B] [CommRing B'] (f : B)

/-- The elements `d` with `d (2 - f d) = 0`. -/
@[ext] structure KPt where
  /-- The element. -/
  d : B
  eq : d * (2 - f * d) = 0

/-- The square roots `p + q x` of `1` in `B[x] / (x² - (1 - f))`. -/
@[ext] structure CPt where
  /-- The constant coefficient. -/
  p : B
  /-- The coefficient of `x`. -/
  q : B
  sq : p ^ 2 + (1 - f) * q ^ 2 = 1
  mul_eq : p * q = 0

/-- The pairs of a square root `a` of `1` and a square root `p + q x` of `1` in `B[x] / (x² - (1 - f))`, with an element
`d` which shows that `a (p + q) = 1` where `f = 0`. -/
@[ext] structure GPt where
  /-- A square root of `1`. -/
  a : B
  /-- The constant coefficient. -/
  p : B
  /-- The coefficient of `x`. -/
  q : B
  /-- The quotient of `1 - a (p + q)` by `f`. -/
  d : B
  ha : a ^ 2 = 1
  sq : p ^ 2 + (1 - f) * q ^ 2 = 1
  mul_eq : p * q = 0
  hfd : f * d = 1 - a * (p + q)
  hd : d * (2 - f * d) = -q ^ 2

/-- The elements `d` with `d (2 - f d) = 1`. -/
@[ext] structure QPt where
  /-- The element. -/
  d : B
  eq : d * (2 - f * d) = 1

variable {f}

section Groups

instance : Mul (KPt f) := ⟨fun x y ↦ ⟨x.d + y.d - f * x.d * y.d, by
  linear_combination x.eq + (1 - f * x.d) ^ 2 * y.eq⟩⟩

instance : One (KPt f) := ⟨⟨0, by ring⟩⟩

instance : Inv (KPt f) := ⟨fun x ↦ x⟩

lemma KPt.mul_d (x y : KPt f) : (x * y).d = x.d + y.d - f * x.d * y.d := rfl

lemma KPt.one_d : (1 : KPt f).d = 0 := rfl

lemma KPt.inv_eq (x : KPt f) : x⁻¹ = x := rfl

instance : CommGroup (KPt f) where
  __ := Group.ofLeftAxioms (fun x y z ↦ KPt.ext (by simp only [KPt.mul_d]; ring))
      (fun x ↦ KPt.ext (by simp only [KPt.mul_d, KPt.one_d]; ring))
      (fun x ↦ KPt.ext (by simp only [KPt.mul_d, KPt.one_d, KPt.inv_eq]; linear_combination x.eq))
  mul_comm := fun x y ↦ KPt.ext (by simp only [KPt.mul_d]; ring)

instance : Mul (CPt f) := ⟨fun x y ↦ ⟨x.p * y.p + (1 - f) * x.q * y.q, x.p * y.q + x.q * y.p, by
      have h₁ := x.sq; have h₂ := x.mul_eq; have h₃ := y.sq; have h₄ := y.mul_eq
      grind, by
      have h₁ := x.sq; have h₂ := x.mul_eq; have h₃ := y.sq; have h₄ := y.mul_eq
      grind⟩⟩

instance : One (CPt f) := ⟨⟨1, 0, by ring, by ring⟩⟩

instance : Inv (CPt f) := ⟨fun x ↦ x⟩

lemma CPt.mul_p (x y : CPt f) : (x * y).p = x.p * y.p + (1 - f) * x.q * y.q := rfl

lemma CPt.mul_q (x y : CPt f) : (x * y).q = x.p * y.q + x.q * y.p := rfl

lemma CPt.one_p : (1 : CPt f).p = 1 := rfl

lemma CPt.one_q : (1 : CPt f).q = 0 := rfl

lemma CPt.inv_eq (x : CPt f) : x⁻¹ = x := rfl

instance : CommGroup (CPt f) where
  __ := Group.ofLeftAxioms
      (fun x y z ↦ CPt.ext (by simp only [CPt.mul_p, CPt.mul_q]; ring) (by simp only [CPt.mul_p, CPt.mul_q]; ring))
      (fun x ↦ CPt.ext (by simp only [CPt.mul_p, CPt.one_p, CPt.one_q]; ring)
        (by simp only [CPt.mul_q, CPt.one_p, CPt.one_q]; ring))
      (fun x ↦ CPt.ext (by simp only [CPt.mul_p, CPt.inv_eq, CPt.one_p]; linear_combination x.sq)
        (by simp only [CPt.mul_q, CPt.inv_eq, CPt.one_q]; linear_combination 2 * x.mul_eq))
  mul_comm := fun x y ↦ CPt.ext (by simp only [CPt.mul_p]; ring) (by simp only [CPt.mul_q]; ring)

/-- The product of two elements of `GPt f`. -/
def GPt.mul (x y : GPt f) : GPt f where
  a := x.a * y.a
  p := x.p * y.p + (1 - f) * x.q * y.q
  q := x.p * y.q + x.q * y.p
  d := x.d + y.d - f * x.d * y.d + x.a * y.a * x.q * y.q
  ha := by linear_combination y.a ^ 2 * x.ha + y.ha
  sq := by
    have h₁ := x.sq; have h₂ := x.mul_eq; have h₃ := y.sq; have h₄ := y.mul_eq
    grind
  mul_eq := by
    have h₁ := x.sq; have h₂ := x.mul_eq; have h₃ := y.sq; have h₄ := y.mul_eq
    grind
  hfd := by
    have h₁ := x.hfd; have h₂ := y.hfd
    linear_combination (1 - f * y.d) * h₁ + x.a * (x.p + x.q) * h₂
  hd := by
    obtain ⟨a, p, q, d, ha, sq, mul_eq, hfd, hd⟩ := x
    obtain ⟨a', p', q', d', ha', sq', mul_eq', hfd', hd'⟩ := y
    simp only
    have e₁ : (a * a' * q * q') ^ 2 = q ^ 2 * q' ^ 2 := by
      linear_combination a' ^ 2 * q ^ 2 * q' ^ 2 * ha + q ^ 2 * q' ^ 2 * ha'
    have e₂ : (1 - f * d) * (1 - f * d') * (a * a' * q * q') = q ^ 2 * q' ^ 2 := by
      rw [hfd, hfd']
      have e₃ : q * (p + q) = q ^ 2 := by linear_combination mul_eq
      have e₄ : q' * (p' + q') = q' ^ 2 := by linear_combination mul_eq'
      linear_combination a' ^ 2 * q * (p + q) * (q' * (p' + q')) * ha + q * (p + q) * (q' * (p' + q')) * ha' +
        q' * (p' + q') * e₃ + q ^ 2 * e₄
    have e₅ : (1 - f * d) ^ 2 = 1 + f * q ^ 2 := by linear_combination -f * hd
    have e₆ : (d + d' - f * d * d') * (2 - f * (d + d' - f * d * d')) = -q ^ 2 - (1 + f * q ^ 2) * q' ^ 2 := by
      linear_combination hd + (1 - f * d) ^ 2 * hd' - q' ^ 2 * e₅
    have e₇ : (p * q' + q * p') ^ 2 = p ^ 2 * q' ^ 2 + q ^ 2 * p' ^ 2 := by
      linear_combination 2 * p' * q' * mul_eq
    rw [e₇]
    linear_combination e₆ + 2 * e₂ - f * e₁ + q' ^ 2 * sq + q ^ 2 * sq'

instance : Mul (GPt f) := ⟨GPt.mul⟩

instance : One (GPt f) := ⟨⟨1, 1, 0, 0, by ring, by ring, by ring, by ring, by ring⟩⟩

instance : Inv (GPt f) := ⟨fun x ↦ x⟩

lemma GPt.mul_a (x y : GPt f) : (x * y).a = x.a * y.a := rfl

lemma GPt.mul_p (x y : GPt f) : (x * y).p = x.p * y.p + (1 - f) * x.q * y.q := rfl

lemma GPt.mul_q (x y : GPt f) : (x * y).q = x.p * y.q + x.q * y.p := rfl

lemma GPt.mul_d (x y : GPt f) : (x * y).d = x.d + y.d - f * x.d * y.d + x.a * y.a * x.q * y.q := rfl

lemma GPt.inv_eq (x : GPt f) : x⁻¹ = x := rfl

lemma GPt.one_a : (1 : GPt f).a = 1 := rfl

lemma GPt.one_p : (1 : GPt f).p = 1 := rfl

lemma GPt.one_q : (1 : GPt f).q = 0 := rfl

lemma GPt.one_d : (1 : GPt f).d = 0 := rfl

instance : CommGroup (GPt f) where
  __ := Group.ofLeftAxioms
      (fun x y z ↦ GPt.ext (by simp only [GPt.mul_a]; ring) (by simp only [GPt.mul_p, GPt.mul_q]; ring)
        (by simp only [GPt.mul_p, GPt.mul_q]; ring) (by
          simp only [GPt.mul_a, GPt.mul_q, GPt.mul_d]
          linear_combination (-x.a * y.a * x.q * y.q) * z.hfd + (y.a * z.a * y.q * z.q) * x.hfd))
      (fun x ↦ GPt.ext (by simp only [GPt.mul_a, GPt.one_a]; ring)
        (by simp only [GPt.mul_p, GPt.one_p, GPt.one_q]; ring)
        (by simp only [GPt.mul_q, GPt.one_p, GPt.one_q]; ring)
        (by simp only [GPt.mul_d, GPt.one_a, GPt.one_q, GPt.one_d]; ring))
      (fun x ↦ GPt.ext (by simp only [GPt.mul_a, GPt.inv_eq, GPt.one_a]; linear_combination x.ha)
        (by simp only [GPt.mul_p, GPt.inv_eq, GPt.one_p]; linear_combination x.sq)
        (by simp only [GPt.mul_q, GPt.inv_eq, GPt.one_q]; linear_combination 2 * x.mul_eq)
        (by simp only [GPt.mul_d, GPt.inv_eq, GPt.one_d]; linear_combination x.hd + x.q ^ 2 * x.ha))
  mul_comm := fun x y ↦ GPt.ext (by simp only [GPt.mul_a]; ring) (by simp only [GPt.mul_p]; ring)
      (by simp only [GPt.mul_q]; ring) (by simp only [GPt.mul_d]; ring)

end Groups

section Maps

/-- The inclusion of the first group. -/
def incl : KPt f →* GPt f where
  toFun x := ⟨1 - f * x.d, 1, 0, x.d, by linear_combination -f * x.eq, by ring, by ring, by ring, by
    linear_combination x.eq⟩
  map_one' := GPt.ext (by simp only [KPt.one_d, GPt.one_a]; ring) rfl rfl rfl
  map_mul' x y := GPt.ext (by simp only [KPt.mul_d, GPt.mul_a]; ring) (by simp only [GPt.mul_p]; ring)
    (by simp only [GPt.mul_q]; ring) (by simp only [KPt.mul_d, GPt.mul_d]; ring)

lemma incl_d (x : KPt f) : (incl x).d = x.d := rfl

lemma incl_a (x : KPt f) : (incl x).a = 1 - f * x.d := rfl

lemma incl_p (x : KPt f) : (incl x).p = 1 := rfl

lemma incl_q (x : KPt f) : (incl x).q = 0 := rfl

lemma incl_injective : Function.Injective (incl (f := f)) :=
  fun _ _ h ↦ KPt.ext (congrArg GPt.d h)

/-- The projection to the third group. -/
def proj : GPt f →* CPt f where
  toFun x := ⟨x.p, x.q, x.sq, x.mul_eq⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma proj_p (x : GPt f) : (proj x).p = x.p := rfl

lemma proj_q (x : GPt f) : (proj x).q = x.q := rfl

lemma proj_eq_one_iff (x : GPt f) : proj x = 1 ↔ ∃ y : KPt f, incl y = x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp : x.p = 1 := congrArg CPt.p h
    have hq : x.q = 0 := congrArg CPt.q h
    have e₁ := x.hfd
    have e₂ := x.hd
    rw [hp, hq] at e₁
    rw [hq] at e₂
    refine ⟨⟨x.d, by linear_combination e₂⟩, GPt.ext ?_ hp.symm hq.symm rfl⟩
    rw [incl_a]
    linear_combination -e₁
  · rintro ⟨y, rfl⟩
    rfl

variable (χ : B →+* B') {f' : B'} (h : χ f = f')
include h

/-- The image of a point of the first group by a ring homomorphism. -/
def KPt.map : KPt f →* KPt f' where
  toFun x := ⟨χ x.d, by rw [← h]; simpa [map_ofNat] using congrArg χ x.eq⟩
  map_one' := KPt.ext (map_zero χ)
  map_mul' x y := KPt.ext (by simp [KPt.mul_d, h])

/-- The image of a point of the second group by a ring homomorphism. -/
def GPt.map : GPt f →* GPt f' where
  toFun x := ⟨χ x.a, χ x.p, χ x.q, χ x.d, by simpa using congrArg χ x.ha, by rw [← h]; simpa using congrArg χ x.sq,
    by simpa using congrArg χ x.mul_eq, by rw [← h]; simpa using congrArg χ x.hfd,
    by rw [← h]; simpa [map_ofNat] using congrArg χ x.hd⟩
  map_one' := GPt.ext (map_one χ) (map_one χ) (map_zero χ) (map_zero χ)
  map_mul' x y := GPt.ext (by simp [GPt.mul_a]) (by simp [GPt.mul_p, h]) (by simp [GPt.mul_q])
    (by simp [GPt.mul_d, h])

/-- The image of a point of the third group by a ring homomorphism. -/
def CPt.map : CPt f →* CPt f' where
  toFun x := ⟨χ x.p, χ x.q, by rw [← h]; simpa using congrArg χ x.sq, by simpa using congrArg χ x.mul_eq⟩
  map_one' := CPt.ext (map_one χ) (map_zero χ)
  map_mul' x y := CPt.ext (by simp [CPt.mul_p, h]) (by simp [CPt.mul_q])

/-- The image of a point of the torsor by a ring homomorphism. -/
def QPt.map (x : QPt f) : QPt f' := ⟨χ x.d, by rw [← h]; simpa [map_ofNat] using congrArg χ x.eq⟩

lemma incl_map (x : KPt f) : incl (KPt.map χ h x) = GPt.map χ h (incl x) :=
  GPt.ext (by simp [incl, KPt.map, GPt.map, h]) (map_one χ).symm (map_zero χ).symm rfl

omit h in
lemma proj_map (h : χ f = f') (x : GPt f) : proj (GPt.map χ h x) = CPt.map χ h (proj x) := rfl

end Maps

section Torsor

/-- The first group acts on the torsor. -/
def QPt.act (e : KPt f) (x : QPt f) : QPt f := ⟨e.d + x.d - f * e.d * x.d, by
  linear_combination e.eq + (1 - f * e.d) ^ 2 * x.eq - f * e.eq⟩

lemma QPt.act_d (e : KPt f) (x : QPt f) : (QPt.act e x).d = e.d + x.d - f * e.d * x.d := rfl

lemma QPt.one_act (x : QPt f) : QPt.act 1 x = x := QPt.ext (by simp only [act_d, KPt.one_d]; ring)

lemma QPt.mul_act (e e' : KPt f) (x : QPt f) : QPt.act (e * e') x = QPt.act e (QPt.act e' x) :=
  QPt.ext (by simp only [act_d, KPt.mul_d]; ring)

/-- The first group acts simply transitively, if `1 - f` is invertible. -/
lemma QPt.existsUnique_act {τ : B} (hτ : τ * (1 - f) = 1) (x y : QPt f) : ∃! e : KPt f, QPt.act e x = y := by
  have hx := x.eq
  have hy := y.eq
  refine ⟨⟨τ * (x.d + y.d - 1 - f * x.d * y.d), by grind⟩, QPt.ext (by simp only [act_d]; grind), fun e he ↦ KPt.ext ?_⟩
  have h := congrArg QPt.d he
  simp only [act_d] at h
  have h' := e.eq
  grind

/-- If `x` is a square root of `1 - f`, then every point `y` of the torsor defines an element of the second group. -/
def QPt.toG {τ x : B} (hτ : τ * (1 - f) = 1) (hx : x ^ 2 = 1 - f) (y : QPt f) : GPt f where
  a := x * (1 - f * y.d) * τ
  p := 0
  q := x * τ
  d := τ * (y.d - 1)
  ha := by
    have := y.eq
    grind
  sq := by grind
  mul_eq := by ring
  hfd := by grind
  hd := by
    have := y.eq
    grind

lemma QPt.toG_act {τ x : B} (hτ : τ * (1 - f) = 1) (hx : x ^ 2 = 1 - f) (e : KPt f) (y : QPt f) :
    QPt.toG hτ hx (QPt.act e y) = QPt.toG hτ hx y * (incl e)⁻¹ := by
  rw [GPt.inv_eq]
  refine GPt.ext ?_ ?_ ?_ ?_
  · simp only [toG, act_d, GPt.mul_a, incl_a]
    ring
  · simp only [toG, GPt.mul_p, incl_p, incl_q]
    ring
  · simp only [toG, GPt.mul_q, incl_p, incl_q]
    ring
  · simp only [toG, act_d, GPt.mul_d, incl_a, incl_q, incl_d]
    grind

lemma QPt.toG_map (χ : B →+* B') {f' τ' x' : B'} (h : χ f = f') {τ x : B} (hτ : τ * (1 - f) = 1) (hx : x ^ 2 = 1 - f)
    (hτ' : τ' * (1 - f') = 1) (hx' : x' ^ 2 = 1 - f') (eτ : χ τ = τ') (ex : χ x = x') (y : QPt f) :
    QPt.toG hτ' hx' (QPt.map χ h y) = GPt.map χ h (QPt.toG hτ hx y) := by
  subst h eτ ex
  exact GPt.ext (by simp [toG, QPt.map, GPt.map]) (map_zero χ).symm (by simp [toG, GPt.map])
    (by simp [toG, QPt.map, GPt.map])

end Torsor

section Lifting

variable (I : Ideal B)

/-- Two elements of an ideal with square zero have product zero. -/
lemma mul_eq_zero_of_sq (hI : I ^ 2 = ⊥) {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  have h : x * y ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hx hy
  rw [hI] at h
  exact h

variable {κ : B} (hκ : 2 * κ = 1) (hI : I ^ 2 = ⊥)
include hκ hI

/-- The points of the first group lift in exactly one way along an ideal with square zero, if `2` is invertible. -/
lemma KPt.bijective_map : Function.Bijective (KPt.map (Ideal.Quotient.mk I) (rfl : _ = Ideal.Quotient.mk I f)) := by
  constructor
  · intro x y h
    have hm : x.d - y.d ∈ I := Ideal.Quotient.eq.1 (congrArg KPt.d h)
    have h₀ := mul_eq_zero_of_sq I hI hm hm
    have hx := x.eq
    have hy := y.eq
    refine KPt.ext ?_
    have h₁ : (x.d - y.d) * (2 - 2 * f * x.d) = 0 := by
      linear_combination hx - hy - f * h₀
    have h₂ : (2 - 2 * f * x.d) ^ 2 = 4 := by linear_combination -4 * f * hx
    have h₃ : (x.d - y.d) * 4 = 0 := by linear_combination (2 - 2 * f * x.d) * h₁ - (x.d - y.d) * h₂
    linear_combination κ ^ 2 * h₃ - (x.d - y.d) * (2 * κ + 1) * hκ
  · intro z
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective z.d
    have hr : d * (2 - f * d) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [hd, map_ofNat] using z.eq
    set r := d * (2 - f * d) with hrd
    have h₀ : r * r = 0 := mul_eq_zero_of_sq I hI hr hr
    refine ⟨⟨d - r * (1 - f * d) * κ, ?_⟩, KPt.ext ?_⟩
    · have e₁ : (d - r * (1 - f * d) * κ) * (2 - f * (d - r * (1 - f * d) * κ)) =
          r - (2 * κ) * r * (1 - f * d) ^ 2 - f * (r * r) * (1 - f * d) ^ 2 * κ ^ 2 := by
        rw [hrd]; ring
      have e₂ : (1 - f * d) ^ 2 = 1 - f * r := by rw [hrd]; ring
      rw [e₁, e₂, hκ]
      linear_combination (f - f * (1 - f * r) * κ ^ 2) * h₀
    · change Ideal.Quotient.mk I (d - r * (1 - f * d) * κ) = z.d
      rw [map_sub, hd, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul, zero_mul, sub_zero]

/-- The points of the torsor lift in exactly one way along an ideal with square zero, if `2` and `1 - f` are
invertible. -/
lemma QPt.bijective_map {τ : B} (hτ : τ * (1 - f) = 1) :
    Function.Bijective (QPt.map (Ideal.Quotient.mk I) (rfl : _ = Ideal.Quotient.mk I f)) := by
  constructor
  · intro x y h
    have hm : x.d - y.d ∈ I := Ideal.Quotient.eq.1 (congrArg QPt.d h)
    have h₀ := mul_eq_zero_of_sq I hI hm hm
    have hx := x.eq
    have hy := y.eq
    refine QPt.ext ?_
    have h₁ : (x.d - y.d) * (2 - 2 * f * x.d) = 0 := by
      linear_combination hx - hy - f * h₀
    have h₂ : (2 - 2 * f * x.d) ^ 2 = 4 * (1 - f) := by linear_combination -4 * f * hx
    have h₃ : (x.d - y.d) * (4 * (1 - f)) = 0 := by
      linear_combination (2 - 2 * f * x.d) * h₁ - (x.d - y.d) * h₂
    have h₄ : (x.d - y.d) * 4 = 0 := by linear_combination τ * h₃ - 4 * (x.d - y.d) * hτ
    linear_combination κ ^ 2 * h₄ - (x.d - y.d) * (2 * κ + 1) * hκ
  · intro z
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective z.d
    have hr : d * (2 - f * d) - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := z.eq
      simp only [map_sub, map_mul, map_one, map_ofNat, hd, this, sub_self]
    set r := d * (2 - f * d) - 1 with hrd
    have h₀ : r * r = 0 := mul_eq_zero_of_sq I hI hr hr
    refine ⟨⟨d - r * (1 - f * d) * (κ * τ), ?_⟩, QPt.ext ?_⟩
    · have e₁ : (d - r * (1 - f * d) * (κ * τ)) * (2 - f * (d - r * (1 - f * d) * (κ * τ))) =
          r + 1 - (2 * κ) * τ * r * (1 - f * d) ^ 2 - f * (r * r) * (1 - f * d) ^ 2 * (κ * τ) ^ 2 := by
        rw [hrd]; ring
      have e₂ : (1 - f * d) ^ 2 = 1 - f - f * r := by rw [hrd]; ring
      rw [e₁, e₂, hκ]
      linear_combination (τ * f - f * (1 - f - f * r) * (κ * τ) ^ 2) * h₀ - r * hτ
    · change Ideal.Quotient.mk I (d - r * (1 - f * d) * (κ * τ)) = z.d
      rw [map_sub, hd, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_mul, zero_mul, sub_zero]

/-- The points of the third group lift in exactly one way along an ideal with square zero, if `2` is invertible. -/
lemma CPt.bijective_map : Function.Bijective (CPt.map (Ideal.Quotient.mk I) (rfl : _ = Ideal.Quotient.mk I f)) := by
  constructor
  · intro x y h
    have hp : x.p - y.p ∈ I := Ideal.Quotient.eq.1 (congrArg CPt.p h)
    have hq : x.q - y.q ∈ I := Ideal.Quotient.eq.1 (congrArg CPt.q h)
    have h₁ := mul_eq_zero_of_sq I hI hp hp
    have h₂ := mul_eq_zero_of_sq I hI hp hq
    have h₃ := mul_eq_zero_of_sq I hI hq hq
    have a₁ := x.sq
    have a₂ := x.mul_eq
    have b₁ := y.sq
    have b₂ := y.mul_eq
    have e₁ : (x.p - y.p) * x.p + (1 - f) * (x.q - y.q) * x.q = 0 := by
      linear_combination κ * (a₁ - b₁ + h₁ + (1 - f) * h₃) -
        ((x.p - y.p) * x.p + (1 - f) * (x.q - y.q) * x.q) * hκ
    have e₂ : (x.p - y.p) * x.q + x.p * (x.q - y.q) = 0 := by linear_combination a₂ - b₂ + h₂
    have e₃ : (x.p ^ 2 - (1 - f) * x.q ^ 2) ^ 2 = 1 := by
      linear_combination (x.p ^ 2 + (1 - f) * x.q ^ 2 + 1) * a₁ - 4 * (1 - f) * x.p * x.q * a₂
    have e₄ : (x.p - y.p) * (x.p ^ 2 - (1 - f) * x.q ^ 2) = 0 := by
      linear_combination x.p * e₁ - (1 - f) * x.q * e₂
    have e₅ : (x.q - y.q) * (x.p ^ 2 - (1 - f) * x.q ^ 2) = 0 := by
      linear_combination x.p * e₂ - x.q * e₁
    refine CPt.ext ?_ ?_
    · linear_combination (x.p ^ 2 - (1 - f) * x.q ^ 2) * e₄ - (x.p - y.p) * e₃
    · linear_combination (x.p ^ 2 - (1 - f) * x.q ^ 2) * e₅ - (x.q - y.q) * e₃
  · intro z
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective z.p
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective z.q
    have hr : p ^ 2 + (1 - f) * q ^ 2 - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := z.sq
      simp only [map_sub, map_add, map_mul, map_pow, map_one, hp, hq, this, sub_self]
    have hs : p * q ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hp, hq, z.mul_eq]
    obtain ⟨r, hrd⟩ : ∃ r, r = p ^ 2 + (1 - f) * q ^ 2 - 1 := ⟨_, rfl⟩
    obtain ⟨s, hsd⟩ : ∃ s, s = p * q := ⟨_, rfl⟩
    rw [← hrd] at hr
    rw [← hsd] at hs
    have h₁ := mul_eq_zero_of_sq I hI hr hr
    have h₂ := mul_eq_zero_of_sq I hI hr hs
    have h₃ := mul_eq_zero_of_sq I hI hs hs
    -- the correction
    obtain ⟨D, hD⟩ : ∃ D, D = p ^ 2 - (1 - f) * q ^ 2 := ⟨_, rfl⟩
    have hD₁ : r * (D ^ 2 - 1) = 0 := by
      rw [hD]
      linear_combination (r + 2) * h₁ - 4 * (1 - f) * s * h₂ - (p ^ 2 + (1 - f) * q ^ 2 + 1 + r) * r * hrd +
        4 * (1 - f) * r * (p * q + s) * hsd
    have hD₂ : s * (D ^ 2 - 1) = 0 := by
      rw [hD]
      linear_combination (r + 2) * h₂ - 4 * (1 - f) * s * h₃ - (p ^ 2 + (1 - f) * q ^ 2 + 1 + r) * s * hrd +
        4 * (1 - f) * s * (p * q + s) * hsd
    let ε := D * ((1 - f) * q * s - r * p * κ)
    let η := D * (q * r * κ - p * s)
    have hε : ε ∈ I := I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hs) (by
      rw [mul_assoc]; exact I.mul_mem_right _ hr))
    have hη : η ∈ I := I.mul_mem_left _ (I.sub_mem (I.mul_mem_right _ (I.mul_mem_left _ hr)) (I.mul_mem_left _ hs))
    have k₁ := mul_eq_zero_of_sq I hI hε hε
    have k₂ := mul_eq_zero_of_sq I hI hε hη
    have k₃ := mul_eq_zero_of_sq I hI hη hη
    have l₁ : 2 * (p * ε + (1 - f) * q * η) = -r := by
      have : 2 * (p * ε + (1 - f) * q * η) = -(2 * κ) * r * D * (p ^ 2 - (1 - f) * q ^ 2) := by
        simp only [ε, η]
        ring
      rw [this, ← hD, hκ]
      linear_combination -hD₁
    have l₂ : p * η + q * ε = -s := by
      have : p * η + q * ε = -(s * D * (p ^ 2 - (1 - f) * q ^ 2)) := by
        simp only [ε, η]
        ring
      rw [this, ← hD]
      linear_combination -hD₂
    refine ⟨⟨p + ε, q + η, ?_, ?_⟩, CPt.ext ?_ ?_⟩
    · linear_combination l₁ + k₁ + (1 - f) * k₃ - hrd
    · linear_combination l₂ + k₂ - hsd
    · change Ideal.Quotient.mk I (p + ε) = z.p
      rw [map_add, hp, Ideal.Quotient.eq_zero_iff_mem.2 hε, add_zero]
    · change Ideal.Quotient.mk I (q + η) = z.q
      rw [map_add, hq, Ideal.Quotient.eq_zero_iff_mem.2 hη, add_zero]

/-- The points of the second group lift in exactly one way along an ideal with square zero, if `2` is invertible. -/
lemma GPt.bijective_map : Function.Bijective (GPt.map (Ideal.Quotient.mk I) (rfl : _ = Ideal.Quotient.mk I f)) := by
  constructor
  · intro x y h
    have hpq : proj x = proj y := (CPt.bijective_map I hκ hI).1 (by
      rw [← proj_map, ← proj_map, h])
    have hp : x.p = y.p := congrArg CPt.p hpq
    have hq : x.q = y.q := congrArg CPt.q hpq
    have hm : x.a - y.a ∈ I := Ideal.Quotient.eq.1 (congrArg GPt.a h)
    have h₀ := mul_eq_zero_of_sq I hI hm hm
    have ha : x.a = y.a := by
      have e₁ : 2 * ((x.a - y.a) * x.a) = 0 := by linear_combination x.ha - y.ha + h₀
      have e₂ : 2 * (x.a - y.a) = 0 := by linear_combination x.a * e₁ - 2 * (x.a - y.a) * x.ha
      linear_combination κ * e₂ - (x.a - y.a) * hκ
    refine GPt.ext ha hp hq ?_
    have e₁ : f * (x.d - y.d) = 0 := by
      have h₁ := x.hfd
      rw [ha, hp, hq] at h₁
      linear_combination h₁ - y.hfd
    have e₂ : 2 * (x.d - y.d) = 0 := by
      have h₂ := x.hd
      rw [hq] at h₂
      linear_combination h₂ - y.hd + (x.d + y.d) * e₁
    linear_combination κ * e₂ - (x.d - y.d) * hκ
  · intro z
    obtain ⟨w, hw⟩ := (CPt.bijective_map I hκ hI).2 (proj z)
    have hp : Ideal.Quotient.mk I w.p = z.p := congrArg CPt.p hw
    have hq : Ideal.Quotient.mk I w.q = z.q := congrArg CPt.q hw
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective z.a
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective z.d
    -- the first coordinate
    obtain ⟨a, ha, haz⟩ : ∃ a : B, a ^ 2 = 1 ∧ Ideal.Quotient.mk I a = z.a := by
      have ht : a₀ ^ 2 - 1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, ha₀, z.ha, sub_self]
      have h₀ := mul_eq_zero_of_sq I hI ht ht
      refine ⟨a₀ - a₀ * (a₀ ^ 2 - 1) * κ, ?_, ?_⟩
      · have e : (a₀ - a₀ * (a₀ ^ 2 - 1) * κ) ^ 2 =
            a₀ ^ 2 - a₀ ^ 2 * (a₀ ^ 2 - 1) * (2 * κ) + a₀ ^ 2 * ((a₀ ^ 2 - 1) * (a₀ ^ 2 - 1)) * κ ^ 2 := by ring
        rw [e, hκ]
        linear_combination (a₀ ^ 2 * κ ^ 2 - 1) * h₀
      · rw [map_sub, ha₀, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 ht, mul_zero, zero_mul, sub_zero]
    obtain ⟨r, hrd⟩ : ∃ r, r = f * d - 1 + a * (w.p + w.q) := ⟨_, rfl⟩
    obtain ⟨s, hsd⟩ : ∃ s, s = d * (2 - f * d) + w.q ^ 2 := ⟨_, rfl⟩
    have hr : r ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hrd]
      have := z.hfd
      simp only [map_sub, map_add, map_mul, map_one, hp, hq, haz, hd, this]
      ring
    have hs : s ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hsd]
      have := z.hd
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hq, hd, this]
      ring
    have h₁ := mul_eq_zero_of_sq I hI hr hr
    have h₂ := mul_eq_zero_of_sq I hI hr hs
    have h₃ := mul_eq_zero_of_sq I hI hs hs
    have hu : (a * (w.p + w.q)) ^ 2 = 1 + f * w.q ^ 2 := by
      linear_combination (w.p + w.q) ^ 2 * ha + w.sq + 2 * w.mul_eq
    have k : f * s = 2 * (a * (w.p + w.q)) * r - r * r := by
      rw [hrd, hsd]
      linear_combination -hu
    have hε : κ * (s + 2 * d * r) ∈ I := I.mul_mem_left _ (I.add_mem hs (I.mul_mem_left _ hr))
    have hεε := mul_eq_zero_of_sq I hI hε hε
    refine ⟨⟨a, w.p, w.q, d - κ * (s + 2 * d * r), ha, w.sq, w.mul_eq, ?_, ?_⟩, GPt.ext haz hp hq ?_⟩
    · have e : f * (κ * (s + 2 * d * r)) = r := by
        linear_combination κ * k - 2 * κ * r * hrd + κ * h₁ + r * hκ
      linear_combination -e - hrd
    · have e : (1 - f * d) * (κ * (s + 2 * d * r)) * 2 = s := by
        linear_combination (1 - f * d) * (s + 2 * d * r) * hκ - d * k + 2 * d * r * hrd - d * h₁
      linear_combination -hsd - e - f * hεε
    · change Ideal.Quotient.mk I (d - κ * (s + 2 * d * r)) = z.d
      rw [map_sub, hd, Ideal.Quotient.eq_zero_iff_mem.2 hε, sub_zero]

end Lifting

section Equations

open MvPolynomial AlgebraicGeometry EquationSystem

variable {R : Type u} [CommRing R] (r : R) (φ : R →+* B)

/-- The equation of the first group. -/
def kEquations : Set (MvPolynomial (Fin 1) R) := {X 0 * (2 - C r * X 0)}

/-- The equation of the torsor. -/
def qEquations : Set (MvPolynomial (Fin 1) R) := {X 0 * (2 - C r * X 0) - 1}

/-- The equations of the third group. -/
def cEquations : Set (MvPolynomial (Fin 2) R) := {X 0 ^ 2 + (1 - C r) * X 1 ^ 2 - 1, X 0 * X 1}

/-- The equations of the second group. -/
def gEquations : Set (MvPolynomial (Fin 4) R) :=
  {X 0 ^ 2 - 1, X 1 ^ 2 + (1 - C r) * X 2 ^ 2 - 1, X 1 * X 2, C r * X 3 - (1 - X 0 * (X 1 + X 2)),
    X 3 * (2 - C r * X 3) + X 2 ^ 2}

/-- The solutions of the equation of the first group are its points. -/
def kSolutions : Solutions (kEquations r) φ ≃ KPt (φ r) where
  toFun x := ⟨x.1 0, by simpa [kEquations] using x.2⟩
  invFun y := ⟨![y.d], by simpa [kEquations] using y.eq⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i; rfl)
  right_inv y := rfl

/-- The solutions of the equation of the torsor are its points. -/
def qSolutions : Solutions (qEquations r) φ ≃ QPt (φ r) where
  toFun x := ⟨x.1 0, by simpa [qEquations, sub_eq_zero] using x.2⟩
  invFun y := ⟨![y.d], by simpa [qEquations, sub_eq_zero] using y.eq⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i; rfl)
  right_inv y := rfl

/-- The solutions of the equations of the third group are its points. -/
def cSolutions : Solutions (cEquations r) φ ≃ CPt (φ r) where
  toFun x :=
    have h : x.1 0 ^ 2 + (1 - φ r) * x.1 1 ^ 2 = 1 ∧ x.1 0 * x.1 1 = 0 := by
      simpa [cEquations, sub_eq_zero] using x.2
    ⟨x.1 0, x.1 1, h.1, h.2⟩
  invFun y := ⟨![y.p, y.q], by simpa [cEquations, sub_eq_zero] using And.intro y.sq y.mul_eq⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv y := rfl

/-- The solutions of the equations of the second group are its points. -/
def gSolutions : Solutions (gEquations r) φ ≃ GPt (φ r) where
  toFun x :=
    have h : x.1 0 ^ 2 = 1 ∧ x.1 1 ^ 2 + (1 - φ r) * x.1 2 ^ 2 = 1 ∧ x.1 1 * x.1 2 = 0 ∧
        φ r * x.1 3 = 1 - x.1 0 * (x.1 1 + x.1 2) ∧ x.1 3 * (2 - φ r * x.1 3) + x.1 2 ^ 2 = 0 := by
      simpa only [gEquations, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
        eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, eval₂_ofNat] using x.2
    ⟨x.1 0, x.1 1, x.1 2, x.1 3, h.1, h.2.1, h.2.2.1, h.2.2.2.1, eq_neg_of_add_eq_zero_left h.2.2.2.2⟩
  invFun y := ⟨![y.a, y.p, y.q, y.d], by
    have h₁ := y.hd
    have h₂ : y.d * (2 - φ r * y.d) + y.q ^ 2 = 0 := by rw [h₁, neg_add_cancel]
    simp only [gEquations, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, eval₂_ofNat]
    exact ⟨y.ha, y.sq, y.mul_eq, y.hfd, h₂⟩⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv y := rfl

variable {r} {κ : R} (hκ : 2 * κ = 1)
include hκ

lemma map_two_mul (φ : R →+* B) : 2 * φ κ = 1 := by
  have h := congrArg φ hκ
  rwa [map_mul, map_ofNat, map_one] at h

/-- If `2` is invertible, the first group is étale. -/
theorem etale_k : Etale (EquationSystem.scheme (kEquations r)).hom := by
  refine etale_scheme (Set.finite_singleton _) fun B _ φ I hI ↦ ?_
  have h := KPt.bijective_map (f := φ r) I (map_two_mul hκ φ) hI
  have e : Solutions.map (Ideal.Quotient.mk I) rfl = (kSolutions r ((Ideal.Quotient.mk I).comp φ)).symm ∘
      KPt.map (Ideal.Quotient.mk I) rfl ∘ kSolutions r φ := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    rfl
  rw [e]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- If `2` is invertible, the third group is étale. -/
theorem etale_c : Etale (EquationSystem.scheme (cEquations r)).hom := by
  refine etale_scheme (by rw [cEquations]; exact Set.toFinite _) fun B _ φ I hI ↦ ?_
  have h := CPt.bijective_map (f := φ r) I (map_two_mul hκ φ) hI
  have e : Solutions.map (Ideal.Quotient.mk I) rfl = (cSolutions r ((Ideal.Quotient.mk I).comp φ)).symm ∘
      CPt.map (Ideal.Quotient.mk I) rfl ∘ cSolutions r φ := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    rfl
  rw [e]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- If `2` is invertible, the second group is étale. -/
theorem etale_g : Etale (EquationSystem.scheme (gEquations r)).hom := by
  refine etale_scheme (by rw [gEquations]; exact Set.toFinite _) fun B _ φ I hI ↦ ?_
  have h := GPt.bijective_map (f := φ r) I (map_two_mul hκ φ) hI
  have e : Solutions.map (Ideal.Quotient.mk I) rfl = (gSolutions r ((Ideal.Quotient.mk I).comp φ)).symm ∘
      GPt.map (Ideal.Quotient.mk I) rfl ∘ gSolutions r φ := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    rfl
  rw [e]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- If `2` and `1 - r` are invertible, the torsor is étale. -/
theorem etale_q {τ : R} (hτ : τ * (1 - r) = 1) : Etale (EquationSystem.scheme (qEquations r)).hom := by
  refine etale_scheme (Set.finite_singleton _) fun B _ φ I hI ↦ ?_
  have h := QPt.bijective_map (f := φ r) I (map_two_mul hκ φ) hI (τ := φ τ) (by
    rw [← map_one φ, ← map_sub, ← map_mul, hτ])
  have e : Solutions.map (Ideal.Quotient.mk I) rfl = (qSolutions r ((Ideal.Quotient.mk I).comp φ)).symm ∘
      QPt.map (Ideal.Quotient.mk I) rfl ∘ qSolutions r φ := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    rfl
  rw [e]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

omit hκ in
/-- Over an algebraically closed field of characteristic different from `2`, the torsor has a point. -/
lemma nonempty_qPt {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (h2 : (2 : Ω) ≠ 0) (f : Ω) : Nonempty (QPt f) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (1 - f) (n := 2) (by norm_num)
  by_cases h : 1 + x = 0
  · have h' : 1 - x ≠ 0 := fun e ↦ h2 (by linear_combination h + e)
    exact ⟨⟨(1 - x)⁻¹, by field_simp; linear_combination -hx⟩⟩
  · exact ⟨⟨(1 + x)⁻¹, by field_simp; linear_combination -hx⟩⟩

/-- If `2` is invertible, the torsor is surjective over the base. -/
theorem surjective_q : Surjective (EquationSystem.scheme (qEquations r)).hom := by
  refine (surjective_iff _).2 fun s ↦ ?_
  let P : PrimeSpectrum R := s
  let Ω := AlgebraicClosure P.asIdeal.ResidueField
  let φ : R →+* Ω := (algebraMap P.asIdeal.ResidueField Ω).comp (algebraMap R P.asIdeal.ResidueField)
  have h2 : (2 : Ω) ≠ 0 := by
    intro h
    have := map_two_mul hκ φ
    rw [h, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨y⟩ := nonempty_qPt h2 (φ r)
  let ψ := (homEquiv (qEquations r) φ).symm ((qSolutions r φ).symm y)
  let t : PrimeSpectrum (EquationSystem.Ring (qEquations r)) := PrimeSpectrum.comap ψ.1 ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨t, ?_⟩
  change PrimeSpectrum.comap (algebraMap R (EquationSystem.Ring (qEquations r))) t = P
  refine PrimeSpectrum.ext ?_
  change Ideal.comap _ (Ideal.comap ψ.1 ⊥) = P.asIdeal
  rw [Ideal.comap_comap, ψ.2]
  change RingHom.ker φ = _
  rw [RingHom.ker_comp_of_injective _ (algebraMap P.asIdeal.ResidueField Ω).injective]
  exact Ideal.ker_algebraMap_residueField _

end Equations

section Irreducible

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {r : R} (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Let `R` be an integrally closed domain, `r ≠ 0` not invertible, and suppose that `1 - r` is not a square in the field
of fractions. Then the torsor has no point in an integral `R`-algebra `A` such that `Spec A ⟶ Spec R` is surjective. -/
theorem isEmpty_qPt (hr : r ≠ 0) (hr' : ¬ IsUnit r) (hsq : ∀ z : K, z ^ 2 ≠ algebraMap R K (1 - r))
    {A : Type*} [CommRing A] (φ : R →+* A) (hφ : φ.IsIntegral)
    (hs : Function.Surjective (PrimeSpectrum.comap φ)) : IsEmpty (QPt (φ r)) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨q, hq⟩ := hs ⟨⊥, Ideal.isPrime_bot⟩
  let D := A ⧸ q.asIdeal
  let L := FractionRing D
  let ψ : R →+* L := (algebraMap D L).comp ((Ideal.Quotient.mk q.asIdeal).comp φ)
  have hψ : Function.Injective ψ := by
    refine (IsFractionRing.injective D L).comp ?_
    have hq' := congrArg PrimeSpectrum.asIdeal hq
    change Ideal.comap φ q.asIdeal = ⊥ at hq'
    have hker : RingHom.ker ((Ideal.Quotient.mk q.asIdeal).comp φ) = ⊥ := by
      rw [← hq']
      ext a
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    exact (RingHom.injective_iff_ker_eq_bot _).2 hker
  let _ : Algebra R L := ψ.toAlgebra
  let _ : Algebra K L := (IsFractionRing.lift hψ).toAlgebra
  have hψr (a : R) : algebraMap K L (algebraMap R K a) = ψ a := IsFractionRing.lift_algebraMap hψ a
  have : IsScalarTower R K L := .of_algebraMap_eq fun a ↦ (hψr a).symm
  let d : L := algebraMap D L (Ideal.Quotient.mk _ y.d)
  have hd : d * (2 - ψ r * d) = 1 := by
    have := congrArg ((algebraMap D L).comp (Ideal.Quotient.mk q.asIdeal)) y.eq
    rw [map_mul, map_sub, map_ofNat, map_mul, map_one] at this
    exact this
  have hint : IsIntegral R d := by
    obtain ⟨p, hp, hp₀⟩ := hφ y.d
    refine ⟨p, hp, ?_⟩
    have := congrArg ((algebraMap D L).comp (Ideal.Quotient.mk q.asIdeal)) hp₀
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  let a : K := algebraMap R K r
  have ha : a ≠ 0 := fun h ↦ hr (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  let h : K[X] := X ^ 2 + C (-2 / a) * X + C a⁻¹
  have hdeg : h.natDegree = 2 := by
    simp only [h]
    compute_degree!
  have hmonic : h.Monic := by
    simp only [h]
    monicity!
  have hroots : h.roots = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun z hz ↦ ?_
    have hz' : z ^ 2 + -2 / a * z + a⁻¹ = 0 := by
      simpa [h, Polynomial.IsRoot] using (Polynomial.mem_roots'.1 hz).2
    refine hsq (1 - a * z) ?_
    rw [map_sub, map_one]
    change _ = 1 - a
    have h₁ : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [div_eq_mul_inv] at hz'
    linear_combination a ^ 2 * hz' + (2 * a * z - a) * h₁
  have hirr : Irreducible h := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg])
    (by rw [hdeg]; norm_num)).2 hroots
  have hroot : Polynomial.aeval d h = 0 := by
    have h₁ : algebraMap K L a = ψ r := hψr r
    have h₂ : ψ r * algebraMap K L a⁻¹ = 1 := by
      rw [← h₁, ← map_mul, mul_inv_cancel₀ ha, map_one]
    simp only [h, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, div_eq_mul_inv, map_neg, map_ofNat]
    linear_combination (-algebraMap K L a⁻¹) * hd - d ^ 2 * h₂
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmonic
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hint] at hmin
  have hc := congrArg (fun p ↦ p.coeff 0) hmin
  simp only [h, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, mul_zero] at hc
  refine hr' (IsUnit.of_mul_eq_one ((minpoly R d).coeff 0) (IsFractionRing.injective R K ?_))
  rw [map_mul, map_one, ← hc]
  simp [a, mul_inv_cancel₀ ha]

end Irreducible

end SGA.SGA1.ExposeXI.FiniteCoverExample
