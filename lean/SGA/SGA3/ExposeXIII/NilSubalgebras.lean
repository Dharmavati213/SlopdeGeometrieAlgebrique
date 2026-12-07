/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Rank

/-!
# SGA 3, Exposé XIII, 4.1–4.3: nilspaces and regular elements of a Lie algebra

For an element `a` of a Lie algebra `L`, SGA's `Nil(a, L)` is mathlib's `LieSubalgebra.engel`. SGA's
nilpotent rank is mathlib's `LieAlgebra.rank`, and `a` is regular iff its Killing polynomial has a
root `0` of multiplicity equal to the rank.

* 4.1: `Nil(a, L)` is a subalgebra, equal to its own normalizer. (Over any commutative ring.)
* 4.2 and 4.3, over a field `K` with `dim L ≤ #K`. SGA supposes nothing about `K`: the case of a
  small finite field is not proved here.

Missing: 4.4–4.8.
-/

namespace SGA.SGA3.ExposeXIII

section Ring

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- XIII.4.1: the nilspace `Nil(a, L)` of `ad(a)`, as a Lie subalgebra. -/
def nil (a : L) : LieSubalgebra R L := LieSubalgebra.engel R a

theorem mem_nil_iff (a x : L) : x ∈ nil R a ↔ ∃ n : ℕ, ((LieAlgebra.ad R L a) ^ n) x = 0 :=
  LieSubalgebra.mem_engel_iff R a x

/-- XIII.4.1: the nilspace is its own normalizer. -/
theorem normalizer_nil (a : L) : (nil R a).normalizer = nil R a :=
  LieSubalgebra.normalizer_engel R a

end Ring

section Field

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

/-- XIII.4.2: the dimension of `Nil(a, L)` is at least the nilpotent rank of `L`. -/
theorem rank_le_finrank_nil (a : L) : LieAlgebra.rank K L ≤ Module.finrank K (nil K a) :=
  LieAlgebra.rank_le_finrank_engel K a

/-- XIII.4.2: equality holds iff `a` is regular. (For a basis of `L`, this means that the
coefficient `c_{n-r}(a)` of the Killing polynomial is not zero:
`LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero`.) -/
theorem isRegular_iff_finrank_nil (a : L) :
    LieAlgebra.IsRegular K a ↔ Module.finrank K (nil K a) = LieAlgebra.rank K L :=
  LieAlgebra.isRegular_iff_finrank_engel_eq_rank K a

open Cardinal in
/-- XIII.4.2, over a field `K` with `dim L ≤ #K`: if `a` is regular, `Nil(a, L)` is contained in
`Nil(x, L)` for every `x` in `Nil(a, L)`. -/
theorem nil_le_nil (h : Module.finrank K L ≤ #K) {a : L} (ha : LieAlgebra.IsRegular K a) {x : L}
    (hx : x ∈ nil K a) : nil K a ≤ nil K x := by
  let E : {E | ∃ y ∈ nil K a, LieSubalgebra.engel K y = E} :=
    ⟨nil K a, a, LieSubalgebra.self_mem_engel K a, rfl⟩
  have hmin : IsMin E := by
    rintro ⟨E', y, hy, rfl⟩ hle
    have hle' : nil K y ≤ nil K a := hle
    have h1 : Module.finrank K (nil K a) ≤ Module.finrank K (nil K y) := by
      rw [(isRegular_iff_finrank_nil a).mp ha]
      exact rank_le_finrank_nil y
    have h2 : (nil K y).toSubmodule = (nil K a).toSubmodule :=
      Submodule.eq_of_le_of_finrank_le hle' h1
    have h3 : nil K y = nil K a := LieSubalgebra.toSubmodule_injective h2
    exact h3.ge
  exact LieAlgebra.engel_isBot_of_isMin h (nil K a) E le_rfl hmin
    ⟨nil K x, x, hx, rfl⟩

open Cardinal in
/-- XIII.4.2, over a field `K` with `dim L ≤ #K`: if `a` is regular, `Nil(a, L)` is nilpotent. -/
theorem isNilpotent_nil (h : Module.finrank K L ≤ #K) {a : L} (ha : LieAlgebra.IsRegular K a) :
    LieRing.IsNilpotent (nil K a) :=
  LieSubalgebra.isNilpotent_of_forall_le_engel _ fun _ hx ↦ nil_le_nil h ha hx

open Cardinal in
/-- XIII.4.2, over a field `K` with `dim L ≤ #K`: if `a` is regular, `Nil(a, L)` is a Cartan
subalgebra of `L`. -/
theorem isCartanSubalgebra_nil (h : Module.finrank K L ≤ #K) {a : L}
    (ha : LieAlgebra.IsRegular K a) : (nil K a).IsCartanSubalgebra where
  nilpotent := isNilpotent_nil h ha
  self_normalizing := normalizer_nil K a

omit [Module.Finite K L] in
/-- XIII.4.3: a nilpotent subalgebra which contains `a` is contained in `Nil(a, L)`. -/
theorem le_nil_of_isNilpotent {H : LieSubalgebra K L} [LieRing.IsNilpotent H] {a : L} (ha : a ∈ H) :
    H ≤ nil K a := by
  intro x hx
  obtain ⟨n, hn⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra K H
  have key : ∀ (m : ℕ) (y : H),
      (((LieAlgebra.ad K H ⟨a, ha⟩) ^ m) y : L) = ((LieAlgebra.ad K L a) ^ m) (y : L) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  refine (mem_nil_iff K a x).mpr ⟨n, ?_⟩
  have h1 := key n ⟨x, hx⟩
  rw [hn] at h1
  exact h1.symm

open Cardinal in
/-- XIII.4.3, over a field `K` with `dim L ≤ #K`: let `a` be regular and `H` a Lie subalgebra which
contains `a`. Then `H` is nilpotent iff it is contained in `Nil(a, L)`. -/
theorem isNilpotent_iff_le_nil (h : Module.finrank K L ≤ #K) {a : L}
    (ha : LieAlgebra.IsRegular K a) {H : LieSubalgebra K L} (haH : a ∈ H) :
    LieRing.IsNilpotent H ↔ H ≤ nil K a := by
  refine ⟨fun _ ↦ le_nil_of_isNilpotent haH, fun hle ↦ ?_⟩
  have := isNilpotent_nil h ha
  exact Function.Injective.lieAlgebra_isNilpotent (f := LieSubalgebra.inclusion hle)
    (LieSubalgebra.inclusion_injective hle)

end Field

end SGA.SGA3.ExposeXIII
