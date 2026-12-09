/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.Subalgebra


/-!
# SGA 3, Exposé II, 5.3.0: normalizers and centralizers in a Lie algebra

SGA remarks that for every linear representation of a Lie algebra `𝔤` on `M` and every submodule
`E` of `M`, `Norm_𝔤(E) = {X | X E ⊂ E}` and `Centr_𝔤(E) = {X | X E = 0}` are submodules stable under
the bracket.

* `submoduleNormalizer`, `submoduleCentralizer`: these two Lie subalgebras, for a Lie module `M` of
  `𝔤` over a ring `R` (the case of `Lie(G/S)(S')` over `O(S')`).

The functorial version over `S`, for the representation `ρ'` of `Lie(G/S)` derived from a linear
action of `G`, is in `LieStabilizersSheaf`.
-/

namespace SGA.SGA3.ExposeII

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

variable {M} in
/-- **II 5.3.0**: the normalizer `Norm_𝔤(E) = {X | X E ⊂ E}` of a submodule `E` of a representation
`M` of a Lie algebra `𝔤`; a Lie subalgebra. -/
def submoduleNormalizer (E : Submodule R M) : LieSubalgebra R L where
  carrier := {x | ∀ m ∈ E, ⁅x, m⁆ ∈ E}
  add_mem' {x y} hx hy m hm := by rw [add_lie]; exact E.add_mem (hx m hm) (hy m hm)
  zero_mem' m _ := by rw [zero_lie]; exact E.zero_mem
  smul_mem' c x hx m hm := by rw [smul_lie]; exact E.smul_mem c (hx m hm)
  lie_mem' {x y} hx hy m hm := by
    rw [lie_lie]
    exact E.sub_mem (hx _ (hy m hm)) (hy _ (hx m hm))

variable {M} in
/-- **II 5.3.0**: the centralizer `Centr_𝔤(E) = {X | X E = 0}` of a submodule `E`; a Lie
subalgebra, contained in the normalizer. -/
def submoduleCentralizer (E : Submodule R M) : LieSubalgebra R L where
  carrier := {x | ∀ m ∈ E, ⁅x, m⁆ = 0}
  add_mem' {x y} hx hy m hm := by rw [add_lie, hx m hm, hy m hm, add_zero]
  zero_mem' m _ := zero_lie m
  smul_mem' c x hx m hm := by rw [smul_lie, hx m hm, smul_zero]
  lie_mem' {x y} hx hy m hm := by
    have hym : ⁅y, m⁆ = 0 := hy m hm
    have hxm : ⁅x, m⁆ = 0 := hx m hm
    rw [lie_lie, hym, hxm, lie_zero, lie_zero, sub_zero]

/-- The centralizer is contained in the normalizer. -/
lemma submoduleCentralizer_le_normalizer (E : Submodule R M) :
    submoduleCentralizer R L E ≤ submoduleNormalizer R L E := fun x hx m hm ↦ by
  have h : ⁅x, m⁆ = 0 := hx m hm
  rw [show (⁅x, m⁆ : M) = 0 from h]
  exact E.zero_mem

end SGA.SGA3.ExposeII
