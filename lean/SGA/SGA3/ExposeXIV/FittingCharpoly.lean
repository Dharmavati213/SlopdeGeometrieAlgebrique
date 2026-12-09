/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.FittingDecomposition
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# SGA 3, Exposé XIV, 2.13, (i) ⇒ (iv) over a reduced ring

Let `A` be a reduced ring and `u` an endomorphism of a finite free `A`-module `M`. If
`M = M' ⊕ M''` with `M'`, `M''` stable and free, `u` nilpotent on `M'` and bijective on `M''`
(2.13 (i)), then the characteristic polynomial of `u` is `t ^ r Q(t)` with `r = rank M'` and `Q(0)`
invertible (2.13 (iv)), `exists_charpoly_eq_of_decomposition`: the characteristic polynomial of a
nilpotent endomorphism over a reduced ring is `t ^ r` (`charpoly_eq_X_pow_of_isNilpotent`; mathlib
states it over a domain), and `Q(0) = ± det(u|M'')` is a unit.

SGA's (iv) is local on `Spec A`, for projective `M'`, `M''`; here they are free, which is the
local situation.
-/

open Polynomial Module

namespace SGA.SGA3.ExposeXIV

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- A nilpotent endomorphism of a finite free module over a reduced ring has characteristic
polynomial `t ^ r` (mathlib states it over a domain). -/
lemma charpoly_eq_X_pow_of_isNilpotent [IsReduced A] [Module.Free A M] [Module.Finite A M]
    {φ : Module.End A M} (h : IsNilpotent φ) : φ.charpoly = X ^ finrank A M := by
  nontriviality A
  rw [← sub_eq_zero]
  have hn : IsNilpotent (φ.charpoly - X ^ finrank A M) := by
    rw [finrank_eq_card_chooseBasisIndex]
    apply Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
    exact h.map (LinearMap.toMatrixAlgEquiv (Free.chooseBasis A M))
  ext i
  rw [coeff_zero]
  exact (Polynomial.isNilpotent_iff.1 hn i).eq_zero

/-- **XIV 2.13, (i) ⇒ (iv)** for a reduced ring, when the two summands are free: if
`M = M' ⊕ M''` with `u` nilpotent on `M'` and bijective on `M''`, then the characteristic
polynomial of `u` is `t ^ r Q(t)` with `r = rank M'` and `Q(0)` invertible. -/
theorem exists_charpoly_eq_of_decomposition [IsReduced A] [Module.Free A M] [Module.Finite A M]
    (u : Module.End A M)
    {M' M'' : Submodule A M} [Module.Free A M'] [Module.Finite A M'] [Module.Free A M'']
    [Module.Finite A M''] (hc : IsCompl M' M'') (h' : M' ≤ M'.comap u) (h'' : M'' ≤ M''.comap u)
    (hn : ∃ n, M' ≤ LinearMap.ker (u ^ n)) (hb : Set.BijOn u M'' M'') :
    ∃ Q : A[X], u.charpoly = X ^ finrank A M' * Q ∧ IsUnit (Q.coeff 0) := by
  let u' : Module.End A M' := u.restrict h'
  let u'' : Module.End A M'' := u.restrict h''
  let e := Submodule.prodEquivOfIsCompl M' M'' hc
  have hu : e.conj (u'.prodMap u'') = u := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    simp [LinearEquiv.conj_apply, e, u', u'', Submodule.coe_prodEquivOfIsCompl']
  have hnil : IsNilpotent u' := by
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, LinearMap.ext fun a ↦ Subtype.ext ?_⟩
    rw [LinearMap.zero_apply, Submodule.coe_zero, ← hn a.2]
    rw [Module.End.pow_restrict]
    rfl
  have hbij : Function.Bijective u'' := by
    refine ⟨fun a b hab ↦ Subtype.ext (hb.injOn a.2 b.2 (congrArg Subtype.val hab)), fun b ↦ ?_⟩
    obtain ⟨a, ha, hab⟩ := hb.surjOn b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  refine ⟨u''.charpoly, ?_, ?_⟩
  · rw [← hu, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap,
      charpoly_eq_X_pow_of_isNilpotent hnil]
  · have hdet : IsUnit (LinearMap.det u'') :=
      (LinearMap.isUnit_iff_isUnit_det u'').1 ((Module.End.isUnit_iff u'').2 hbij)
    rw [LinearMap.det_eq_sign_charpoly_coeff] at hdet
    exact (IsUnit.mul_iff.1 hdet).2

end SGA.SGA3.ExposeXIV
