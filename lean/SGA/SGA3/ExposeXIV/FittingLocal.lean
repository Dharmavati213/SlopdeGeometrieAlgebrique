/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.FittingDecomposition
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-!
# SGA 3, Exposé XIV, 2.13: the local form of (iv) ⇒ (i)

SGA's condition (iv) is local on `Spec A`. If, on the open sets `D(r)` of a finite cover, `u` is a
root of a polynomial `t^k Q(t)` with `Q(0)` invertible, then `M` has the decomposition (i)
(`hasDecomposition_of_localization`). Locally (iv) gives (ii), `Im u^n + Ker u^n = M_r`
(`sup_eq_top_of_aeval_eq_zero`); (ii) persists for larger exponents (`sup_range_ker_pow_of_le`),
so it holds for one `n` on all the `D(r)`; range and kernel commute with localization, so (ii)
holds on `M` (`exists_sup_range_ker_of_localization`), and (ii) ⇒ (i) is `decomposition_tfae`.
-/

open LinearMap Submodule Polynomial

namespace SGA.SGA3.ExposeXIV

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- If `Im wⁿ + Ker wⁿ = M` with `n ≥ 1`, the same holds for `n + 1`. -/
lemma sup_range_ker_pow_succ {w : Module.End A M} {n : ℕ} (hn : 1 ≤ n)
    (h : range (w ^ n) ⊔ ker (w ^ n) = ⊤) : range (w ^ (n + 1)) ⊔ ker (w ^ (n + 1)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨a, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ _)
  obtain ⟨b, ⟨y', rfl⟩, z', hz', rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : y ∈ _)
  have e : (w ^ n) ((w ^ n) y' + z') = (w ^ (n + 1)) ((w ^ (n - 1)) y') := by
    rw [map_add, mem_ker.1 hz', add_zero, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add,
      ← pow_add]
    congr 2
    omega
  rw [e]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
  rw [mem_ker, pow_succ', Module.End.mul_apply, mem_ker.1 hz, map_zero]

lemma sup_range_ker_pow_of_le {w : Module.End A M} {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (h : range (w ^ n) ⊔ ker (w ^ n) = ⊤) : range (w ^ m) ⊔ ker (w ^ m) = ⊤ := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact sup_range_ker_pow_succ (hn.trans hm) ih


/-- Localization commutes with powers of an endomorphism. -/
lemma map_pow_localized (S : Submonoid A) (g : Module.End A M) (k : ℕ) :
    IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S M)
      (g ^ k) =
    (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S M)
      g) ^ k := by
  induction k with
  | zero => simp [Module.End.one_eq_id, IsLocalizedModule.map_id]
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      IsLocalizedModule.map_comp' S (LocalizedModule.mkLinearMap S M)
        (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S M), ih]

/-- **XIV 2.13 (ii)** is local: if `Im uⁿ + Ker uⁿ = M` holds, for some `n ≥ 1`, after
localization at each element of a finite set generating the unit ideal, it holds on `M`. -/
theorem exists_sup_range_ker_of_localization (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (u : Module.End A M)
    (h : ∀ r ∈ s, ∃ n, 1 ≤ n ∧
      range ((IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
        (LocalizedModule.mkLinearMap (.powers r) M) u) ^ n) ⊔
      ker ((IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
        (LocalizedModule.mkLinearMap (.powers r) M) u) ^ n) = ⊤) :
    ∃ n, 0 < n ∧ range (u ^ n) ⊔ ker (u ^ n) = ⊤ := by
  choose! n hn1 hn using h
  refine ⟨s.sup n + 1, Nat.succ_pos _, ?_⟩
  refine Submodule.eq_top_of_isLocalized₀_span (s : Set A) hs
    (fun r ↦ LocalizedModule (.powers r.1) M) (fun r ↦ LocalizedModule.mkLinearMap _ M) ?_
  rintro ⟨r, hr⟩
  have hr' : r ∈ s := hr
  rw [← IsLocalizedModule.localized₀FrameHom_apply, SupHomClass.map_sup,
    IsLocalizedModule.localized₀FrameHom_apply, IsLocalizedModule.localized₀FrameHom_apply,
    ← LinearMap.range_localizedMap_eq_localized₀_range (p := .powers r)
      (f := LocalizedModule.mkLinearMap (.powers r) M)
      (f' := LocalizedModule.mkLinearMap (.powers r) M),
    ← LinearMap.ker_localizedMap_eq_localized₀_ker (p := .powers r)
      (f := LocalizedModule.mkLinearMap (.powers r) M)
      (f' := LocalizedModule.mkLinearMap (.powers r) M),
    map_pow_localized]
  exact sup_range_ker_pow_of_le (hn1 r hr') ((Finset.le_sup hr').trans (Nat.le_succ _)) (hn r hr')


/-- **XIV 2.13, (iv) ⇒ (i), local form**: let `u` be an endomorphism of a finite `A`-module `M`
and `(r)` a finite family generating the unit ideal. If, after localization at each `r`, `u` is a
root of a polynomial `t^k Q(t)` with `Q(0)` invertible (for instance its characteristic
polynomial, for `M` locally free), then `M` is the direct sum of a part where `u` is nilpotent and a
part where it is bijective. -/
theorem hasDecomposition_of_localization [Module.Finite A M] (s : Finset A)
    (hs : Ideal.span (s : Set A) = ⊤) (u : Module.End A M)
    (h : ∀ r ∈ s, ∃ (k : ℕ) (Q : (Localization.Away r)[X]), IsUnit (Q.coeff 0) ∧
      aeval ((IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
        (LocalizedModule.mkLinearMap (.powers r) M) u).extendScalarsOfIsLocalization (.powers r)
          (Localization.Away r)) (X ^ k * Q) = 0) :
    HasDecomposition u := by
  obtain ⟨n, hn⟩ := exists_sup_range_ker_of_localization s hs u fun r hr ↦ by
    obtain ⟨k, Q, hQ, hk⟩ := h r hr
    let v := IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) M)
      (LocalizedModule.mkLinearMap (.powers r) M) u
    let w : Module.End (Localization.Away r) (LocalizedModule (.powers r) M) :=
      v.extendScalarsOfIsLocalization (.powers r) (Localization.Away r)
    have hw (n : ℕ) (x : LocalizedModule (.powers r) M) : (w ^ n) x = (v ^ n) x := by
      rw [Module.End.pow_apply, Module.End.pow_apply]
      rfl
    have h1 := sup_eq_top_of_aeval_eq_zero w hQ k hk
    refine ⟨k + 1, by omega, eq_top_iff.2 fun x _ ↦ ?_⟩
    obtain ⟨y, ⟨y', rfl⟩, z, hz, rfl⟩ :=
      Submodule.mem_sup.1 (h1 ▸ Submodule.mem_top : x ∈ range (w ^ (k + 1)) ⊔ ker (w ^ (k + 1)))
    refine Submodule.add_mem_sup (LinearMap.mem_range.2 ⟨y', (hw _ _).symm⟩) ?_
    rw [mem_ker, ← hw]
    exact hz
  have htfae := (decomposition_tfae u).out 1 2
  exact htfae.mpr ⟨n, hn⟩

end SGA.SGA3.ExposeXIV
