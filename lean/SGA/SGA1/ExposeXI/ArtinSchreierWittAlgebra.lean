/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
import SGA.SGA1.ExposeXI.ArtinSchreier

/-!
# SGA 1, XI.6.11: Witt vectors in characteristic `p`

Let `p` be a prime and `R` a ring with `p R = 0`. The Frobenius `F` of the ring `W_n(R)` of Witt
vectors of length `n` raises every coefficient to the power `p`; let `℘ = id - F`.

* `exists_faithfullyFlat_sub_frobenius_eq`: for every `x ∈ W_n(R)` there is a faithfully flat ring
  map `R → R'` such that `x` is of the form `v - F v` in `W_n(R')`.
* `wittFrob_eq_self_iff_mem_range`: if `R` is a domain, the kernel of `℘` on `W_n(R)` is
  `W_n(𝔽_p) ≅ ℤ/pⁿ` (`zmodPowHom`).
-/

universe u

namespace SGA.SGA1.ExposeXI

namespace ArtinSchreierWitt

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

section Map

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The map of Witt vectors of length `n` induced by a ring map. -/
noncomputable def wittMap (f : R →+* S) : TruncatedWittVector p n R →+* TruncatedWittVector p n S :=
  have key (x : WittVector p R) :
      TruncatedWittVector.mk p (fun i ↦ f ((WittVector.truncate n x).coeff i)) =
        WittVector.truncate n (WittVector.map f x) := by
    ext i
    rw [TruncatedWittVector.coeff_mk, WittVector.coeff_truncate, WittVector.coeff_truncate,
      WittVector.map_coeff]
  { toFun x := TruncatedWittVector.mk p fun i ↦ f (x.coeff i)
    map_one' := by
      rw [← map_one (WittVector.truncate n), key, map_one, map_one]
    map_zero' := by
      rw [← map_zero (WittVector.truncate n), key, map_zero, map_zero]
    map_add' x y := by
      obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
      obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R y
      rw [← map_add, key, key, key, map_add, map_add]
    map_mul' x y := by
      obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
      obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R y
      rw [← map_mul, key, key, key, map_mul, map_mul] }

@[simp]
lemma coeff_wittMap (f : R →+* S) (x : TruncatedWittVector p n R) (i : Fin n) :
    (wittMap f x).coeff i = f (x.coeff i) :=
  TruncatedWittVector.coeff_mk _ _

lemma wittMap_truncate (f : R →+* S) (x : WittVector p R) :
    wittMap f (WittVector.truncate n x) = WittVector.truncate n (WittVector.map f x) := by
  ext i
  rw [coeff_wittMap, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]

lemma wittMap_comp (f : R →+* S) (g : S →+* T) (x : TruncatedWittVector p n R) :
    wittMap (g.comp f) x = wittMap g (wittMap f x) := by
  ext i
  simp

lemma wittMap_id (x : TruncatedWittVector p n R) : wittMap (RingHom.id R) x = x := by
  ext i
  simp

lemma wittMap_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (wittMap (p := p) (n := n) f) := fun x y h ↦ by
  ext i
  apply hf
  rw [← coeff_wittMap, ← coeff_wittMap, h]

/-- The `p`-th power map of a ring where `p = 0`. -/
def powHom (hR : (p : R) = 0) : R →+* R where
  toFun a := a ^ p
  map_one' := one_pow p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' := ArtinSchreier.add_pow_of_natCast_eq_zero hp.out hR
  map_mul' a b := mul_pow a b p

@[simp]
lemma powHom_apply (hR : (p : R) = 0) (a : R) : powHom hR a = a ^ p := rfl

lemma comp_powHom (hR : (p : R) = 0) (hS : (p : S) = 0) (f : R →+* S) :
    f.comp (powHom hR) = (powHom hS).comp f :=
  RingHom.ext fun a ↦ map_pow f a p

/-- The Frobenius of `W_n(R)`, for a ring `R` where `p = 0`. -/
noncomputable def wittFrob (hR : (p : R) = 0) :
    TruncatedWittVector p n R →+* TruncatedWittVector p n R :=
  wittMap (powHom hR)

lemma wittMap_wittFrob (hR : (p : R) = 0) (hS : (p : S) = 0) (f : R →+* S)
    (x : TruncatedWittVector p n R) : wittMap f (wittFrob hR x) = wittFrob hS (wittMap f x) := by
  rw [wittFrob, wittFrob, ← wittMap_comp, ← wittMap_comp, comp_powHom hR hS]

/-- A Witt vector is fixed by the Frobenius if and only if its coefficients are equal to their
`p`-th powers. -/
lemma wittFrob_eq_self_iff (hR : (p : R) = 0) (x : TruncatedWittVector p n R) :
    wittFrob hR x = x ↔ ∀ i, x.coeff i ^ p = x.coeff i := by
  rw [TruncatedWittVector.ext_iff]
  exact forall_congr' fun i ↦ by rw [wittFrob, coeff_wittMap, powHom_apply]

end Map

section Surjective

private lemma truncate_eq_iff {R : Type*} [CommRing R] (x y : WittVector p R) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [TruncatedWittVector.ext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · simpa using h ⟨i, hi⟩
  · simpa using h i i.2

private lemma truncate_verschiebung {R : Type*} [CommRing R] {x y : WittVector p R}
    (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate (n + 1) (WittVector.verschiebung x) =
      WittVector.truncate (n + 1) (WittVector.verschiebung y) := by
  rw [truncate_eq_iff] at h ⊢
  rintro (_ | i) hi
  · simp
  · rw [WittVector.verschiebung_coeff_succ, WittVector.verschiebung_coeff_succ]
    exact h i (by omega)

/-- For Witt vectors `x` of infinite length: the equation `v - F v = x` can be solved up to the
order `n` after a faithfully flat extension. -/
private lemma exists_truncate_eq (n : ℕ) : ∀ (R : Type u) [CommRing R] (_ : (p : R) = 0)
    (x : WittVector p R), ∃ (R' : Type u) (_ : CommRing R') (hR' : (p : R') = 0) (f : R →+* R')
      (v : WittVector p R'), f.FaithfullyFlat ∧
        WittVector.truncate n (v - WittVector.map (powHom hR') v) =
          WittVector.truncate n (WittVector.map f x) := by
  induction n with
  | zero =>
    intro R _ hR x
    refine ⟨R, inferInstance, hR, RingHom.id R, 0, ?_, ?_⟩
    · exact RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat R R)
    · rw [truncate_eq_iff]
      intro i hi
      omega
  | succ n ih =>
    intro R _ hR x
    let R₁ := ArtinSchreierAlgebra R p (x.coeff 0)
    have hR₁ : (p : R₁) = 0 := ArtinSchreier.natCast_eq_zero (A := R) hR
    let ι : R →+* R₁ := algebraMap R R₁
    have hι : ι.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
    let r : R₁ := AdjoinRoot.root _
    have hr : r - r ^ p = ι (x.coeff 0) := by
      rw [show r ^ p = _ from ArtinSchreier.root_pow p (x.coeff 0), sub_sub_cancel]
    let τ (s : R₁) : WittVector p R₁ := WittVector.teichmuller p s
    have hτ : WittVector.map (powHom hR₁) (τ r) = τ (r ^ p) := WittVector.map_teichmuller p _ _
    let y : WittVector p R₁ := WittVector.map ι x - (τ r - WittVector.map (powHom hR₁) (τ r))
    have hy : y.coeff 0 = 0 := by
      change WittVector.constantCoeff y = 0
      rw [map_sub, map_sub, hτ]
      change (WittVector.map ι x).coeff 0 - ((τ r).coeff 0 - (τ (r ^ p)).coeff 0) = 0
      rw [WittVector.map_coeff, WittVector.teichmuller_coeff_zero,
        WittVector.teichmuller_coeff_zero, hr, sub_self]
    let z : WittVector p R₁ := WittVector.mk p fun k ↦ y.coeff (k + 1)
    have hz : WittVector.verschiebung z = y := by
      ext k
      cases k with
      | zero => rw [WittVector.verschiebung_coeff_zero, hy]
      | succ k => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
    obtain ⟨R', _, hR', f, v, hf, hv⟩ := ih R₁ hR₁ z
    refine ⟨R', inferInstance, hR', f.comp ι, WittVector.map f (τ r) + WittVector.verschiebung v,
      RingHom.FaithfullyFlat.stableUnderComposition _ _ hι hf, ?_⟩
    have h₁ : WittVector.map f (τ r) + WittVector.verschiebung v -
        WittVector.map (powHom hR') (WittVector.map f (τ r) + WittVector.verschiebung v) =
        WittVector.map f (τ r - WittVector.map (powHom hR₁) (τ r)) +
          WittVector.verschiebung (v - WittVector.map (powHom hR') v) := by
      have h₂ : WittVector.map (powHom hR') (WittVector.map f (τ r)) =
          WittVector.map f (WittVector.map (powHom hR₁) (τ r)) := by
        ext k
        simp only [WittVector.map_coeff, powHom_apply, map_pow]
      rw [map_add, h₂, WittVector.map_verschiebung, map_sub, map_sub]
      abel
    rw [h₁, map_add, truncate_verschiebung hv, ← map_add, ← WittVector.map_verschiebung, hz,
      ← map_add]
    congr 1
    rw [add_sub_cancel]
    ext k
    simp only [WittVector.map_coeff, RingHom.comp_apply]

/-- XI.6.11: every Witt vector `x ∈ W_n(R)` is of the form `v - F v` after a faithfully flat
extension of `R`. -/
theorem exists_faithfullyFlat_sub_frobenius_eq {R : Type u} [CommRing R] (hR : (p : R) = 0)
    (x : TruncatedWittVector p n R) :
    ∃ (R' : Type u) (_ : CommRing R') (hR' : (p : R') = 0) (f : R →+* R')
      (v : TruncatedWittVector p n R'), f.FaithfullyFlat ∧ v - wittFrob hR' v = wittMap f x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨R', _, hR', f, v, hf, hv⟩ := exists_truncate_eq n R hR x
  refine ⟨R', inferInstance, hR', f, WittVector.truncate n v, hf, ?_⟩
  rw [wittFrob, wittMap_truncate, wittMap_truncate, ← map_sub, hv]

end Surjective

section Kernel

variable (n) (R : Type*) [CommRing R] [CharP R p]

/-- XI.6.11: the map `ℤ/pⁿ ≅ W_n(𝔽_p) → W_n(R)`, for a ring `R` of characteristic `p`. -/
noncomputable def zmodPowHom : ZMod (p ^ n) →+* TruncatedWittVector p n R :=
  (wittMap (ZMod.castHom (dvd_refl p) R)).comp (TruncatedWittVector.zmodEquivTrunc p n).toRingHom

lemma coeff_zmodPowHom (k : ZMod (p ^ n)) (i : Fin n) :
    (zmodPowHom n R k).coeff i = ZMod.castHom (dvd_refl p) R
      ((TruncatedWittVector.zmodEquivTrunc p n k).coeff i) := by
  rw [zmodPowHom, RingHom.comp_apply, coeff_wittMap]
  rfl

lemma zmodPowHom_injective : Function.Injective (zmodPowHom (p := p) n R) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  exact (wittMap_injective (ZMod.castHom_injective R)).comp
    (TruncatedWittVector.zmodEquivTrunc p n).injective

/-- XI.6.11: if `R` is a domain of characteristic `p`, the Witt vectors `x ∈ W_n(R)` with `F x = x`
are those of `W_n(𝔽_p) ≅ ℤ/pⁿ`. -/
theorem wittFrob_eq_self_iff_mem_range [IsDomain R] (x : TruncatedWittVector p n R) :
    wittFrob (CharP.cast_eq_zero R p) x = x ↔ x ∈ Set.range (zmodPowHom (p := p) n R) := by
  rw [wittFrob_eq_self_iff]
  constructor
  · intro h
    have (i : Fin n) : ∃ k : ZMod p, ZMod.castHom (dvd_refl p) R k = x.coeff i := by
      have h₁ : Polynomial.eval (x.coeff i)
          (∏ k : ZMod p, (Polynomial.X - Polynomial.C (ZMod.castHom (dvd_refl p) R k))) = 0 := by
        rw [← ArtinSchreier.X_pow_sub_X_eq_prod]
        simp [h i]
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h₁
      obtain ⟨k, -, hk⟩ := h₁
      refine ⟨k, ?_⟩
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
      exact hk.symm
    choose k hk using this
    refine ⟨(TruncatedWittVector.zmodEquivTrunc p n).symm (TruncatedWittVector.mk p k), ?_⟩
    ext i
    rw [coeff_zmodPowHom, RingEquiv.apply_symm_apply, TruncatedWittVector.coeff_mk, hk]
  · rintro ⟨k, rfl⟩ i
    rw [coeff_zmodPowHom, ← map_pow, ZMod.pow_card]

end Kernel

end ArtinSchreierWitt

end SGA.SGA1.ExposeXI
