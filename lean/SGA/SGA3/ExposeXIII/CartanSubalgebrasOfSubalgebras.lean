/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIII.NilSubalgebrasBaseChange
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# SGA 3, Exposé XIII, 4.8: subalgebras which contain a Cartan subalgebra

Let `h` be a Lie subalgebra of a Lie algebra `L` of finite dimension over a field `K`.

* (x) of SGA's proof: for `c ∈ h`, `dim Nil(c, L) = dim Nil(c, h) + dim Nil(ad(c), L / h)`
  (`finrank_nil_eq_add`, from the characteristic polynomial of an endomorphism preserving a
  subspace, `charpoly_eq_mul_of_le_comap`).
* 4.8 a), over an infinite field (`tfae_exists_isCartan_le`): `h` contains a Cartan subalgebra of
  `L`, iff it contains a regular element of `L` and an element `b` with `ad(b)` injective on
  `L / h`, iff it has the rank of `L` and contains a regular element of `L`. The "sufficiently
  general" element is `exists_generic_mem`: three nonzero polynomials on `h` have a common
  non-root.
* 4.8 b): if `h` has the rank of `L`, then `a ∈ h` is regular in `L` iff it is regular in `h` and
  `ad(a)` is injective on `L / h` (`isRegular_iff_of_rank_eq`), and then `Nil(a, h) = Nil(a, L)`
  (`map_nil_eq_of_rank_eq`).
* 4.8 c), over an infinite field: a Cartan subalgebra of `L` contained in `h` is a Cartan
  subalgebra of `h` (`IsCartan.comap_incl`).

`rank_eq_and_exists_isRegular_baseChange_iff`: the conditions of a) are invariant under extension
of the (infinite) field, through (iii).
-/

open Module Module.Basis

namespace SGA.SGA3.ExposeXIII

section Charpoly

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Finite R V]
  [Module.Free R V] (W : Submodule R V) [Module.Free R W] [Module.Finite R W]
  [Module.Free R (V ⧸ W)] [Module.Finite R (V ⧸ W)]

/-- The characteristic polynomial of an endomorphism preserving `W` is the product of those of
its restriction to `W` and of the induced map on `V / W`. -/
theorem charpoly_eq_mul_of_le_comap (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, Matrix.charpoly_fromBlocks_zero₂₁,
      LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

end Charpoly

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (W : Submodule K V)

/-- **XIII 4.8 (x)**: the nilspace of an endomorphism `e` preserving `W` has dimension the sum of
those of the nilspaces of `e` on `W` and on `V / W`. -/
theorem finrank_maxGenEigenspace_zero_eq_add (e : V →ₗ[K] V) (he : W ≤ W.comap e) :
    finrank K (Module.End.maxGenEigenspace e 0) =
      finrank K (Module.End.maxGenEigenspace (e.restrict he) 0) +
        finrank K (Module.End.maxGenEigenspace (W.mapQ W e he) 0) := by
  rw [LinearMap.finrank_maxGenEigenspace_zero_eq, LinearMap.finrank_maxGenEigenspace_zero_eq,
    LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_eq_mul_of_le_comap W e he,
    Polynomial.natTrailingDegree_mul (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero]

/-- `0` is not a root of the characteristic polynomial iff the map is injective. -/
theorem natTrailingDegree_charpoly_eq_zero_iff (f : V →ₗ[K] V) :
    f.charpoly.natTrailingDegree = 0 ↔ Function.Injective f := by
  rw [Polynomial.natTrailingDegree_eq_zero, or_iff_right (LinearMap.charpoly_monic f).ne_zero]
  have hdet := LinearMap.det_eq_sign_charpoly_coeff f
  have hiff : f.charpoly.coeff 0 ≠ 0 ↔ LinearMap.det f ≠ 0 := by
    rw [hdet]
    constructor
    · exact fun h0 ↦ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h0
    · exact fun h0 h1 ↦ h0 (by rw [h1, mul_zero])
  rw [hiff, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.1 h⟩⟩

end Field


section Lie

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  (h : LieSubalgebra K L)

/-- **XIII 4.8 (x)**, for the adjoint action: for `c ∈ h`, the order of `0` as a root of the
characteristic polynomial of `ad c` on `L` is the sum of those on `h` and on `L / h`. -/
theorem natTrailingDegree_charpoly_ad_eq_add (c : h) :
    (LieAlgebra.ad K L c).charpoly.natTrailingDegree =
      (LieAlgebra.ad K h c).charpoly.natTrailingDegree +
        (LieModule.toEnd K h (L ⧸ h.toLieSubmodule) c).charpoly.natTrailingDegree := by
  have he : h.toSubmodule ≤ h.toSubmodule.comap (LieAlgebra.ad K L c) := fun x hx ↦
    h.lie_mem c.2 hx
  have h1 : (LieAlgebra.ad K L c).restrict he = (LieAlgebra.ad K h c : Module.End K h) := by
    ext x
    rfl
  have h2 : h.toSubmodule.mapQ h.toSubmodule (LieAlgebra.ad K L c) he =
      (LieModule.toEnd K h (L ⧸ h.toLieSubmodule) c : Module.End K _) := by
    ext x
    rfl
  rw [charpoly_eq_mul_of_le_comap h.toSubmodule _ he, h1,
    Polynomial.natTrailingDegree_mul (LinearMap.charpoly_monic _).ne_zero
      (LinearMap.charpoly_monic _).ne_zero]
  congr 2

omit [Module.Finite K L] in
/-- `ad(c)` is injective on `L / h` iff the induced endomorphism of the quotient is. -/
theorem adInjective_iff_injective (c : h) :
    AdInjective h (c : L) ↔ Function.Injective (LieModule.toEnd K h (L ⧸ h.toLieSubmodule) c) := by
  constructor
  · intro hc
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' h.toLieSubmodule y
    have h1 : ⁅(c : L), x⁆ ∈ h :=
      (LieSubmodule.Quotient.mk_eq_zero (N := h.toLieSubmodule)).mp hy
    exact (LieSubmodule.Quotient.mk_eq_zero (N := h.toLieSubmodule)).mpr (hc x h1)
  · intro hinj x hx
    have h1 : LieModule.toEnd K h (L ⧸ h.toLieSubmodule) c (LieSubmodule.Quotient.mk x) = 0 :=
      (LieSubmodule.Quotient.mk_eq_zero (N := h.toLieSubmodule)).mpr hx
    exact (LieSubmodule.Quotient.mk_eq_zero (N := h.toLieSubmodule)).mp
      (hinj (h1.trans (map_zero _).symm))

/-- For `c ∈ h`, the dimension of `Nil(c, L)` is that of `Nil(c, h)` plus the order of `0` for
`ad(c)` on `L / h`. -/
theorem finrank_nil_eq_add (c : h) :
    Module.finrank K (nil K (c : L)) = Module.finrank K (nil K c) +
      (LieModule.toEnd K h (L ⧸ h.toLieSubmodule) c).charpoly.natTrailingDegree := by
  rw [nil, nil, LieAlgebra.finrank_engel, LieAlgebra.finrank_engel]
  exact natTrailingDegree_charpoly_ad_eq_add h c

/-- **XIII 4.8 a)**, (iii) ⇒ (ii): if `h` has the rank of `L`, a regular element `c` of `L` in `h`
is such that `ad(c)` is injective on `L / h`. -/
theorem adInjective_of_isRegular_of_rank_eq {c : h} (hreg : LieAlgebra.IsRegular K (c : L))
    (hrank : LieAlgebra.rank K h = LieAlgebra.rank K L) : AdInjective h (c : L) := by
  rw [adInjective_iff_injective, ← natTrailingDegree_charpoly_eq_zero_iff]
  have h1 := natTrailingDegree_charpoly_ad_eq_add h c
  rw [← (LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank K _).1 hreg] at hrank
  have h2 := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad K c
  omega

/-- **XIII 4.8 a)**, (i) ⇒ (ii): if `h` contains `Nil(a, L)`, then `ad(a)` is injective on
`L / h`. -/
theorem adInjective_of_nil_le {a : L} (hle : nil K a ≤ h) :
    AdInjective h a := by
  have ha : a ∈ h := hle ((mem_nil_iff K a a).2 ⟨1, by simp⟩)
  let c : h := ⟨a, ha⟩
  change AdInjective h (c : L)
  rw [adInjective_iff_injective, ← natTrailingDegree_charpoly_eq_zero_iff]
  have h1 := finrank_nil_eq_add h c
  -- `Nil(a, L)` maps into `Nil(c, h)`
  let f : nil K (c : L) →ₗ[K] nil K c :=
    { toFun := fun x ↦ ⟨⟨x, hle x.2⟩, by
        obtain ⟨n, hn⟩ := (mem_nil_iff K (c : L) x).1 x.2
        refine (mem_nil_iff K c _).2 ⟨n, Subtype.ext ?_⟩
        have key : ∀ (m : ℕ) (y : h), (((LieAlgebra.ad K h c) ^ m) y : L) =
            ((LieAlgebra.ad K L (c : L)) ^ m) (y : L) := by
          intro m
          induction m with
          | zero => intro y; rfl
          | succ m ih =>
            intro y
            rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
            rfl
        rw [key]
        exact hn⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (congrArg (fun z : nil K c ↦ ((z : h) : L)) hxy)
  have h2 := LinearMap.finrank_le_finrank_of_injective hf
  omega

omit [Module.Finite K L] in
/-- If `ad(a)` is injective on `L / h`, then `Nil(a, L) ⊆ h`. -/
theorem nil_le_of_adInjective {a : L} (hinj : AdInjective h a) : nil K a ≤ h := by
  intro x hx
  obtain ⟨n, hn⟩ := (mem_nil_iff K a x).mp hx
  clear hx
  revert x
  induction n with
  | zero => exact fun x hn ↦ (show x = 0 from hn) ▸ h.zero_mem
  | succ n ih =>
    intro x hn
    rw [pow_succ, Module.End.mul_apply] at hn
    exact hinj x (ih hn)

/-- **XIII 4.8 b)**: suppose `h` has the rank of `L`. Then an element `a` of `h` is regular in `L`
iff it is regular in `h` and `ad(a)` is injective on `L / h`. -/
theorem isRegular_iff_of_rank_eq (hrank : LieAlgebra.rank K h = LieAlgebra.rank K L) (c : h) :
    LieAlgebra.IsRegular K (c : L) ↔ LieAlgebra.IsRegular K c ∧ AdInjective h (c : L) := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank,
    LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank, adInjective_iff_injective,
    ← natTrailingDegree_charpoly_eq_zero_iff, natTrailingDegree_charpoly_ad_eq_add h c, hrank]
  have := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad K c
  omega

/-- **XIII 4.8 b)**: if `h` has the rank of `L` and `a ∈ h` is regular in `L`, then
`Nil(a, h) = Nil(a, L)` (as subspaces of `L`). -/
theorem map_nil_eq_of_rank_eq (hrank : LieAlgebra.rank K h = LieAlgebra.rank K L) (c : h)
    (hreg : LieAlgebra.IsRegular K (c : L)) :
    (nil K c).map h.incl = nil K (c : L) := by
  have hinj := ((isRegular_iff_of_rank_eq h hrank c).1 hreg).2
  have hle := nil_le_of_adInjective h hinj
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := (mem_nil_iff K c x).1 hx
    refine (mem_nil_iff K (c : L) _).2 ⟨n, ?_⟩
    have key : ∀ (m : ℕ) (y : h), (((LieAlgebra.ad K h c) ^ m) y : L) =
        ((LieAlgebra.ad K L (c : L)) ^ m) (y : L) := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ih =>
        intro y
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
    change ((LieAlgebra.ad K L (c : L)) ^ n) (x : L) = 0
    rw [← key, hn]
    rfl
  · intro x hx
    refine ⟨⟨x, hle hx⟩, ?_, rfl⟩
    obtain ⟨n, hn⟩ := (mem_nil_iff K (c : L) x).1 hx
    refine (mem_nil_iff K c _).2 ⟨n, Subtype.ext ?_⟩
    have key : ∀ (m : ℕ) (y : h), (((LieAlgebra.ad K h c) ^ m) y : L) =
        ((LieAlgebra.ad K L (c : L)) ^ m) (y : L) := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ih =>
        intro y
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
    rw [key]
    exact hn

end Lie

section Generic

variable {K L : Type*} [Field K] [Infinite K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  (h : LieSubalgebra K L)

attribute [local instance 100] LieRing.ofAssociativeRing in
open LinearMap in
/-- XIII 4.8 a), the "sufficiently general" element: if `h` contains a regular element of `L` and an
element `b` with `ad(b)` injective on `L / h`, some element of `h` is regular in `L` and in `h`, and
has `ad` injective on `L / h`. -/
theorem exists_generic_mem {a : L} (ha : a ∈ h) (hreg : LieAlgebra.IsRegular K a) {b : L}
    (hb : b ∈ h) (hinj : AdInjective h b) :
    ∃ c : h, LieAlgebra.IsRegular K (c : L) ∧ LieAlgebra.IsRegular K c ∧ AdInjective h (c : L) := by
  classical
  let d := Module.Free.chooseBasis K h
  let φ₁ : h →ₗ[K] Module.End K L := (LieAlgebra.ad K L).toLinearMap ∘ₗ (h.incl : h →ₗ⁅K⁆ L)
  let φ₂ : h →ₗ[K] Module.End K (L ⧸ h.toLieSubmodule) :=
    (LieModule.toEnd K h (L ⧸ h.toLieSubmodule)).toLinearMap
  let P := (polyCharpoly φ₁ d).coeff (LieAlgebra.rank K L)
  let Q := (polyCharpoly φ₂ d).coeff 0
  let R := (polyCharpoly (LieAlgebra.ad K h).toLinearMap d).coeff (LieAlgebra.rank K h)
  have hP : P ≠ 0 := by
    intro h0
    have h1 : (φ₁ ⟨a, ha⟩).charpoly.coeff (LieAlgebra.rank K L) = 0 := by
      rw [← polyCharpoly_coeff_eval φ₁ d]
      change MvPolynomial.eval _ P = 0
      rw [h0, map_zero]
    exact hreg h1
  have hQ : Q ≠ 0 := by
    intro h0
    have h1 := (adInjective_iff_injective h ⟨b, hb⟩).1 hinj
    rw [← natTrailingDegree_charpoly_eq_zero_iff, Polynomial.natTrailingDegree_eq_zero,
      or_iff_right (LinearMap.charpoly_monic _).ne_zero] at h1
    have h2 : (φ₂ ⟨b, hb⟩).charpoly.coeff 0 = 0 := by
      rw [← polyCharpoly_coeff_eval φ₂ d]
      change MvPolynomial.eval _ Q = 0
      rw [h0, map_zero]
    exact h1 h2
  have hR : R ≠ 0 := LieAlgebra.polyCharpoly_coeff_rank_ne_zero K h d
  obtain ⟨t, ht⟩ : ∃ t : _ → K, MvPolynomial.eval t (P * Q * R) ≠ 0 := by
    by_contra! H
    exact mul_ne_zero (mul_ne_zero hP hQ) hR (MvPolynomial.funext fun t ↦ by simpa using H t)
  let c : h := d.equivFun.symm t
  have hc : (d.repr c : _ → K) = t := by
    ext i
    simp [c, Finsupp.single_apply]
  rw [map_mul, map_mul] at ht
  have e₁ := polyCharpoly_coeff_eval φ₁ d c (LieAlgebra.rank K L)
  have e₂ := polyCharpoly_coeff_eval φ₂ d c 0
  have e₃ := polyCharpoly_coeff_eval (LieAlgebra.ad K h).toLinearMap d c (LieAlgebra.rank K h)
  rw [hc] at e₁ e₂ e₃
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [LieAlgebra.isRegular_def]
    change (φ₁ c).charpoly.coeff _ ≠ 0
    rw [← e₁]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul ht)
  · rw [LieAlgebra.isRegular_def]
    change ((LieAlgebra.ad K h).toLinearMap c).charpoly.coeff _ ≠ 0
    rw [← e₃]
    exact right_ne_zero_of_mul ht
  · rw [adInjective_iff_injective, ← natTrailingDegree_charpoly_eq_zero_iff,
      Polynomial.natTrailingDegree_eq_zero]
    right
    change (φ₂ c).charpoly.coeff 0 ≠ 0
    rw [← e₂]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul ht)

/-- **XIII 4.8 a)**, over an infinite field: for a Lie subalgebra `h` of `L`, the following are
equivalent: (i) `h` contains a Cartan subalgebra of `L`; (ii) `h` contains a regular element of `L`,
and an element `b` with `ad(b)` injective on `L / h`; (iii) `h` has the rank of `L`, and contains a
regular element of `L`. -/
theorem tfae_exists_isCartan_le :
    List.TFAE [∃ D : LieSubalgebra K L, IsCartan D ∧ D ≤ h,
      (∃ a ∈ h, LieAlgebra.IsRegular K a) ∧ ∃ b ∈ h, AdInjective h b,
      LieAlgebra.rank K h = LieAlgebra.rank K L ∧ ∃ a ∈ h, LieAlgebra.IsRegular K a] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, ⟨a, ha, rfl⟩, hle⟩
    have hah : a ∈ h := hle ((mem_nil_iff K a a).2 ⟨1, by simp⟩)
    exact ⟨⟨a, hah, ha⟩, a, hah, adInjective_of_nil_le h hle⟩
  tfae_have 2 → 3 := by
    rintro ⟨⟨a, ha, hreg⟩, b, hb, hinj⟩
    obtain ⟨c, hcL, hch, hcinj⟩ := exists_generic_mem h ha hreg hb hinj
    refine ⟨?_, c, c.2, hcL⟩
    have h1 := finrank_nil_eq_add h c
    rw [(isRegular_iff_finrank_nil _).1 hcL, (isRegular_iff_finrank_nil _).1 hch] at h1
    rw [adInjective_iff_injective, ← natTrailingDegree_charpoly_eq_zero_iff] at hcinj
    omega
  tfae_have 3 → 1 := by
    rintro ⟨hrank, a, ha, hreg⟩
    have hinj := adInjective_of_isRegular_of_rank_eq h (c := ⟨a, ha⟩) hreg hrank
    exact ⟨nil K a, ⟨a, hreg, rfl⟩, nil_le_of_adInjective h hinj⟩
  tfae_finish

/-- **XIII 4.8 c)**, over an infinite field: a Cartan subalgebra `D` of `L` contained in `h` is a
Cartan subalgebra of `h`. -/
theorem IsCartan.comap_incl {D : LieSubalgebra K L} (hD : IsCartan D) (hle : D ≤ h) :
    IsCartan (D.comap h.incl) := by
  obtain ⟨a, hreg, rfl⟩ := hD
  have hah : a ∈ h := hle ((mem_nil_iff K a a).2 ⟨1, by simp⟩)
  have h13 := (tfae_exists_isCartan_le h).out 1 3
  have hrank := (h13.1 ⟨nil K a, ⟨a, hreg, rfl⟩, hle⟩).1
  let c : h := ⟨a, hah⟩
  have hc := ((isRegular_iff_of_rank_eq h hrank c).1 hreg).1
  refine ⟨c, hc, ?_⟩
  have hmap := map_nil_eq_of_rank_eq h hrank c hreg
  ext x
  change (x : L) ∈ nil K a ↔ x ∈ nil K c
  rw [← hmap]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [show y = x from Subtype.ext hyx] at hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

end Generic

section BaseChange

open TensorProduct

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  (K' : Type*) [Field K'] [Algebra K K']

/-- **XIII 4.8 a)**, the last sentence: condition (iii) (`h` has the nilpotent rank of `L` and
contains a regular element of `L`) does not change under an extension `K'` of an infinite field
`K`: `K' ⊗ h` has the nilpotent rank of `K' ⊗ L` and contains a regular element of it. By the
equivalence of (i)–(iii) (`tfae_exists_isCartan_le`), so do the other two. -/
theorem rank_eq_and_exists_isRegular_baseChange_iff [Infinite K] (h : LieSubalgebra K L) :
    (LieAlgebra.rank K h = LieAlgebra.rank K L ∧ ∃ a ∈ h, LieAlgebra.IsRegular K a) ↔
      (LieAlgebra.rank K' (K' ⊗[K] h) = LieAlgebra.rank K' (K' ⊗[K] L) ∧
        ∃ a' ∈ h.toSubmodule.baseChange K', LieAlgebra.IsRegular K' a') := by
  rw [rank_baseChange, rank_baseChange]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha, hreg⟩ ↦ ⟨(1 : K') ⊗ₜ[K] a,
    Submodule.tmul_mem_baseChange_of_mem _ ha, isRegular_baseChange K' hreg⟩,
    fun ⟨a', ha', hreg⟩ ↦ exists_isRegular_of_baseChange K' h.toSubmodule hreg ha'⟩

end BaseChange

end SGA.SGA3.ExposeXIII
