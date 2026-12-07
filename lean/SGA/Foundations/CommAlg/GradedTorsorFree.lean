/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import SGA.Foundations.CommAlg.GradedTorsor

/-!
# Free actions of a diagonalizable group on an affine scheme

Let `R` be a commutative ring and `A = ⨁ Aₘ` an `R`-algebra graded by a commutative group `ι`. The
diagonalizable group `D(ι)` acts on the spectrum `P` of `A`: for a ring `T`, the character
`χ : ι → Tˣ` sends the point `x : A → T` to the point `x χ`, with `(x χ)(a) = x(a) χ(m)` for
`a ∈ Aₘ`.

* `GradedTorsor.IsFreeAction`: `D(ι)(T)` acts freely on `P(T)`, for every `R`-algebra `T`.
* `GradedTorsor.isFreeAction_iff`: the action is free iff `1 ∈ Aₘ A₋ₘ` for every `m`
  (SGA 3 VIII 5.1).
* `GradedTorsor.unitSubgroup`: the `m` with `1 ∈ Aₘ A₋ₘ` form a subgroup. So it is enough to check
  this condition for generators of `ι` (SGA 3 VIII 4.6, 4.7).
* `GradedTorsor.isFreeAction_iff_torsor`: if `R = A₀`, the action is free iff `P` is a torsor under
  `D(ι)` over `R`.
* `GradedTorsor.zeroGrading`: the grading of `A` as an algebra over `A₀`. For a free action, `P` is
  a torsor over the spectrum of `A₀` (`IsFreeAction.isUnitGraded_zeroGrading`).
* `GradedTorsor.IsFreeAction.surjective_torsorMap`: for a free action, the graph
  `P × D(ι) ⟶ P × P` is a closed immersion (SGA 3 VIII 5.5).

The proof of SGA 3 VIII 5.1 is simplified. If `1 ∉ Aₘ A₋ₘ`, choose a maximal ideal `𝔪` of `A₀` which
contains `Aₘ A₋ₘ`. The `a ∈ A` such that `(a b)₀ ∈ 𝔪` for all `b` form an ideal `𝔫`. The subgroup
`D(ι / N)` acts trivially on the closed subset of `P` defined by `𝔫`, where `N` is the set of `n`
with `Aₙ A₋ₙ ⊄ 𝔪`, and `m` is not in `N`.

## References

* SGA 3, Exposé VIII, 4.6, 4.7, 5.1, 5.5.
-/

universe w v u

open TensorProduct DirectSum

namespace GradedTorsor

variable {R : Type w} {A : Type u} {ι : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [DecidableEq ι] [AddCommGroup ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- The action of `D(ι)` on the spectrum of the graded algebra `A` is free: for every `R`-algebra
`T`, the group of characters `ι → Tˣ` acts freely on the set of points `A → T`. -/
def IsFreeAction : Prop :=
  ∀ (T : Type (max u v)) [CommRing T] [Algebra R T] (x : A →ₐ[R] T) (χ : Multiplicative ι →* T),
    (∀ (n : ι), ∀ a ∈ 𝒜 n, x a * χ (.ofAdd n) = x a) → χ = 1

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
variable {𝒜} in
lemma one_mem_mul_add [SetLike.GradedMonoid 𝒜] {m n : ι} (hm : (1 : A) ∈ 𝒜 m * 𝒜 (-m))
    (hn : (1 : A) ∈ 𝒜 n * 𝒜 (-n)) : (1 : A) ∈ 𝒜 (m + n) * 𝒜 (-(m + n)) := by
  have h (i j : ι) : 𝒜 i * 𝒜 j ≤ 𝒜 (i + j) :=
    Submodule.mul_le.mpr fun a ha b hb ↦ SetLike.mul_mem_graded ha hb
  have h1 := Submodule.mul_mem_mul hm hn
  rw [one_mul, mul_mul_mul_comm, neg_add] at *
  exact mul_le_mul' (h m n) (h (-m) (-n)) h1

/-- The set of the `m` with `1 ∈ Aₘ A₋ₘ` is a subgroup (SGA 3 VIII 5.1, end of the proof). -/
def unitSubgroup : AddSubgroup ι where
  carrier := {m | (1 : A) ∈ 𝒜 m * 𝒜 (-m)}
  zero_mem' := by
    change (1 : A) ∈ 𝒜 0 * 𝒜 (-0)
    rw [neg_zero, ← mul_one (1 : A)]
    exact Submodule.mul_mem_mul SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem
  add_mem' := one_mem_mul_add
  neg_mem' {m} hm := by
    change (1 : A) ∈ 𝒜 (-m) * 𝒜 (- -m)
    rw [neg_neg, mul_comm]
    exact hm

lemma mem_unitSubgroup {m : ι} : m ∈ unitSubgroup 𝒜 ↔ (1 : A) ∈ 𝒜 m * 𝒜 (-m) := Iff.rfl

/-- The condition of SGA 3 VIII 4.6 can be checked on a system of generators of `ι`. -/
theorem isUnitGraded_of_closure {s : Set ι} (hs : AddSubgroup.closure s = ⊤)
    (h₁ : Function.Injective (algebraMap R A))
    (h₂ : ∀ z ∈ 𝒜 0, ∃ r : R, algebraMap R A r = z)
    (h₃ : ∀ m ∈ s, (1 : A) ∈ 𝒜 m * 𝒜 (-m)) : IsUnitGraded 𝒜 where
  algebraMap_injective := h₁
  exists_algebraMap_eq hz := h₂ _ hz
  one_mem m := by
    have : AddSubgroup.closure s ≤ unitSubgroup 𝒜 := (AddSubgroup.closure_le _).mpr h₃
    rw [hs] at this
    exact this (AddSubgroup.mem_top m)

variable {𝒜}

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
/-- If `1 ∈ Aₘ A₋ₘ` for every `m`, the action of `D(ι)` is free. -/
theorem isFreeAction_of_one_mem (h : ∀ m, (1 : A) ∈ 𝒜 m * 𝒜 (-m)) : IsFreeAction 𝒜 := by
  intro T _ _ x χ hχ
  refine MonoidHom.ext fun m ↦ ?_
  obtain ⟨s, f, g, hfg⟩ := mem_mul_iff_exists (h m.toAdd)
  have e : x 1 * χ m = x 1 := by
    rw [← hfg, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, mul_right_comm]
    congr 1
    exact hχ m.toAdd (f i) (f i).2
  rwa [map_one, one_mul] at e

/-- The part of degree `0` of `a b`, for `a` of degree `n`, is `a b₋ₙ`. -/
lemma decompose_mul_zero {n : ι} {a : A} (ha : a ∈ 𝒜 n) (b : A) :
    (decompose 𝒜 (a * b) 0 : A) = a * decompose 𝒜 b (-n) := by
  have := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (b := b) (j := -n) ha
  rwa [add_neg_cancel] at this

/-- If the action of `D(ι)` is free, then `1 ∈ Aₘ A₋ₘ` for every `m` (SGA 3 VIII 5.1). -/
theorem IsFreeAction.one_mem (h : IsFreeAction 𝒜) (m : ι) : (1 : A) ∈ 𝒜 m * 𝒜 (-m) := by
  classical
  by_contra hm
  -- a maximal ideal `𝔪` of `A₀` which contains `Aₘ A₋ₘ`
  let A₀ : Subring A := SetLike.GradeZero.subring 𝒜
  have hmem {a : A} : a ∈ A₀ ↔ a ∈ 𝒜 0 := Iff.rfl
  have hJ (n : ι) {a b : A} (ha : a ∈ 𝒜 n) (hb : b ∈ 𝒜 (-n)) : a * b ∈ 𝒜 0 := by
    have := SetLike.mul_mem_graded ha hb
    rwa [add_neg_cancel] at this
  let J : Ideal A₀ :=
    { carrier := {z | (z : A) ∈ 𝒜 m * 𝒜 (-m)}
      zero_mem' := (𝒜 m * 𝒜 (-m)).zero_mem
      add_mem' := fun hx hy ↦ (𝒜 m * 𝒜 (-m)).add_mem hx hy
      smul_mem' := fun c z hz ↦ by
        change (c : A) * z ∈ 𝒜 m * 𝒜 (-m)
        have hz' : (z : A) ∈ 𝒜 m * 𝒜 (-m) := hz
        refine Submodule.mul_induction_on (C := fun z ↦ (c : A) * z ∈ 𝒜 m * 𝒜 (-m)) hz'
          (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
        · rw [← mul_assoc]
          refine Submodule.mul_mem_mul ?_ hb
          have := SetLike.mul_mem_graded (hmem.mp c.2) ha
          rwa [zero_add] at this
        · rw [mul_add]
          exact add_mem hx hy }
  have hJtop : J ≠ ⊤ := fun e ↦ hm (show ((1 : A₀) : A) ∈ 𝒜 m * 𝒜 (-m) from
    (Ideal.eq_top_iff_one J).mp e)
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hJtop
  -- the ideal `𝔫`
  let 𝔫 : Ideal A :=
    { carrier := {a | ∀ b, (⟨(decompose 𝒜 (a * b) 0 : A), SetLike.coe_mem _⟩ : A₀) ∈ 𝔪}
      zero_mem' := fun b ↦ by
        simp only [zero_mul, decompose_zero]
        exact zero_mem 𝔪
      add_mem' := fun {a a'} ha ha' b ↦ by
        simp only [add_mul, decompose_add]
        exact add_mem (ha b) (ha' b)
      smul_mem' := fun c a ha b ↦ by
        simp only [smul_eq_mul, mul_comm c a, mul_assoc]
        exact ha _ }
  have h1 : (1 : A) ∉ 𝔫 := by
    intro h1
    have := h1 1
    simp only [mul_one, decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))] at this
    exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have : Nontrivial (A ⧸ 𝔫) := Ideal.Quotient.nontrivial_iff.mpr
    (fun e ↦ h1 ((Ideal.eq_top_iff_one _).mp e))
  -- the subgroup `N`
  let N : AddSubgroup ι :=
    { carrier := {n | ∃ a ∈ 𝒜 n, ∃ b ∈ 𝒜 (-n), ∃ hab : a * b ∈ 𝒜 0, (⟨a * b, hab⟩ : A₀) ∉ 𝔪}
      zero_mem' := by
        refine ⟨1, SetLike.GradedOne.one_mem, 1, ?_, ?_, ?_⟩
        · rw [neg_zero]
          exact SetLike.GradedOne.one_mem
        · rw [mul_one]
          exact SetLike.GradedOne.one_mem
        · simp only [mul_one]
          exact fun e ↦ h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr e)
      add_mem' := by
        rintro n n' ⟨a, ha, b, hb, hab, h1⟩ ⟨a', ha', b', hb', hab', h1'⟩
        have hb'' : b * b' ∈ 𝒜 (-(n + n')) := by
          rw [neg_add]
          exact SetLike.mul_mem_graded hb hb'
        refine ⟨a * a', SetLike.mul_mem_graded ha ha', b * b', hb'', hJ _
          (SetLike.mul_mem_graded ha ha') hb'', fun e ↦ ?_⟩
        refine (h𝔪.isPrime.mem_or_mem (x := ⟨a * b, hab⟩) (y := ⟨a' * b', hab'⟩) ?_).elim h1 h1'
        convert e using 1
        exact Subtype.ext (mul_mul_mul_comm a b a' b')
      neg_mem' := by
        rintro n ⟨a, ha, b, hb, hab, h1⟩
        refine ⟨b, hb, a, by rwa [neg_neg], by rwa [mul_comm], fun e ↦ h1 ?_⟩
        convert e using 1
        exact Subtype.ext (mul_comm a b) }
  have hmN : m ∉ N := by
    rintro ⟨a, ha, b, hb, hab, h1⟩
    exact h1 (hJ𝔪 (show a * b ∈ 𝒜 m * 𝒜 (-m) from Submodule.mul_mem_mul ha hb))
  have hN {n : ι} (hn : n ∉ N) {a : A} (ha : a ∈ 𝒜 n) : a ∈ 𝔫 := by
    intro b
    by_contra hb
    refine hn ⟨a, ha, decompose 𝒜 b (-n), SetLike.coe_mem _, hJ n ha (SetLike.coe_mem _), fun e ↦
      hb ?_⟩
    convert e using 1
    exact Subtype.ext (decompose_mul_zero ha b)
  -- the point and the character
  let T := MonoidAlgebra (A ⧸ 𝔫) (Multiplicative (ι ⧸ N))
  let x : A →ₐ[R] T := (Algebra.ofId (A ⧸ 𝔫) T).restrictScalars R |>.comp (Ideal.Quotient.mkₐ R 𝔫)
  let χ : Multiplicative ι →* T := (MonoidAlgebra.of (A ⧸ 𝔫) (Multiplicative (ι ⧸ N))).comp
    (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' N))
  have hχ := h T x χ fun n a ha ↦ by
    by_cases hn : n ∈ N
    · have : χ (.ofAdd n) = 1 := by
        have e : (QuotientAddGroup.mk n : ι ⧸ N) = 0 := (QuotientAddGroup.eq_zero_iff n).mpr hn
        change MonoidAlgebra.of (A ⧸ 𝔫) (Multiplicative (ι ⧸ N))
          (.ofAdd (QuotientAddGroup.mk n)) = 1
        rw [e, ofAdd_zero, map_one]
      rw [this, mul_one]
    · have : x a = 0 := by
        change algebraMap (A ⧸ 𝔫) T (Ideal.Quotient.mk 𝔫 a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hN hn ha), map_zero]
      rw [this, zero_mul]
  have e : MonoidAlgebra.of (A ⧸ 𝔫) (Multiplicative (ι ⧸ N)) (.ofAdd (QuotientAddGroup.mk m)) =
      MonoidAlgebra.of (A ⧸ 𝔫) (Multiplicative (ι ⧸ N)) 1 :=
    (DFunLike.congr_fun hχ (.ofAdd m)).trans (map_one _).symm
  have e' : (Multiplicative.ofAdd (QuotientAddGroup.mk m : ι ⧸ N)) = 1 :=
    MonoidAlgebra.of_injective e
  exact hmN ((QuotientAddGroup.eq_zero_iff m).mp (ofAdd_eq_one.mp e'))

/-- The action of `D(ι)` on the spectrum of `A` is free iff `1 ∈ Aₘ A₋ₘ` for every `m`
(SGA 3 VIII 5.1). -/
theorem isFreeAction_iff : IsFreeAction 𝒜 ↔ ∀ m, (1 : A) ∈ 𝒜 m * 𝒜 (-m) :=
  ⟨fun h ↦ h.one_mem, isFreeAction_of_one_mem⟩

/-- If `R = A₀`, the action of `D(ι)` on the spectrum of `A` is free iff this spectrum is a torsor
over the spectrum of `R` (SGA 3 VIII 5.1). -/
theorem isFreeAction_iff_torsor (h₁ : Function.Injective (algebraMap R A))
    (h₂ : ∀ z ∈ 𝒜 0, ∃ r : R, algebraMap R A r = z) : IsFreeAction 𝒜 ↔
      Module.FaithfullyFlat R A ∧ Function.Bijective (torsorMap 𝒜) := by
  rw [← isUnitGraded_iff_torsor]
  exact ⟨fun h ↦ ⟨h₁, fun hz ↦ h₂ _ hz, h.one_mem⟩, fun h ↦ isFreeAction_of_one_mem h.one_mem⟩

/-- For a free action of `D(ι)` on `P`, the map `A ⊗ A → A ⊗ R[ι]` is surjective: the graph
`P × D(ι) ⟶ P × P` is a closed immersion (SGA 3 VIII 5.5). -/
theorem IsFreeAction.surjective_torsorMap (h : IsFreeAction 𝒜) :
    Function.Surjective (torsorMap 𝒜) := by
  intro t
  induction t using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single n a =>
    obtain ⟨s, f, g, hfg⟩ := mem_mul_iff_exists (h.one_mem (-n))
    have hg (i : ℕ) : (g i : A) ∈ 𝒜 n := by simpa using (g i).2
    refine ⟨∑ i ∈ s, (a * f i) ⊗ₜ[R] (g i : A), ?_⟩
    rw [map_sum]
    simp only [torsorMap_tmul_of_mem _ (hg _), mul_assoc]
    rw [← Finsupp.single_finsetSum, ← Finset.mul_sum, hfg, mul_one]

section ZeroGrading

variable (𝒜)

/-- The grading of `A` as an algebra over its part `A₀` of degree `0`. -/
def zeroGrading (n : ι) : Submodule (SetLike.GradeZero.subalgebra 𝒜) A where
  carrier := 𝒜 n
  zero_mem' := (𝒜 n).zero_mem
  add_mem' := (𝒜 n).add_mem
  smul_mem' c a ha := by
    have := SetLike.mul_mem_graded (show (c : A) ∈ 𝒜 0 from c.2) (show a ∈ 𝒜 n from ha)
    rwa [zero_add] at this

variable {𝒜} in
lemma mem_zeroGrading {n : ι} {a : A} :
    a ∈ zeroGrading 𝒜 n ↔ a ∈ 𝒜 n := Iff.rfl

instance : SetLike.GradedMonoid (zeroGrading 𝒜) where
  one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := 𝒜) hx hy

instance : DirectSum.Decomposition (zeroGrading 𝒜) :=
  .ofAddHom (zeroGrading 𝒜)
    ((DirectSum.map fun n ↦ (⟨⟨fun a : 𝒜 n ↦ (⟨a.1, a.2⟩ : zeroGrading 𝒜 n), rfl⟩, fun _ _ ↦ rfl⟩ :
      𝒜 n →+ zeroGrading 𝒜 n)).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom)
    (by
      refine AddMonoidHom.ext fun a ↦ ?_
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | @homogeneous n a =>
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, decomposeAddEquiv_apply,
          decompose_coe, DirectSum.map_of, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        rfl)
    (by
      refine DirectSum.addHom_ext' fun n ↦ AddMonoidHom.ext fun a ↦ ?_
      have ha : (a : A) ∈ 𝒜 n := a.2
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, decomposeAddEquiv_apply,
        DirectSum.coeAddMonoidHom_of, decompose_of_mem 𝒜 ha, DirectSum.map_of,
        AddMonoidHom.id_apply]
      rfl)

instance : GradedAlgebra (zeroGrading 𝒜) where

variable {𝒜}

/-- For a free action of `D(ι)` on the spectrum `P` of `A`, `P` is a torsor over the spectrum of
`A₀`: it satisfies the condition of SGA 3 VIII 4.6 as a graded algebra over `A₀`
(SGA 3 VIII 5.1). -/
theorem IsFreeAction.isUnitGraded_zeroGrading (h : IsFreeAction 𝒜) :
    IsUnitGraded (zeroGrading 𝒜) where
  algebraMap_injective := Subtype.val_injective
  exists_algebraMap_eq {z} hz := ⟨⟨z, hz⟩, rfl⟩
  one_mem m := by
    obtain ⟨s, f, g, hfg⟩ := mem_mul_iff_exists (h.one_mem m)
    rw [← hfg]
    exact sum_mem fun i _ ↦ Submodule.mul_mem_mul (M := zeroGrading 𝒜 m)
      (N := zeroGrading 𝒜 (-m)) (f i).2 (g i).2

/-- For a free action of `D(ι)` on the spectrum of `A`, the algebra `A` is faithfully flat over
`A₀` (SGA 3 VIII 5.1). -/
theorem IsFreeAction.faithfullyFlat (h : IsFreeAction 𝒜) :
    Module.FaithfullyFlat (SetLike.GradeZero.subalgebra 𝒜) A :=
  h.isUnitGraded_zeroGrading.faithfullyFlat

/-- For a free action of `D(ι)` on the spectrum `P` of `A`, the map `P × D(ι) ⟶ P × P` is an
isomorphism onto the fibre product of `P` and `P` over the spectrum of `A₀` (SGA 3 VIII 5.1). -/
theorem IsFreeAction.bijective_torsorMap_zeroGrading (h : IsFreeAction 𝒜) :
    Function.Bijective (torsorMap (zeroGrading 𝒜)) :=
  h.isUnitGraded_zeroGrading.bijective_torsorMap

/-- Let `A` be a `ℤ`-graded ring with `A₁ A₋₁ = A₀`. Then the modules `Aₙ` are invertible over `A₀`
and the products `Aₙ ⊗ Aₙ' → Aₙ₊ₙ'` over `A₀` are isomorphisms (SGA 3 VIII 4.7). -/
theorem invertible_and_bijective_mulMap_of_int {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    (h : (1 : A) ∈ 𝒜 1 * 𝒜 (-1)) :
    (∀ n, Module.Invertible (SetLike.GradeZero.subalgebra 𝒜) (zeroGrading 𝒜 n)) ∧
      ∀ n n', Function.Bijective (mulMap (zeroGrading 𝒜) n n') := by
  refine isUnitGraded_iff.mp (isFreeAction_of_one_mem ?_).isUnitGraded_zeroGrading
  intro m
  have : AddSubgroup.closure {(1 : ℤ)} ≤ unitSubgroup 𝒜 :=
    (AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr h)
  rw [← AddSubgroup.zmultiples_eq_closure, Int.zmultiples_one] at this
  exact this (AddSubgroup.mem_top m)

end ZeroGrading

end GradedTorsor
