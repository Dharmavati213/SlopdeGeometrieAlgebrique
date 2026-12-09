/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SemisimpleData
import SGA.SGA3.ExposeXXI.SemisimpleAutomorphisms

/-!
# SGA 3, Exposé XXI, 6.7.8: when is `Aut(𝓡)` finite?

SGA: `Aut(𝓡)` (resp. `E_Δ(𝓡)`) is finite if and only if `rgred(𝓡) - rgss(𝓡) ≤ 1`.

* `finite_aut_iff`, `finite_ker_indexHom_iff` (6.7.8).
* `infinite_aut_of_two_le`: if `rgred(𝓡) - rgss(𝓡) ≥ 2`, there are infinitely many
  automorphisms that fix every root and every coroot (so they lie in `E_Δ(𝓡)` for every `Δ`). They
  are the transvections `x ↦ x + k (x, u) c`, `k ∈ ℤ`, where `u ∈ M^*` is orthogonal to the roots,
  `c ∈ M` is orthogonal to the coroots and to `u`, and `c ≠ 0`, `u ≠ 0`.
* `finite_aut_of_le_one`: if `rgred(𝓡) - rgss(𝓡) ≤ 1`, an automorphism is determined by the
  permutation of the roots and the image `± c₀` of a generator `c₀` of the coradical.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- If `rgred(𝓡) - rgss(𝓡) ≥ 2`: a nonzero `u ∈ M^*` orthogonal to the roots, a nonzero `c` in the
coradical with `(c, u) = 0`, and some `x` with `(x, u) ≠ 0`. -/
lemma exists_transvection_data (h : semisimpleRank P + 2 ≤ reductiveRank P) :
    ∃ (u : M') (c x : M), (∀ i, P.toLinearMap (P.root i) u = 0) ∧ c ∈ coradical P ∧ c ≠ 0 ∧
      P.toLinearMap c u = 0 ∧ P.toLinearMap x u ≠ 0 := by
  have hrank := finrank_coradical P
  have hC : 2 ≤ Module.finrank ℤ (coradical P) := by omega
  -- `𝓡` is not semisimple, nor is `𝓡^*`
  have hns : ¬ IsSemisimple P := fun hs ↦ by
    have : coradical P = ⊥ := ((isSemisimple_tfae (P := P)).out 1 2).mp hs
    rw [this, finrank_bot] at hC
    omega
  have hC' : coradical P.flip ≠ ⊥ := fun h0 ↦
    hns (isSemisimple_flip_iff.mp (((isSemisimple_tfae (P := P.flip)).out 2 1).mp h0))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC'
  have horth (i : ι) : P.toLinearMap (P.root i) u = 0 := mem_coradical.mp hu i
  -- some `x` with `(x, u) ≠ 0`
  obtain ⟨x, hx⟩ : ∃ x : M, P.toLinearMap x u ≠ 0 := by
    by_contra! H
    exact hu0 (eq_of_toLinearMap_eq (P := P) fun x ↦ by rw [H x, map_zero])
  -- a nonzero `c` in the coradical with `(c, u) = 0`
  let μ : coradical P →ₗ[ℤ] ℤ := P.toLinearMap.flip u ∘ₗ (coradical P).subtype
  have hker : LinearMap.ker μ ≠ ⊥ := by
    intro h0
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h0)
    rw [Module.finrank_self] at this
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨u, c, x, horth, c.2, fun h ↦ hc0 (Subtype.ext h), hc, hx⟩

/-- The transvection `x ↦ x + k (x, u) c` of `M`. -/
noncomputable def transvection (u : M') (c : M) (k : ℤ) : M →ₗ[ℤ] M :=
  LinearMap.id + k • (P.toLinearMap.flip u).smulRight c

/-- Its transpose `v ↦ v + k (c, v) u` on `M^*`. -/
noncomputable def coTransvection (u : M') (c : M) (k : ℤ) : M' →ₗ[ℤ] M' :=
  LinearMap.id + k • (P.toLinearMap c).smulRight u

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
lemma transvection_apply (u : M') (c : M) (k : ℤ) (x : M) :
    transvection (P := P) u c k x = x + (k * P.toLinearMap x u) • c := by
  simp [transvection, mul_smul]
  exact smul_comm _ _ _

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
lemma coTransvection_apply (u : M') (c : M) (k : ℤ) (v : M') :
    coTransvection (P := P) u c k v = v + (k * P.toLinearMap c v) • u := by
  simp [coTransvection, mul_smul]
  exact smul_comm _ _ _

/-- **XXI.6.7.8**, one direction: if `rgred(𝓡) - rgss(𝓡) ≥ 2`, then `𝓡` has infinitely many
automorphisms; they can be chosen to fix every root and every coroot. -/
theorem infinite_aut_of_two_le (h : semisimpleRank P + 2 ≤ reductiveRank P) :
    ∃ a : ℤ → P.Aut, Function.Injective a ∧
      ∀ k, RootPairing.Equiv.indexHom P (a k) = 1 := by
  obtain ⟨u, c, x₀, horth, hc, hc0, hcu, hx₀⟩ := exists_transvection_data h
  have hcoroot (i : ι) : P.toLinearMap c (P.coroot i) = 0 := mem_coradical.mp hc i
  -- the transvections are morphisms of root data
  have hom (k : ℤ) : ∃ φ : RootPairing.Hom P P, φ.weightMap = transvection (P := P) u c k ∧
      φ.coweightMap = coTransvection (P := P) u c k ∧ φ.indexEquiv = Equiv.refl ι := by
    refine exists_hom (fun x v ↦ ?_) (Equiv.refl ι) (Equiv.refl ι) (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [transvection_apply, coTransvection_apply, map_add, map_add, LinearMap.add_apply,
        map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · rw [transvection_apply, horth, mul_zero, zero_smul, add_zero]
      rfl
    · change coTransvection (P := P) u c k (P.coroot i) = P.coroot i
      rw [coTransvection_apply, hcoroot, mul_zero, zero_smul, add_zero]
  choose φ hφw hφc hφi using hom
  -- they are bijective: the inverse of `k` is `-k`
  have hinv (k : ℤ) (x : M) : transvection (P := P) u c (-k) (transvection (P := P) u c k x) = x := by
    have hl : P.toLinearMap (transvection (P := P) u c k x) u = P.toLinearMap x u := by
      rw [transvection_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcu,
        smul_zero, add_zero]
    rw [transvection_apply (k := -k), hl, transvection_apply, add_assoc, ← add_smul]
    have : k * P.toLinearMap x u + -k * P.toLinearMap x u = 0 := by ring
    rw [this, zero_smul, add_zero]
  have hbij (k : ℤ) : Function.Bijective (φ k).weightMap := by
    rw [hφw]
    exact ⟨fun x y hxy ↦ by rw [← hinv k x, hxy, hinv k y],
      fun y ↦ ⟨transvection (P := P) u c (-k) y, by simpa using hinv (-k) y⟩⟩
  refine ⟨fun k ↦ equivOfBijective (φ k) (hbij k), fun k k' hkk' ↦ ?_, fun k ↦ ?_⟩
  · have e := congrArg (fun a : P.Aut ↦ a.toHom.weightMap x₀) hkk'
    change (φ k).weightMap x₀ = (φ k').weightMap x₀ at e
    rw [hφw, hφw, transvection_apply, transvection_apply, add_right_inj, ← sub_eq_zero,
      ← sub_smul, ← sub_mul] at e
    rcases smul_eq_zero.mp e with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact sub_eq_zero.mp h1
      · exact absurd h1 hx₀
    · exact absurd h0 hc0
  · ext i
    change (φ k).indexEquiv i = i
    rw [hφi]
    rfl

/-- **XXI.6.7.8**, one direction: if `rgred(𝓡) - rgss(𝓡) ≥ 2`, `Aut(𝓡)` is infinite, and so is the
subgroup of the automorphisms that fix every root (it lies in `E_Δ(𝓡)` for every system of simple
roots `Δ`). -/
theorem infinite_ker_indexHom_of_two_le (h : semisimpleRank P + 2 ≤ reductiveRank P) :
    Infinite (RootPairing.Equiv.indexHom P).ker := by
  obtain ⟨a, ha, hfix⟩ := infinite_aut_of_two_le h
  exact Infinite.of_injective (fun k ↦ ⟨a k, hfix k⟩) fun k k' e ↦ ha (congrArg Subtype.val e)

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- An automorphism maps the root `α` to the root of index `σ(α)`. -/
lemma weightHom_root (u : P.Aut) (i : ι) :
    RootPairing.Equiv.weightHom P u (P.root i) = P.root (RootPairing.Equiv.indexHom P u i) :=
  RootPairing.Hom.root_weightMap_apply P P i u.toHom

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- An automorphism maps the coradical into itself. -/
lemma weightHom_mem_coradical (u : P.Aut) {c : M} (hc : c ∈ coradical P) :
    RootPairing.Equiv.weightHom P u c ∈ coradical P :=
  mem_coradical.mpr fun i ↦ by
    rw [toLinearMap_weightHom_coroot]
    exact mem_coradical.mp hc _

omit [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- An automorphism is determined by the permutation of the roots and its restriction to the
coradical: `Γ₀(R) + ⋂_α Ker(α^*)` has finite index in `M`. -/
lemma eq_of_indexHom_eq_of_eqOn_coradical {u v : P.Aut}
    (hi : RootPairing.Equiv.indexHom P u = RootPairing.Equiv.indexHom P v)
    (hc : ∀ c ∈ coradical P, RootPairing.Equiv.weightHom P u c = RootPairing.Equiv.weightHom P v c) :
    u = v := by
  have := Fintype.ofFinite ι
  refine RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext fun x ↦ ?_)
  obtain ⟨n, hn, hnx⟩ := exists_smul_mem_sup P x
  obtain ⟨a, ha, r, hr, hax⟩ := Submodule.mem_sup.mp hnx
  have hroot (y : M) (hy : y ∈ P.rootSpan ℤ) :
      RootPairing.Equiv.weightHom P u y = RootPairing.Equiv.weightHom P v y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [weightHom_root, weightHom_root, hi]
    | zero => rw [map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | smul m y _ hy => rw [map_smul, map_smul, hy]
  have h : n • RootPairing.Equiv.weightHom P u x = n • RootPairing.Equiv.weightHom P v x := by
    rw [← map_smul, ← map_smul, ← hax, map_add, map_add, hc a ha, hroot r hr]
  exact smul_right_injective M hn h

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- **XXI.6.7.8**, the other direction: if `rgred(𝓡) - rgss(𝓡) ≤ 1`, `Aut(𝓡)` is finite. The
coradical is `0` or `ℤ c₀`, and an automorphism maps `c₀` to `± c₀`. -/
theorem finite_aut_of_le_one (h : reductiveRank P ≤ semisimpleRank P + 1) : Finite P.Aut := by
  have hrank := finrank_coradical P
  have hC : Module.finrank ℤ (coradical P) ≤ 1 := by omega
  -- a generator of the coradical
  obtain ⟨c₀, hc₀, hgen⟩ : ∃ c₀ ∈ coradical P, ∀ c ∈ coradical P, ∃ m : ℤ, c = m • c₀ := by
    rcases Nat.lt_or_ge (Module.finrank ℤ (coradical P)) 1 with h0 | h1
    · have hbot : coradical P = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      refine ⟨0, zero_mem _, fun c hc ↦ ⟨0, ?_⟩⟩
      rw [hbot] at hc
      rw [zero_smul]
      exact (Submodule.mem_bot ℤ).mp hc
    · let b := Module.finBasisOfFinrankEq ℤ (coradical P) (le_antisymm hC h1)
      refine ⟨b 0, (b 0).2, fun c hc ↦ ⟨b.repr ⟨c, hc⟩ 0, ?_⟩⟩
      have := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
      rw [Fin.sum_univ_one] at this
      exact this.symm
  -- an automorphism maps `c₀` to `± c₀`
  have hpm (u : P.Aut) : RootPairing.Equiv.weightHom P u c₀ ∈ ({c₀, -c₀} : Set M) := by
    obtain ⟨m, hm⟩ := hgen _ (weightHom_mem_coradical u hc₀)
    obtain ⟨m', hm'⟩ := hgen _ (weightHom_mem_coradical u⁻¹ hc₀)
    have h1 : c₀ = (m * m') • c₀ := by
      calc c₀ = RootPairing.Equiv.weightHom P (u * u⁻¹) c₀ := by rw [mul_inv_cancel, map_one]; rfl
        _ = (m * m') • c₀ := by
          rw [map_mul, LinearEquiv.mul_apply, hm', map_smul, hm, smul_smul, mul_comm]
    by_cases hz : c₀ = 0
    · refine Or.inl ?_
      rw [hz, map_zero]
    · have hmm : m * m' = 1 := by
        have h2 : (1 - m * m') • c₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        rcases smul_eq_zero.mp h2 with h3 | h3
        · linarith
        · exact absurd h3 hz
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmm with h4 | h4
      · exact Or.inl (by rw [hm, h4, one_smul])
      · exact Or.inr (by rw [hm, h4, neg_one_smul]; rfl)
  refine Finite.of_injective (fun u : P.Aut ↦ (RootPairing.Equiv.indexHom P u,
    (⟨RootPairing.Equiv.weightHom P u c₀, hpm u⟩ : ({c₀, -c₀} : Set M)))) fun u v huv ↦ ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at huv
  refine eq_of_indexHom_eq_of_eqOn_coradical huv.1 fun c hc ↦ ?_
  obtain ⟨m, rfl⟩ := hgen c hc
  rw [map_smul, map_smul, huv.2]

/-- **XXI.6.7.8**: `Aut(𝓡)` is finite if and only if `rgred(𝓡) - rgss(𝓡) ≤ 1`. -/
theorem finite_aut_iff : Finite P.Aut ↔ reductiveRank P ≤ semisimpleRank P + 1 := by
  refine ⟨fun hfin ↦ ?_, finite_aut_of_le_one⟩
  by_contra h
  obtain ⟨a, ha, -⟩ := infinite_aut_of_two_le (P := P) (by omega)
  have := Finite.of_injective a ha
  exact not_finite ℤ

/-- **XXI.6.7.8**, for `E_Δ(𝓡)`: the group of automorphisms which fix every root (a subgroup of
`E_Δ(𝓡)` for every system of simple roots `Δ`, and of `Aut(𝓡)`) is finite if and only if
`rgred(𝓡) - rgss(𝓡) ≤ 1`. So `E_Δ(𝓡)`, which lies between the two, is finite under the same
condition. -/
theorem finite_ker_indexHom_iff :
    Finite (RootPairing.Equiv.indexHom P).ker ↔ reductiveRank P ≤ semisimpleRank P + 1 := by
  refine ⟨fun hfin ↦ ?_, fun h ↦ ?_⟩
  · by_contra h
    have := infinite_ker_indexHom_of_two_le (P := P) (by omega)
    exact not_finite (RootPairing.Equiv.indexHom P).ker
  · have := finite_aut_of_le_one h
    infer_instance

end SGA.SGA3.ExposeXXI
