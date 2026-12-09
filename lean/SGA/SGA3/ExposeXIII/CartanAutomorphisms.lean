/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.OrzechProperty
import SGA.SGA3.ExposeXIII.CartanSubalgebras

/-!
# SGA 3, Exposé XIII, 4.7: automorphisms that preserve a Cartan subalgebra

Let `L` be a Lie algebra of finite dimension over an infinite field `K`, `D` a Cartan subalgebra, and `a` a regular element
in `D`. Let `A` be a commutative `K`-algebra and `u` an automorphism of `A ⊗ L`. Then `u` maps `A ⊗ D` onto itself iff it
maps `a` into `A ⊗ D`.

SGA's proof says that `u(A ⊗ D)` contains `a`. It is the image under the inverse of `u` that contains `a`. SGA compares
ranks. Here: a surjective endomorphism of a finitely generated module is injective.
-/

open TensorProduct Module

namespace SGA.SGA3.ExposeXIII

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

section BaseChange

variable (A : Type*) [CommRing A] [Algebra K A]

/-- The inclusion of `A ⊗ D` in `A ⊗ L`. -/
noncomputable def inclBaseChange (D : LieSubalgebra K L) : A ⊗[K] D →ₗ[A] A ⊗[K] L :=
  D.toSubmodule.subtype.baseChange A

lemma inclBaseChange_tmul (D : LieSubalgebra K L) (c : A) (x : D) : inclBaseChange A D (c ⊗ₜ x) = c ⊗ₜ (x : L) := rfl

lemma inclBaseChange_lie (D : LieSubalgebra K L) (z w : A ⊗[K] D) :
    inclBaseChange A D ⁅z, w⁆ = ⁅inclBaseChange A D z, inclBaseChange A D w⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [add_lie, map_add, hz, hz', map_add, add_lie]
  | tmul c x =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => rw [lie_add, map_add, hw, hw', map_add, lie_add]
    | tmul c' x' =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, inclBaseChange_tmul, inclBaseChange_tmul, inclBaseChange_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, LieSubalgebra.coe_bracket]

/-- In a nilpotent subalgebra `D`, there is an `N` such that `ad(b) ^ N` is zero on `A ⊗ D`, for all `b` in `A ⊗ D`. -/
lemma exists_ad_pow_eq_zero (D : LieSubalgebra K L) [LieRing.IsNilpotent D] :
    ∃ N : ℕ, ∀ z w : A ⊗[K] D,
      ((LieAlgebra.ad A (A ⊗[K] L) (inclBaseChange A D z)) ^ N) (inclBaseChange A D w) = 0 := by
  obtain ⟨N, hN⟩ := LieModule.exists_forall_pow_toEnd_eq_zero A (A ⊗[K] D) (A ⊗[K] D)
  refine ⟨N, fun z w ↦ ?_⟩
  have key (n : ℕ) : ((LieAlgebra.ad A (A ⊗[K] L) (inclBaseChange A D z)) ^ n) (inclBaseChange A D w) =
      inclBaseChange A D (((LieModule.toEnd A (A ⊗[K] D) (A ⊗[K] D) z) ^ n) w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieModule.toEnd_apply_apply, inclBaseChange_lie]
  rw [key, hN z, LinearMap.zero_apply, map_zero]

end BaseChange

/-- For all big `n` there are a projection `p` of `L` onto the nilspace of `a`, and a map `S` with
`p + S ad(a) ^ n = 1`. -/
lemma exists_projection [Module.Finite K L] (a : L) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p S : L →ₗ[K] L, (∀ x, p x ∈ nil K a) ∧
    (∀ x ∈ nil K a, p x = x) ∧ ∀ x, p x + S (((LieAlgebra.ad K L a) ^ n) x) = x := by
  let D : Submodule K L := (nil K a).toSubmodule
  -- one power of `ad a` kills the nilspace
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, ∀ x ∈ nil K a, ((LieAlgebra.ad K L a) ^ n) x = 0 := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian D : D.FG)
    have hex (x : L) : ∃ m : ℕ, x ∈ nil K a → ((LieAlgebra.ad K L a) ^ m) x = 0 := by
      by_cases hx : x ∈ nil K a
      · obtain ⟨m, hm⟩ := (mem_nil_iff K a x).mp hx
        exact ⟨m, fun _ ↦ hm⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose m hm using hex
    refine ⟨s.sup m, fun x hx ↦ ?_⟩
    have hle : D ≤ LinearMap.ker ((LieAlgebra.ad K L a) ^ (s.sup m)) := by
      rw [← hs, Submodule.span_le]
      intro y hy
      have hyD : y ∈ D := hs ▸ Submodule.subset_span hy
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := m) hy)
      change ((LieAlgebra.ad K L a) ^ (s.sup m)) y = 0
      rw [hd, add_comm, pow_add, Module.End.mul_apply, hm y hyD, map_zero]
    exact hle hx
  refine ⟨n₀, fun n hn' ↦ ?_⟩
  have hn : ∀ x ∈ nil K a, ((LieAlgebra.ad K L a) ^ n) x = 0 := fun x hx ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn'
    rw [add_comm, pow_add, Module.End.mul_apply, hn₀ x hx, map_zero]
  let T : L →ₗ[K] L := (LieAlgebra.ad K L a) ^ n
  have hker : LinearMap.ker T = D := by
    ext x
    exact ⟨fun hx ↦ (mem_nil_iff K a x).mpr ⟨n, hx⟩, fun hx ↦ hn x hx⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl D
  have hinj : Function.Injective (T.comp C.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext ?_
    have h₁ : (x : L) ∈ D := by
      rw [← hker]
      exact hx
    exact (Submodule.disjoint_def.mp hC.disjoint) x.1 h₁ x.2
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (T.comp C.subtype) (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨D.subtype.comp (Submodule.projectionOnto D C hC), C.subtype.comp g,
    fun x ↦ (Submodule.projectionOnto D C hC x).2, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨x, hx⟩)
  · obtain ⟨d, c, rfl⟩ : ∃ (d : D) (c : C), (d : L) + c = x := by
      have hx : x ∈ D ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨d, hd, c, hc, h⟩ := Submodule.mem_sup.mp hx
      exact ⟨⟨d, hd⟩, ⟨c, hc⟩, h⟩
    have e₁ : T (d : L) = 0 := hn d d.2
    have e₂ : g (T (c : L)) = c := congr($hg c)
    have e₃ : Submodule.projectionOnto D C hC ((d : L) + c) = d := by
      rw [map_add, Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right, add_zero]
    change (Submodule.projectionOnto D C hC ((d : L) + c) : L) + (g (T ((d : L) + c)) : L) = d + c
    rw [e₃, map_add, e₁, zero_add, e₂]

/-- XIII 4.7, the core: let `D` be a nilpotent subalgebra of `L` equal to `Nil(a, L)`, `A` a commutative
`K`-algebra and `u` an automorphism of `A ⊗ L`. Then `u` maps `A ⊗ D` onto itself iff `u(a)` is in `A ⊗ D`. -/
theorem map_baseChange_eq_iff_of_eq_nil [Module.Finite K L] {D : LieSubalgebra K L}
    [hnil : LieRing.IsNilpotent D] {a : L} (hDa : D = nil K a) (ha : a ∈ D) {A : Type*} [CommRing A]
    [Algebra K A] (u : (A ⊗[K] L) ≃ₗ⁅A⁆ (A ⊗[K] L)) :
    u '' (LinearMap.range (inclBaseChange A D) : Set (A ⊗[K] L)) = LinearMap.range (inclBaseChange A D) ↔
      u (1 ⊗ₜ a) ∈ LinearMap.range (inclBaseChange A D) := by
  have hmem : (1 : A) ⊗ₜ[K] a ∈ LinearMap.range (inclBaseChange A D) := ⟨1 ⊗ₜ ⟨a, ha⟩, rfl⟩
  constructor
  · intro h
    have : u (1 ⊗ₜ a) ∈ u '' (LinearMap.range (inclBaseChange A D) : Set (A ⊗[K] L)) := ⟨_, hmem, rfl⟩
    rw [h] at this
    exact this
  intro h
  obtain ⟨N, hN⟩ := exists_ad_pow_eq_zero A D
  obtain ⟨n₀, hn₀⟩ := exists_projection (K := K) a
  obtain ⟨p, S, hp, hp', hS⟩ := hn₀ (max n₀ N) (le_max_left _ _)
  let P : A ⊗[K] L →ₗ[A] A ⊗[K] L := p.baseChange A
  have hP (z : A ⊗[K] L) : P z ∈ LinearMap.range (inclBaseChange A D) := by
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add z w hz hw =>
      rw [map_add]
      exact Submodule.add_mem _ hz hw
    | tmul c x =>
      refine ⟨c ⊗ₜ ⟨p x, ?_⟩, rfl⟩
      rw [hDa]
      exact hp x
  have hP' (z : A ⊗[K] L) (hz : z ∈ LinearMap.range (inclBaseChange A D)) : P z = z := by
    obtain ⟨z, rfl⟩ := hz
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | tmul c x =>
      change c ⊗ₜ[K] p (x : L) = c ⊗ₜ[K] (x : L)
      rw [hp' _ (hDa ▸ x.2)]
  have hdec (z : A ⊗[K] L) :
      P z + S.baseChange A (((LieAlgebra.ad K L a) ^ (max n₀ N)).baseChange A z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw =>
      rw [map_add, map_add, map_add, add_add_add_comm, hz, hw]
    | tmul c x =>
      change c ⊗ₜ[K] p x + c ⊗ₜ[K] S (((LieAlgebra.ad K L a) ^ (max n₀ N)) x) = c ⊗ₜ[K] x
      rw [← TensorProduct.tmul_add, hS]
  -- an element that is killed by the chosen power of `ad a` is in `A ⊗ D`
  have hpow (z : A ⊗[K] L) (hz : ((LieAlgebra.ad A (A ⊗[K] L) (1 ⊗ₜ a)) ^ (max n₀ N)) z = 0) :
      z ∈ LinearMap.range (inclBaseChange A D) := by
    have hbc : (LieAlgebra.ad A (A ⊗[K] L) (1 ⊗ₜ a)) ^ (max n₀ N) =
        ((LieAlgebra.ad K L a) ^ (max n₀ N)).baseChange A := by
      rw [LinearMap.baseChange_pow]
      congr 1
      exact LieModule.toEnd_baseChange (R := K) (L := L) (M := L) A a
    have hz' := hdec z
    rw [← hbc, hz, map_zero, add_zero] at hz'
    rw [← hz']
    exact hP z
  -- the inverse of `u` maps `A ⊗ D` into itself
  have hinv (x : A ⊗[K] L) (hx : x ∈ LinearMap.range (inclBaseChange A D)) :
      u.symm x ∈ LinearMap.range (inclBaseChange A D) := by
    refine hpow _ (u.injective ?_)
    have key (m : ℕ) (y : A ⊗[K] L) : u (((LieAlgebra.ad A (A ⊗[K] L) (1 ⊗ₜ a)) ^ m) y) =
        ((LieAlgebra.ad A (A ⊗[K] L) (u (1 ⊗ₜ a))) ^ m) (u y) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, LieEquiv.map_lie, ih, pow_succ', Module.End.mul_apply,
          LieAlgebra.ad_apply]
    obtain ⟨b, hb⟩ := h
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right n₀ N)
    change u (((LieAlgebra.ad A (A ⊗[K] L) (1 ⊗ₜ a)) ^ (max n₀ N)) (u.symm (inclBaseChange A D w))) = u 0
    rw [key, LieEquiv.apply_symm_apply, ← hb, hd, add_comm, pow_add, Module.End.mul_apply, hN b w, map_zero, map_zero]
  -- `x ↦ P (u x)` is a surjective endomorphism of `A ⊗ D`, so it is injective
  let f : LinearMap.range (inclBaseChange A D) →ₗ[A] LinearMap.range (inclBaseChange A D) :=
    { toFun := fun z ↦ ⟨P (u z), hP _⟩
      map_add' := fun z w ↦ Subtype.ext (by simp)
      map_smul' := fun c z ↦ Subtype.ext (by simp) }
  have hf (z : LinearMap.range (inclBaseChange A D)) : f ⟨u.symm z, hinv z z.2⟩ = z := by
    refine Subtype.ext ?_
    change P (u (u.symm z)) = z
    rw [LieEquiv.apply_symm_apply, hP' _ z.2]
  have hinj : Function.Injective f :=
    OrzechProperty.injective_of_surjective_endomorphism f fun z ↦ ⟨_, hf z⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h₁ : f ⟨x, hx⟩ = f ⟨u.symm (f ⟨x, hx⟩), hinv _ (f ⟨x, hx⟩).2⟩ := (hf _).symm
    have h₂ : x = u.symm (f ⟨x, hx⟩ : A ⊗[K] L) := congrArg Subtype.val (hinj h₁)
    have h₃ : u x = (f ⟨x, hx⟩ : A ⊗[K] L) := by
      conv_lhs => rw [h₂]
      exact LieEquiv.apply_symm_apply _ _
    rw [h₃]
    exact (f ⟨x, hx⟩).2
  · intro x hx
    exact ⟨u.symm x, hinv x hx, LieEquiv.apply_symm_apply _ _⟩

/-- XIII 4.7: let `D` be a Cartan subalgebra of `L`, `a` a regular element in `D`, `A` a commutative algebra over the
(infinite) field `K` and `u` an automorphism of `A ⊗ L`. Then `u` maps `A ⊗ D` onto itself iff `u(a)` is in `A ⊗ D`.
(Over any field: `map_baseChange_eq_iff_of_isCartanOverClosure`.) -/
theorem map_baseChange_eq_iff [Infinite K] [Module.Finite K L] {D : LieSubalgebra K L} (hD : IsCartan D) {a : L}
    (ha : a ∈ D) (hreg : LieAlgebra.IsRegular K a) {A : Type*} [CommRing A] [Algebra K A]
    (u : (A ⊗[K] L) ≃ₗ⁅A⁆ (A ⊗[K] L)) :
    u '' (LinearMap.range (inclBaseChange A D) : Set (A ⊗[K] L)) = LinearMap.range (inclBaseChange A D) ↔
      u (1 ⊗ₜ a) ∈ LinearMap.range (inclBaseChange A D) :=
  have := hD.isNilpotent
  map_baseChange_eq_iff_of_eq_nil ((existsUnique_isCartan hreg).unique ⟨hD, ha⟩
    ⟨⟨a, hreg, rfl⟩, (mem_nil_iff K a a).mpr ⟨1, by simp⟩⟩) ha u

end SGA.SGA3.ExposeXIII
