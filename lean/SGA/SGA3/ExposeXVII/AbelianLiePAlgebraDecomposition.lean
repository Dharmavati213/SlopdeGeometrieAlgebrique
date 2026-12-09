/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.UnipotentLiePAlgebras
import SGA.SGA4.ExposeXVII.SemilinearFrobenius

/-!
# SGA 3, Exposé XVII, 4.2.2: reductive and unipotent parts of a commutative Lie `p`-algebra

Let `𝔤` be a commutative Lie `p`-algebra of finite dimension over a perfect field `k`.

* `exists_unique_reductive_unipotent`: **4.2.2**, `𝔤 = 𝔯 ⊕ 𝔲` with the `p`-map bijective on `𝔯`
  and nilpotent on `𝔲` (3.6), uniquely. On a commutative algebra the `p`-map is `p`-linear
  (`powSemilinear`), and the decomposition exists for every `p`-linear map (SGA 4 XVII 5.5.37,
  `exists_bijectivePart_add_nilpotentPart`, Fitting's argument: as SGA says, `𝔲` is the kernel and
  `𝔯` the image of a large iterate). On a commutative algebra every subspace is a Lie subalgebra,
  so `𝔯` and `𝔲`, stable under the `p`-map, are Lie `p`-subalgebras.

Missing: the formation of `𝔯` and `𝔲` commutes with extension of the base field.
-/

namespace SGA.SGA3.ExposeXVII

open LieAlgebra


variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {L : Type*} [LieRing L]
  [LieAlgebra k L] [IsLieAbelian L]

/-- The `p`-map of a commutative Lie `p`-algebra is `p`-linear. -/
def powSemilinear (P : PStructure k p L) : L →ₛₗ[frobenius k p] L where
  toFun := P.pow
  map_add' := pow_add_of_isLieAbelian P
  map_smul' := P.pow_smul

/-- If `a ⊕ b = a' ⊕ b'` with `a' ≤ a` and `b' ≤ b`, then `a' = a`. -/
lemma eq_of_isCompl_of_le {V : Type*} [AddCommGroup V] [Module k V] {a b a' b' : Submodule k V}
    (h : IsCompl a b) (h' : IsCompl a' b') (ha : a' ≤ a) (hb : b' ≤ b) : a' = a := by
  refine le_antisymm ha fun x hx ↦ ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (h'.codisjoint.eq_top ▸ Submodule.mem_top :
    x ∈ a' ⊔ b')
  have hza : z ∈ a := by simpa using Submodule.sub_mem _ hx (ha hy)
  rw [(Submodule.disjoint_def.mp h.disjoint) z hza (hb hz), add_zero]
  exact hy

/-- **XVII 4.2.2**: let `𝔤` be a commutative Lie `p`-algebra of finite dimension over a perfect
field `k`. Then `𝔤 = 𝔯 ⊕ 𝔲`, where `𝔯` and `𝔲` are stable under the `p`-map (so they are Lie
`p`-subalgebras), the `p`-map is bijective on `𝔯` and nilpotent on `𝔲`. The decomposition is
unique: if `𝔤 = 𝔯' ⊕ 𝔲'` with the `p`-map bijective on `𝔯'` and nilpotent on `𝔲'`, then `𝔯' = 𝔯`
and `𝔲' = 𝔲`. -/
theorem exists_unique_reductive_unipotent [PerfectRing k p] [FiniteDimensional k L]
    (P : PStructure k p L) : ∃ 𝔯 𝔲 : Submodule k L, IsCompl 𝔯 𝔲 ∧ Set.BijOn P.pow 𝔯 𝔯 ∧
      Set.MapsTo P.pow 𝔲 𝔲 ∧ (∀ x ∈ 𝔲, ∃ n, P.pow^[n] x = 0) ∧
      ∀ 𝔯' 𝔲' : Submodule k L, IsCompl 𝔯' 𝔲' → Set.BijOn P.pow 𝔯' 𝔯' →
        (∀ x ∈ 𝔲', ∃ n, P.pow^[n] x = 0) → 𝔯' = 𝔯 ∧ 𝔲' = 𝔲 := by
  obtain ⟨𝔯, 𝔲, hc, -, hu, hb, m, hm⟩ :=
    SGA.SGA4.ExposeXVII.exists_bijectivePart_add_nilpotentPart p (powSemilinear P)
  have hadd : ∀ n a b, P.pow^[n] (a + b) = P.pow^[n] a + P.pow^[n] b :=
    SGA.SGA4.ExposeXVII.iterate_map_add p (powSemilinear P)
  have hzero : ∀ n, P.pow^[n] 0 = 0 := SGA.SGA4.ExposeXVII.iterate_map_zero' p (powSemilinear P)
  -- `F^[n]` kills `𝔲` for `n ≥ m`
  have hkill : ∀ n, m ≤ n → ∀ b ∈ 𝔲, P.pow^[n] b = 0 := fun n hn b hb' ↦ by
    rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply]
    exact ((hm b).1 hb').symm ▸ hzero _
  refine ⟨𝔯, 𝔲, hc, hb, hu, fun x hx ↦ ⟨m, (hm x).1 hx⟩, fun 𝔯' 𝔲' hc' hb' hu' ↦ ?_⟩
  have hsum : ∀ x, ∃ a ∈ 𝔯, ∃ b ∈ 𝔲, a + b = x := fun x ↦
    Submodule.mem_sup.mp (hc.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ 𝔯 ⊔ 𝔲)
  have hr : 𝔯' ≤ 𝔯 := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := (hb'.surjOn.iterate m) hx
    obtain ⟨a, ha, b, hb'', rfl⟩ := hsum y
    rw [hadd, hkill m le_rfl b hb'', add_zero]
    exact (hb.mapsTo.iterate m) ha
  have hu₂ : 𝔲' ≤ 𝔲 := fun x hx ↦ by
    obtain ⟨n, hn⟩ := hu' x hx
    obtain ⟨a, ha, b, hb'', rfl⟩ := hsum x
    have hx0 : P.pow^[max n m] (a + b) = 0 := by
      rw [← Nat.sub_add_cancel (le_max_left n m), Function.iterate_add_apply, hn, hzero]
    rw [hadd, hkill _ (le_max_right n m) b hb'', add_zero, ← hzero (max n m)] at hx0
    rw [(hb.iterate (max n m)).injOn ha 𝔯.zero_mem hx0, zero_add]
    exact hb''
  exact ⟨eq_of_isCompl_of_le hc hc' hr hu₂, eq_of_isCompl_of_le hc.symm hc'.symm hu₂ hr⟩

end SGA.SGA3.ExposeXVII
