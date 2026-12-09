/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.HeightOneHoms
import SGA.SGA3.ExposeVIIA.HeightOneClassification
import SGA.SGA3.ExposeXVII.MultiplicativeLieAlgebra
import SGA.SGA3.ExposeIX.CharacterCriterionSchemes


/-!
# SGA 3, Exposé XVII, 3.11 b): homomorphisms from `μ_p`

Let `k` be a field of characteristic `p` and `G = Spec B` an affine group over `k`. The Lie algebra
of `G` is the set of derivations `D : B → k` at the unit, and `D^(p)` is the `p`-th convolution
power (VII_A 6.1).

* `plieHomEquivOfRankOne`: the homomorphisms of Lie `p`-algebras from a line `L = k e` with
  `e^(p) = e` to `Lie(G)` are the `D ∈ Lie(G)` with `D^(p) = D`.
* `pow_eq_algebraMap_counit`: in `k[ℤ/p]`, `f ^ p = ε(f) ^ p`, so `μ_p = D(ℤ/p)` has height `≤ 1`.
* `nonempty_hom_muP_equiv`: **3.11 b)**, `Hom(μ_p, G) ≅ {X ∈ Lie G | X^(p) = X}`: `μ_p = G_p(L)`
  with `L = Lie(μ_p)` (VII_A 8.1.2, `exists_bialgEquiv_of_field`), the homomorphisms from `G_p(L)`
  are the homomorphisms of Lie `p`-algebras from `L` (VII_A 7.2, `homEquivLie`), and `L` is a line
  with a basis `X₀`, `X₀^(p) = X₀` (B.2.1 ii), `convPow_charDerivation`).
* `subsingleton_hom_muP_iff`: the condition of 3.10 on the Lie algebra: every homomorphism
  `μ_p → G` is trivial iff `X^(p) = X` implies `X = 0` in `Lie G`.

Missing: groups `G` that are not affine.
-/

universe u

open CategoryTheory TensorProduct LieAlgebra LieAlgebra.PBW Coalgebra SGA.SGA3.ExposeVIIA

namespace SGA.SGA3.ExposeXVII

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] hopfAlgebra

variable {k : Type*} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime] {L : Type*} [LieRing L]
  [LieAlgebra k L] (P : PStructure k p L) {B : Type*} [CommRing B] [Bialgebra k B]

/-- The homomorphisms of Lie `p`-algebras from a line `L = k e` with `e^(p) = e` to the Lie algebra
of `Spec B` are the derivations `D` at the unit with `D^(p) = D` (the `p`-th convolution power). -/
noncomputable def plieHomEquivOfRankOne (c : L ≃ₗ[k] k) (hc : P.pow (c.symm 1) = c.symm 1) :
    PLieHom P B ≃
      {D : HopfDual k B // HopfDual.toDual D ∈ pointDerivations k B k ∧ D ^ p = D} := by
  have hx : ∀ x : L, x = c x • c.symm 1 := fun x ↦ by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have hlie : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
    rw [hx x, hx y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hpow : ∀ x : L, c (P.pow x) = c x ^ p := fun x ↦ by
    conv_lhs => rw [hx x]
    rw [P.pow_smul, hc, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  exact
    { toFun := fun φ ↦ ⟨φ.toLieHom (c.symm 1), φ.mem _, by rw [← φ.map_pow, hc]⟩
      invFun := fun D ↦
        { toLieHom :=
            { toFun := fun x ↦ c x • D.1
              map_add' := fun x y ↦ by rw [map_add, add_smul]
              map_smul' := fun a x ↦ by rw [map_smul, smul_eq_mul, mul_smul]; rfl
              map_lie' := fun {x y} ↦ by
                rw [hlie, map_zero, zero_smul, smul_lie, lie_smul, lie_self, smul_zero,
                  smul_zero] }
          mem := fun x ↦ by
            change HopfDual.toDual (c x • D.1) ∈ _
            rw [map_smul]
            exact Submodule.smul_mem _ _ D.2.1
          map_pow := fun x ↦ by
            change c (P.pow x) • D.1 = (c x • D.1) ^ p
            rw [hpow, smul_pow, D.2.2] }
      left_inv := fun φ ↦ PLieHom.ext fun x b ↦ by
        change (c x • φ.toLieHom (c.symm 1)) b = φ.toLieHom x b
        conv_rhs => rw [hx x, map_smul φ.toLieHom]
      right_inv := fun D ↦ Subtype.ext (by
        change c (c.symm 1) • D.1 = D.1
        rw [LinearEquiv.apply_symm_apply, one_smul]) }

section MuP

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [Fact p.Prime]

/-- In characteristic `p`, `f ^ p = ε(f) ^ p` in the group algebra `k[ℤ/p]`. -/
lemma pow_eq_algebraMap_counit (f : AddMonoidAlgebra k (ZMod p)) :
    f ^ p = algebraMap k _ (Coalgebra.counit (R := k) f ^ p) := by
  have : CharP (AddMonoidAlgebra k (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | add f g hf hg =>
    rw [_root_.add_pow_char, hf, hg, map_add, _root_.add_pow_char, map_add]
  | single g a =>
    rw [AddMonoidAlgebra.single_pow, show p • g = 0 by rw [nsmul_eq_mul, ZMod.natCast_self,
      zero_mul], AddMonoidAlgebra.counit_single]
    simp [AddMonoidAlgebra.coe_algebraMap]

omit [CharP k p] [Fact p.Prime] in
lemma unitForm_injective {A : Type*} [CommRing A] [Bialgebra k A] :
    Function.Injective (unitForm (R := k) (B := A)) := fun E F h ↦ by
  have h' : pointDerivationEquiv.symm E = pointDerivationEquiv.symm F :=
    Subtype.ext (congrArg HopfDual.toDual h)
  exact pointDerivationEquiv.symm.injective h'

/-- **XVII 3.11 b)**: let `k` be a field of characteristic `p` and `G = Spec B` an affine group over
`k`. The homomorphisms `μ_p = D(ℤ/p) → G` are the elements `X` of the Lie algebra of `G`
(derivations at the unit) with `X^(p) = X` (the `p`-th convolution power). The proof: `μ_p` has
height `≤ 1`, so it is `G_p(L)` with `L = Lie(μ_p)` (VII_A 8.1.2), whose homomorphisms to `G`
are the homomorphisms of Lie `p`-algebras `L → Lie(G)` (VII_A 7.2), and `L` is a line with a basis
`X₀`, `X₀^(p) = X₀` (B.2.1 ii)). -/
theorem nonempty_hom_muP_equiv (B : Type u) [CommRing B] [HopfAlgebra k B] :
    Nonempty ((SGA.SGA3.ExposeIX.specGrp k (AddMonoidAlgebra k (ZMod p)) ⟶
        SGA.SGA3.ExposeIX.specGrp k B) ≃
      {D : HopfDual k B // HopfDual.toDual D ∈ pointDerivations k B k ∧ D ^ p = D}) := by
  have hA : ∀ f ∈ augIdeal k (AddMonoidAlgebra k (ZMod p)), f ^ p = 0 := fun f hf ↦ by
    have hf' : Coalgebra.counit (R := k) f = 0 := hf
    rw [pow_eq_algebraMap_counit, hf', zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
  obtain ⟨hfree, hfin, ⟨φ⟩⟩ := exists_bialgEquiv_of_field p hA
  let P' := rightInvariantPStructure k (AddMonoidAlgebra k (ZMod p)) p
  let c : rightInvariantDerivations k (AddMonoidAlgebra k (ZMod p)) ≃ₗ[k] k :=
    pointDerivationEquiv.symm ≪≫ₗ diagonalizablePointDerivationsEquiv k (ZMod p) ≪≫ₗ
      muAddHomEquiv p
  let ψ : ZMod p →+ k := (muAddHomEquiv (R := k) p).symm 1
  have he : pointDerivationEquiv.symm (c.symm 1) =
      (diagonalizablePointDerivationsEquiv k (ZMod p)).symm ψ := by
    simp [c, ψ]
  have h1 : unitForm (c.symm 1) = HopfDual.toDual.symm (charDerivation ψ) := by
    change HopfDual.toDual.symm ((pointDerivationEquiv.symm (c.symm 1)).1) = _
    rw [he]
    rfl
  have hψ : (frobenius k p).toAddMonoidHom.comp ψ = ψ := by
    refine AddMonoidHom.ext fun n ↦ ?_
    change (ZMod.castHom (dvd_refl p) k n * 1) ^ p = ZMod.castHom (dvd_refl p) k n * 1
    rw [mul_one, ← map_pow, ZMod.pow_card]
  have hc : P'.pow (c.symm 1) = c.symm 1 := by
    refine unitForm_injective k ?_
    rw [unitForm_pow, h1]
    change (WithConv.toConv (charDerivation ψ)) ^ p = WithConv.toConv (charDerivation ψ)
    rw [convPow_charDerivation, hψ]
  exact ⟨((SGA.SGA3.ExposeIX.specGrpIsoOfBialgEquiv φ).homCongr (Iso.refl _)).trans
    ((homEquivLie P' B).trans (plieHomEquivOfRankOne P' c hc))⟩

/-- **XVII 3.10**, the condition on the Lie algebra: there is at most one homomorphism
`μ_p → G = Spec B` (so only the trivial one) iff the only `X ∈ Lie G` with `X^(p) = X` is `0`. -/
theorem subsingleton_hom_muP_iff (B : Type u) [CommRing B] [HopfAlgebra k B] :
    Subsingleton (SGA.SGA3.ExposeIX.specGrp k (AddMonoidAlgebra k (ZMod p)) ⟶
        SGA.SGA3.ExposeIX.specGrp k B) ↔
      ∀ D : HopfDual k B, HopfDual.toDual D ∈ pointDerivations k B k → D ^ p = D → D = 0 := by
  obtain ⟨e⟩ := nonempty_hom_muP_equiv k p B
  rw [e.subsingleton_congr]
  constructor
  · intro h D hD hp
    have h0 : HopfDual.toDual (0 : HopfDual k B) ∈ pointDerivations k B k := by
      rw [map_zero]
      exact Submodule.zero_mem _
    exact congrArg Subtype.val (Subsingleton.elim (⟨D, hD, hp⟩ : {D : HopfDual k B //
      HopfDual.toDual D ∈ pointDerivations k B k ∧ D ^ p = D})
      ⟨0, h0, zero_pow (Fact.out : p.Prime).ne_zero⟩)
  · intro h
    exact ⟨fun a b ↦ Subtype.ext ((h _ a.2.1 a.2.2).trans (h _ b.2.1 b.2.2).symm)⟩

end MuP

end SGA.SGA3.ExposeXVII
