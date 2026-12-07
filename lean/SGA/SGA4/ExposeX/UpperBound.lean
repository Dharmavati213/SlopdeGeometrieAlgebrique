/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.FieldExtensions
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.PuncturedSpectrumOfFractionField
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.LocallyFiniteTypeSiteGabberLocalReduction
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula

/-!
# SGA 4, Exposé X, 4.2 and 4.3: upper bounds for the cohomological dimension

Let `X` be a noetherian scheme and `ℓ` a prime that is invertible on `X`.

* 4.2: if `cd_ℓ k(y) ≤ n - 2c` for every point `y` of codimension `c`, then `cd_ℓ X ≤ n`
  (`etaleCohomologicalDimensionAt_le_of_residueField`). SGA's last sentence, about sheaves that vanish in small codimension, is
  not here.
* 4.3: if `X` is of finite type and of dimension at most `n` over a field `k`, and `ℓ ≠ char k`, then `cd_ℓ X ≤ 2n + cd_ℓ k`
  (`etaleCohomologicalDimensionAt_le_of_finiteType`).

Both have an extra hypothesis `hG`, Gabber's theorem: if `B` is a strictly henselian noetherian local domain of dimension `e > 0`, on
which `ℓ` is invertible, then `cd_ℓ (Frac B) ≤ 2e - 1` (`Scheme.FractionFieldVanishingBound`). It plays the part of SGA's
condition (ii). Stacks proves it, in the module `Topologies.Etale.LocallyFiniteTypeSiteGabberUnconditional`. We do not import this
module here, so `hG` remains a hypothesis.

`cd_ℓ` is computed with sheaves killed by a power of `ℓ`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA4.ExposeX

/-- Gabber's bound: for `n` invertible on a noetherian scheme `X`, bounds `c(x)` for the residue fields give the bound
`sup (c(x) + 2 dim 𝒪_{X,x})` for `X`. The hypothesis `hG` is explained at the top of the file. -/
theorem isTorsionVanishingBound_iSup (X : Scheme.{u}) [IsNoetherian X] {n : ℕ} (hG : Scheme.FractionFieldVanishingBound.{u} n) (hn : IsUnit (n : Γ(X, ⊤)))
    (c : X → WithBot ℕ∞) (hc : ∀ x, Scheme.IsTorsionVanishingBound (Spec (.of (X.residueField x))) n (c x)) :
    Scheme.IsTorsionVanishingBound X n (⨆ x : X, (c x + 2 * ringKrullDim (X.presheaf.stalk x))) :=
  Scheme.localToGlobalVanishingBound_of_puncturedSpectrumVanishingBound
    (Scheme.puncturedSpectrumVanishingBound_of_fractionFieldVanishingBound hG) X hn c hc

/-- X.4.2, for `ℓ` invertible on `X`: let `X` be a noetherian scheme such that `cd_ℓ k(y) + 2c ≤ n` for every point `y` of
codimension `c`. Then `cd_ℓ X ≤ n`. The hypothesis `hG` is explained at the top of the file. -/
theorem etaleCohomologicalDimensionAt_le_of_residueField (X : Scheme.{u}) [IsNoetherian X] {ℓ : ℕ}
    (hG : ∀ m, Scheme.FractionFieldVanishingBound.{u} (ℓ ^ m)) (hℓ : IsUnit (ℓ : Γ(X, ⊤))) (n : ℕ∞)
    (h : ∀ y : X, (Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of (X.residueField y))) : WithBot ℕ∞) +
      2 * ringKrullDim (X.presheaf.stalk y) ≤ n) : Scheme.etaleCohomologicalDimensionAt ℓ X ≤ n := by
  refine (Scheme.etaleCohomologicalDimensionAt_le_iff _).2 fun m ↦ ?_
  have hm : IsUnit ((ℓ ^ m : ℕ) : Γ(X, ⊤)) := by
    rw [Nat.cast_pow]
    exact hℓ.pow m
  exact (isTorsionVanishingBound_iSup X (hG m) hm _ fun x ↦
    Scheme.isTorsionVanishingBound_etaleCohomologicalDimensionAt m).mono (iSup_le h)

/-- X.4.3: let `X` be of finite type and of dimension at most `n` over a field `k`, and `ℓ ≠ char k`. Then
`cd_ℓ X ≤ 2n + cd_ℓ k`. The hypothesis `hG` is explained at the top of the file. -/
theorem etaleCohomologicalDimensionAt_le_of_finiteType (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [CompactSpace X] (n : ℕ) (hX : topologicalKrullDim X ≤ n) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0)
    (hG : ∀ m, Scheme.FractionFieldVanishingBound.{u} (ℓ ^ m)) :
    Scheme.etaleCohomologicalDimensionAt ℓ X ≤
      ((2 * n : ℕ) : ℕ∞) + Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  let φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  refine etaleCohomologicalDimensionAt_le_of_residueField X hG ?_ _ fun y ↦ ?_
  · have h₁ : IsUnit (φ (ℓ : k)) := (isUnit_iff_ne_zero.2 hℓ).map φ
    rwa [map_natCast] at h₁
  · let : Algebra k (X.residueField y) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y).hom.toAlgebra
    have h₁ := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f y
    have h₂ : topologicalKrullDimAt X y ≤ n :=
      ((iInf_le _ ⟨Set.univ, Set.mem_univ y, isOpen_univ⟩).trans
        (Topology.IsInducing.subtypeVal.topologicalKrullDim_le)).trans hX
    have h₃ := etaleCohomologicalDimensionAt_le_add_trdeg k (X.residueField y) ℓ hℓ
    rw [h₁] at h₂
    generalize Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of (X.residueField y))) = a at h₃ ⊢
    generalize Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of k)) = b at h₃ ⊢
    generalize Cardinal.toENat (Algebra.trdeg k (X.residueField y)) = t at h₂ h₃
    have h₄ : (0 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk y) := ringKrullDim_nonneg_of_nontrivial
    generalize ringKrullDim (X.presheaf.stalk y) = d at h₂ h₄ ⊢
    obtain ⟨d, rfl⟩ : ∃ e : ℕ∞, d = e := ⟨d.unbot (by rintro rfl; simp at h₄), by simp⟩
    have h₅ : t + d ≤ (n : ℕ∞) := by exact_mod_cast h₂
    have h₆ : a + 2 * d ≤ ((2 * n : ℕ) : ℕ∞) + b := by
      calc a + 2 * d ≤ b + t + 2 * d := by gcongr
        _ ≤ b + 2 * (t + d) := by
          rw [add_assoc, mul_add]
          gcongr
          exact le_mul_of_one_le_left zero_le (by norm_num)
        _ ≤ b + 2 * (n : ℕ∞) := by gcongr
        _ = ((2 * n : ℕ) : ℕ∞) + b := by push_cast; ring
    have h₇ := WithBot.coe_le_coe.2 h₆
    rw [WithBot.coe_add, WithBot.coe_mul] at h₇
    exact h₇

end SGA.SGA4.ExposeX
