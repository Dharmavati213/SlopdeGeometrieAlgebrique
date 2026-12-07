/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieCotangent
import StacksFrontier.AlgebraicGeometry.Descent.SmoothAlgebra
import StacksFrontier.RingTheory.RegularRing.Defs
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

/-!
# The dimension of the Lie algebra of a smooth affine group

Let `k` be a field and `C` a commutative Hopf algebra over `k` that is smooth over `k` and a domain: `G = Spec C` is a smooth
irreducible affine group. Its Lie algebra is the space of derivations at the unit `C → k` (`pointDerivations k C k`).

* `HopfTangent.toLocalCotangent_bijective`: let `I` be the augmentation ideal (the functions that vanish at the unit) and
  `L = C_I` the local ring at the unit, with maximal ideal `𝔪`. The natural map `I/I² → 𝔪/𝔪²` is bijective.
* `HopfTangent.finrank_pointDerivations_eq_ringKrullDim`: `dim_k Lie(G) = dim C`, the Krull dimension of `C`.

The proof: `C` is a regular ring (a smooth algebra over a field is regular, from Stacks), so `L` is a regular local ring and
`dim 𝔪/𝔪² = dim L`; and `dim L = dim C` for a domain of finite type over a field (Stacks 00P0). The derivations at the unit
are the dual of `I/I²` (`pointDerivationsEquivCotangent`).

## References

* SGA 3, Exposé II, 3.3 and 4.11; Exposé VI_B, 1.3.
-/

universe u

open IsLocalRing

namespace HopfTangent

variable (k : Type u) [Field k] (C : Type u) [CommRing C] [HopfAlgebra k C]

/-- The counit `C → k` is surjective. -/
lemma counit_surjective : Function.Surjective (Bialgebra.counitAlgHom k C) := fun r ↦
  ⟨algebraMap k C r, Bialgebra.counit_algebraMap r⟩

/-- The augmentation ideal is maximal: it is the kernel of the counit `C → k`. -/
instance isMaximal_augmentationIdeal : (augmentationIdeal k C).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (counit_surjective k C)

/-- An element outside the augmentation ideal has a nonzero value at the unit. -/
lemma counit_ne_zero {s : C} (hs : s ∉ augmentationIdeal k C) : Coalgebra.counit (R := k) s ≠ 0 :=
  fun h ↦ hs (mem_augmentationIdeal.mpr h)

/-- The local ring of `Spec C` at the unit. -/
abbrev LocalRingAtUnit : Type u := Localization.AtPrime (augmentationIdeal k C)

lemma le_comap_maximalIdeal :
    augmentationIdeal k C ≤ (maximalIdeal (LocalRingAtUnit k C)).comap
      (IsScalarTower.toAlgHom k C (LocalRingAtUnit k C)) := fun x hx ↦
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalRingAtUnit k C) (augmentationIdeal k C) x).mpr hx

/-- The map `I/I² → 𝔪/𝔪²` from the augmentation ideal to the maximal ideal of the local ring at the unit. -/
noncomputable def toLocalCotangent :
    (augmentationIdeal k C).Cotangent →ₗ[k] CotangentSpace (LocalRingAtUnit k C) :=
  Ideal.mapCotangent (augmentationIdeal k C) (maximalIdeal (LocalRingAtUnit k C))
    (IsScalarTower.toAlgHom k C (LocalRingAtUnit k C)) (le_comap_maximalIdeal k C)

lemma toLocalCotangent_surjective : Function.Surjective (toLocalCotangent k C) := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ z
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.mk'_surjective (augmentationIdeal k C).primeCompl (y : LocalRingAtUnit k C)
  change IsLocalization.mk' (LocalRingAtUnit k C) a s = (y : LocalRingAtUnit k C) at ha
  have haI : a ∈ augmentationIdeal k C := by
    have hy := y.2
    rw [← ha] at hy
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff (LocalRingAtUnit k C) (augmentationIdeal k C) a s).mp hy
  set c : k := Coalgebra.counit (R := k) (s : C) with hc
  have hc0 : c ≠ 0 := counit_ne_zero k C s.2
  refine ⟨c⁻¹ • (augmentationIdeal k C).toCotangent ⟨a, haI⟩, ?_⟩
  rw [map_smul, toLocalCotangent, Ideal.mapCotangent_toCotangent]
  rw [← LinearMap.map_smul_of_tower, Ideal.toCotangent_eq]
  -- `c⁻¹ a - a / s = (a / s) · c⁻¹ (s - c)`, a product of two elements of `𝔪`
  have hs1 : algebraMap C (LocalRingAtUnit k C) ((s : C) - algebraMap k C c) ∈ maximalIdeal (LocalRingAtUnit k C) :=
    le_comap_maximalIdeal k C (subCounit (R := k) (s : C)).2
  have hinv : algebraMap k (LocalRingAtUnit k C) c⁻¹ * algebraMap k (LocalRingAtUnit k C) c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
  have key : ((c⁻¹ • (⟨algebraMap C (LocalRingAtUnit k C) a, le_comap_maximalIdeal k C haI⟩ :
        maximalIdeal (LocalRingAtUnit k C)) : maximalIdeal (LocalRingAtUnit k C)) : LocalRingAtUnit k C) - (y : _) =
      (y : LocalRingAtUnit k C) * (algebraMap k (LocalRingAtUnit k C) c⁻¹ *
        algebraMap C (LocalRingAtUnit k C) ((s : C) - algebraMap k C c)) := by
    change c⁻¹ • algebraMap C (LocalRingAtUnit k C) a - (y : _) = _
    rw [Algebra.smul_def, map_sub, ← IsScalarTower.algebraMap_apply,
      ← IsLocalization.mk'_spec (LocalRingAtUnit k C) a s, ha]
    linear_combination (y : LocalRingAtUnit k C) * hinv
  have hmem : (y : LocalRingAtUnit k C) * (algebraMap k (LocalRingAtUnit k C) c⁻¹ *
      algebraMap C (LocalRingAtUnit k C) ((s : C) - algebraMap k C c)) ∈ maximalIdeal (LocalRingAtUnit k C) ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul y.2 (Ideal.mul_mem_left _ _ hs1)
  rw [← key] at hmem
  exact hmem

lemma toLocalCotangent_injective : Function.Injective (toLocalCotangent k C) := by
  set I := augmentationIdeal k C
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  rw [toLocalCotangent, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hz
  rw [Ideal.toCotangent_eq_zero]
  change algebraMap C (LocalRingAtUnit k C) x ∈ maximalIdeal (LocalRingAtUnit k C) ^ 2 at hz
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at hz
  obtain ⟨⟨y, s⟩, hys⟩ := (IsLocalization.mem_map_algebraMap_iff I.primeCompl (LocalRingAtUnit k C)).mp hz
  rw [← map_mul] at hys
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists I.primeCompl (LocalRingAtUnit k C)).mp hys
  have hu : (t : C) * s ∉ I := I.primeCompl.mul_mem t.2 s.2
  have hux : ((t : C) * s) * (x : C) ∈ I ^ 2 := by
    rw [show ((t : C) * s) * (x : C) = t * (x * s) by ring, ht]
    exact Ideal.mul_mem_left _ _ y.2
  -- `I²` is primary, since its radical `I` is maximal
  have hrad : (I ^ 2).radical = I := by
    rw [Ideal.radical_pow I two_ne_zero, (isMaximal_augmentationIdeal k C).isPrime.radical]
  have hprim : (I ^ 2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by
    rw [hrad]
    exact isMaximal_augmentationIdeal k C)
  refine (hprim.mem_or_mem hux).resolve_right fun h ↦ hu ?_
  rwa [Submodule.colon_univ, hrad] at h

lemma toLocalCotangent_bijective : Function.Bijective (toLocalCotangent k C) :=
  ⟨toLocalCotangent_injective k C, toLocalCotangent_surjective k C⟩

/-- The residue field of `C` at the unit is `k`. -/
lemma algebraMap_residueField_bijective :
    Function.Bijective (algebraMap k (ResidueField (LocalRingAtUnit k C))) := by
  set I := augmentationIdeal k C
  have h1 : Function.Bijective (algebraMap k (C ⧸ I)) := by
    refine ⟨(algebraMap k (C ⧸ I)).injective, fun z ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Coalgebra.counit (R := k) a, ?_⟩
    rw [IsScalarTower.algebraMap_apply k C (C ⧸ I), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
    have h := (subCounit (R := k) a).2
    rw [← neg_mem_iff, neg_sub]
    exact h
  have h2 := I.bijective_algebraMap_quotient_residueField
  rw [IsScalarTower.algebraMap_eq k (C ⧸ I) (ResidueField (LocalRingAtUnit k C)), RingHom.coe_comp]
  exact h2.comp h1

/-- Over the residue field `k`, the dimension of `𝔪/𝔪²` over `k` and over the residue field agree. -/
lemma finrank_cotangentSpace :
    Module.finrank k (CotangentSpace (LocalRingAtUnit k C)) =
      Module.finrank (ResidueField (LocalRingAtUnit k C)) (CotangentSpace (LocalRingAtUnit k C)) := by
  have : IsScalarTower k (ResidueField (LocalRingAtUnit k C)) (CotangentSpace (LocalRingAtUnit k C)) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ by
      rw [IsScalarTower.algebraMap_apply k (LocalRingAtUnit k C) (ResidueField (LocalRingAtUnit k C)),
        algebraMap_smul (ResidueField (LocalRingAtUnit k C)), algebraMap_smul (LocalRingAtUnit k C)]
  have h1 : Module.finrank k (ResidueField (LocalRingAtUnit k C)) = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId k _) (algebraMap_residueField_bijective k C)).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  rw [← Module.finrank_mul_finrank k (ResidueField (LocalRingAtUnit k C)), h1, one_mul]

/-- II 3.3 and VI_B 1.3, for an affine group over a field: if `C` is smooth over `k` and a domain (`G = Spec C` smooth and
irreducible), then the Lie algebra of `G`, the derivations at the unit `C → k`, has dimension `dim C`. -/
theorem finrank_pointDerivations_eq_ringKrullDim [Algebra.Smooth k C] [IsDomain C] :
    (Module.finrank k (pointDerivations k C k) : WithBot ℕ∞) = ringKrullDim C := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have : IsRegularRing C := Stacks.RingTheory.SmoothDescent.isRegularRing_of_smooth k C
  have hreg : IsRegularLocalRing (LocalRingAtUnit k C) :=
    IsRegularRing.isRegularLocalRing_of_isLocalization (augmentationIdeal k C) (LocalRingAtUnit k C)
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace (LocalRingAtUnit k C)).mp hreg
  have h2 := ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg k C (FractionRing C)
  rw [h2.1, ← h2.2 (augmentationIdeal k C) (LocalRingAtUnit k C), ← h1, ← finrank_cotangentSpace,
    (pointDerivationsEquivCotangent (R := k) (A := C) (B := k)).finrank_eq, Subspace.dual_finrank_eq,
    (LinearEquiv.ofBijective _ (toLocalCotangent_bijective k C)).finrank_eq]

end HopfTangent
