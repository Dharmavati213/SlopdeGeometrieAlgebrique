/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthSmoothBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FieldExtensionBaseChange

/-!
# SGA 2, XIV.1: étale depth and extensions of the base field

Let `S` be a scheme over a field `k`, and `X = S ×_k L` for a field `L` that contains `k`. Let `U` be a retrocompact open
subset of `S`, and `K` a complex of abelian étale sheaves on `S`, with degrees bounded below. Suppose that its cohomology
sheaves are torsion, of orders which are not zero in `k`.

`hasEtaleDepthComplex_inverseImage_iff_of_field`: the inverse image of `K` on `X` has the same depth as `K`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- Torsion of orders invertible in `k` is prime to the characteristic of `k`. -/
theorem isPrimeToCharacteristicTorsion_of_hasTorsionOrdersInvertibleOn {k : Type u} [Field k] {Y : Scheme.{u}}
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (hF : HasTorsionOrdersInvertibleOn (Spec (.of k)) F) :
    Stacks.Torsion.IsPrimeToCharacteristicTorsion Y.smallEtaleTopology (ringExpChar k) F := by
  intro V y
  obtain ⟨R, hR, hk⟩ := hF V y
  refine ⟨R, hR, fun Z g hg ↦ ?_⟩
  obtain ⟨n, ⟨hn, hu⟩, hy⟩ := hk Z g hg
  refine ⟨n, hn, ?_, hy⟩
  have hu' : IsUnit (n : k) := by
    have h₁ := hu.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    rwa [map_natCast] at h₁
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · rw [ringExpChar, max_eq_left hp.one_le]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).2 ((CharP.isUnit_natCast_iff hp).1 hu')).symm
  · rw [ringExpChar, hp]
    exact Nat.coprime_one_right n

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- Direct images commute with an extension of the base field (Stacks 0F1C), in the unbounded derived categories. -/
theorem isIso_etaleAbelianDerivedBaseChange_of_field {S X V W : Scheme.{u}} {s : S ⟶ Spec (.of k)} {f : X ⟶ S}
    {x : X ⟶ Spec (.of L)} (sq : IsPullback x f (Spec.map (CommRingCat.ofHom (algebraMap k L))) s)
    {j : V ⟶ S} {i : W ⟶ X} {h : W ⟶ V} (sqj : IsPullback i h f j) (w : h ≫ j = i ≫ f)
    [QuasiCompact j] [QuasiSeparated j] (M : EtaleDerived V) {a : ℤ} (hM : M.IsGE a)
    (ht : HasInvertibleTorsion (Spec (.of k)) M) :
    IsIso ((etaleAbelianDerivedBaseChange.{u, 0} j f h i w).app M) :=
  isIso_unboundedBaseChange j f h i w M hM fun E he ↦
    FieldExtensionBaseChange.isIso_of_isPullback k L s (j ≫ s) j rfl smoothLimitBaseChange_holds sq
      (sqj.paste_horiz sq) i rfl w.symm E fun q ↦ he.elim fun e ↦
        isPrimeToCharacteristicTorsion_of_hasTorsionOrdersInvertibleOn (ht.homology_plus e q)

variable {S X : Scheme.{u}} {s : S ⟶ Spec (.of k)} {f : X ⟶ S} {x : X ⟶ Spec (.of L)} {U : S.Opens}
  {K : EtaleDerived S}

/-- Direct images from a retrocompact open subset commute with an extension of the base field. -/
theorem commutesWithOpenDirectImage_of_field (sq : IsPullback x f (Spec.map (CommRingCat.ofHom (algebraMap k L))) s)
    [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion (Spec (.of k)) K) :
    CommutesWithOpenDirectImage U K f :=
  have : QuasiSeparated U.ι := quasiSeparated_of_isOpenImmersion U.ι
  isIso_etaleAbelianDerivedBaseChange_of_field sq (isPullback_morphismRestrict f U).flip
    (isPullback_morphismRestrict f U).w ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K)
    (isGE_derivedInverseImage U.ι K a hK) (HasInvertibleTorsion.inverseImage (𝟙 _) U.ι ht)

/-- An extension of the base field does not change the depth. -/
theorem hasEtaleDepthComplex_inverseImage_iff_of_field
    (sq : IsPullback x f (Spec.map (CommRingCat.ofHom (algebraMap k L))) s)
    [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion (Spec (.of k)) K) {n : ℤ} :
    HasEtaleDepthComplex (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) n ↔
      HasEtaleDepthComplex U K n :=
  have : Surjective f := MorphismProperty.of_isPullback sq inferInstance
  (commutesWithOpenDirectImage_of_field sq hK ht).hasEtaleDepthComplex_iff

end SGA.SGA2.ExposeXIV
