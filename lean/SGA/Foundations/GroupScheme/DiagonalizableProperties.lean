/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import SGA.Foundations.CommAlg.GroupAlgebra
import SGA.Foundations.GroupScheme.DiagonalizableExact
import StacksFrontier.RingTheory.Smooth.Reduced

/-!
# Properties of the diagonalizable group scheme `D_S(M)`

Let `S` be a scheme and `M` a commutative group.

* `diagonalizableGroup_hom_of_specMap`, `specMap_of_diagonalizableGroup_hom`: a property of
  morphisms which is local on the target and stable under base change holds for `D_S(M)` iff it
  holds for `Spec R[M] ⟶ Spec R`, for all `Spec R ⟶ S`.
* If `S` is nonempty: `D_S(M)` is of finite type iff it is of finite presentation iff `M` is
  finitely generated (`locallyOfFiniteType_diagonalizableGroup_iff`,
  `locallyOfFinitePresentation_diagonalizableGroup_iff`); it is finite iff `M` is finite
  (`isFinite_diagonalizableGroup_iff`), and then its rank is the order of `M`; it is integral iff
  `M` is a torsion group (`isIntegralHom_diagonalizableGroup_iff`); it is the unit group iff `M` is
  trivial (`isIso_diagonalizableGroup_iff`); it is smooth iff `M` is finitely generated and the
  order of its torsion subgroup is nonzero in all residue fields of `S`
  (`smooth_diagonalizableGroup_iff`).

## References

* SGA 3, Exposé VIII, 2.1 and 3.5.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {M : Type u} [CommGroup M]

section Transfer

/-- The base change of `D_S(M)` to an affine scheme `Spec R` is `Spec R[M]`. -/
noncomputable def pullbackDiagonalizableGroupIsoSpec {R : CommRingCat.{u}} (f : Spec R ⟶ S) :
    (Over.pullback f).obj (diagonalizableGroup S M) ≅ specMonoidAlgebra R M :=
  (Grp.forget _).mapIso
    (baseChangeDiagonalizableGroupIso (M := M) f ≪≫ diagonalizableGroupSpecIso R)

/-- A morphism property of `D_S(M)` which is stable under base change holds for
`Spec R[M] ⟶ Spec R`. -/
lemma specMap_of_diagonalizableGroup_hom (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.RespectsIso] (h : P (diagonalizableGroup S M).hom)
    {R : CommRingCat.{u}} (f : Spec R ⟶ S) :
    P (Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R M)))) := by
  let e := pullbackDiagonalizableGroupIsoSpec (M := M) f
  have h1 : P ((Over.pullback f).obj (diagonalizableGroup S M)).hom := P.pullback_snd _ _ h
  have h2 : e.inv.left ≫ ((Over.pullback f).obj (diagonalizableGroup S M)).hom =
    (specMonoidAlgebra R M).hom := Over.w e.inv
  have : P (specMonoidAlgebra R M).hom := by
    rw [← h2]
    exact (P.cancel_left_of_respectsIso e.inv.left _).mpr h1
  exact this

/-- A morphism property which is local on the target holds for `D_S(M)` if it holds for
`Spec R[M] ⟶ Spec R`, for all affine open subsets `Spec R` of `S`. -/
lemma diagonalizableGroup_hom_of_specMap (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P]
    (h : ∀ (R : CommRingCat.{u}) (f : Spec R ⟶ S), IsOpenImmersion f →
      P (Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R M))))) :
    P (diagonalizableGroup S M).hom := by
  refine IsZariskiLocalAtTarget.of_openCover (𝒰 := S.affineCover) fun i ↦ ?_
  let f := S.affineCover.f i
  let e := pullbackDiagonalizableGroupIsoSpec (M := M) f
  have h2 : e.hom.left ≫ (specMonoidAlgebra _ M).hom =
      ((Over.pullback f).obj (diagonalizableGroup S M)).hom := Over.w e.hom
  change P ((Over.pullback f).obj (diagonalizableGroup S M)).hom
  rw [← h2]
  exact (P.cancel_left_of_respectsIso e.hom.left _).mpr (h _ f (S.affineCover.map_prop i))

end Transfer

/-- The torsion subgroup of a finitely generated commutative group is finite. -/
lemma finite_torsion_of_fg (M : Type*) [CommGroup M] [Group.FG M] :
    Finite (CommGroup.torsion M) := by
  have : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T : Submodule ℤ (Additive M) := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup
    (CommGroup.torsion M))
  have hT : Module.Finite ℤ T := inferInstance
  have hF : Group.FG (CommGroup.torsion M) := by
    have : AddGroup.FG T := Module.Finite.iff_addGroup_fg.mp hT
    exact (GroupFG.iff_add_fg).mpr this
  exact CommGroup.finite_of_fg_isMulTorsion _ (CommMonoid.torsion.isMulTorsion (G := M))

section Nonempty

variable (S M)

/-- If `S` is nonempty, a property of `D_S(M)` stable under base change holds for
`Spec κ[M] ⟶ Spec κ`, for some field `κ`. -/
lemma exists_field_specMap [Nonempty S] (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.RespectsIso] (h : P (diagonalizableGroup S M).hom) :
    ∃ (K : Type u) (_ : Field K),
      P (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) :=
  ⟨S.residueField (Classical.arbitrary S), inferInstance,
    specMap_of_diagonalizableGroup_hom P h (S.fromSpecResidueField (Classical.arbitrary S))⟩

/-- If `M` is finitely generated, `D_S(M)` is locally of finite presentation over `S`. -/
instance locallyOfFinitePresentation_diagonalizableGroup [Group.FG M] :
    LocallyOfFinitePresentation (diagonalizableGroup S M).hom := by
  have : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv (R := ℤ)).symm
  have : Algebra.FinitePresentation (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) :=
    LocallyOfFinitePresentation.SpecMap_iff _ |>.mpr
      (RingHom.finitePresentation_algebraMap.mpr this)
  exact MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _ h

/-- If `S` is nonempty, `D_S(M)` is of finite type over `S` iff `M` is finitely generated
(SGA 3 VIII 2.1 b)). -/
theorem locallyOfFiniteType_diagonalizableGroup_iff [Nonempty S] :
    LocallyOfFiniteType (diagonalizableGroup S M).hom ↔ Group.FG M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨K, _, hK⟩ := exists_field_specMap S M @LocallyOfFiniteType h
  have : Algebra.FiniteType K (MonoidAlgebra K M) :=
    RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hK)
  exact (MonoidAlgebra.finiteType_iff_group_fg (R := K)).mp this

/-- If `S` is nonempty, `D_S(M)` is of finite presentation over `S` iff `M` is finitely generated
(SGA 3 VIII 2.1 b)). -/
theorem locallyOfFinitePresentation_diagonalizableGroup_iff [Nonempty S] :
    LocallyOfFinitePresentation (diagonalizableGroup S M).hom ↔ Group.FG M :=
  ⟨fun _ ↦ (locallyOfFiniteType_diagonalizableGroup_iff S M).mp inferInstance,
    fun _ ↦ inferInstance⟩

/-- If `M` is finite, `D_S(M)` is finite over `S`. -/
instance isFinite_diagonalizableGroup [Finite M] : IsFinite (diagonalizableGroup S M).hom := by
  have h : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) :=
    IsFinite.SpecMap_iff _ |>.mpr
      (RingHom.finite_algebraMap.mpr (MonoidAlgebra.moduleFinite_iff.mpr ‹_›))
  exact MorphismProperty.pullback_snd (P := @IsFinite) _ _ h

/-- If `S` is nonempty, `D_S(M)` is finite over `S` iff `M` is finite (SGA 3 VIII 2.1 c)). -/
theorem isFinite_diagonalizableGroup_iff [Nonempty S] :
    IsFinite (diagonalizableGroup S M).hom ↔ Finite M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨K, _, hK⟩ := exists_field_specMap S M @IsFinite h
  exact MonoidAlgebra.moduleFinite_iff.mp
    (RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hK))

/-- If `M` is finite, the rank of `D_S(M)` over `S` is the number of elements of `M`
(SGA 3 VIII 2.1 c)). -/
theorem finrank_diagonalizableGroup [Finite M] (s : S) :
    (diagonalizableGroup S M).hom.finrank s = Nat.card M := by
  have : Module.Finite (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M) :=
    MonoidAlgebra.moduleFinite_iff.mpr ‹_›
  have hF : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hI : IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this)
  refine (Scheme.Hom.finrank_pullback_snd (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) (toSpecULiftInt S) s).trans ?_
  refine (Scheme.Hom.finrank_SpecMap_algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)
    _).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, MonoidAlgebra.finrank_eq]
  rfl

/-- If `M` is a torsion group, `D_S(M)` is integral over `S`. -/
theorem isIntegralHom_diagonalizableGroup (hM : IsMulTorsion M) :
    IsIntegralHom (diagonalizableGroup S M).hom := by
  have h : IsIntegralHom (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) :=
    IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr (MonoidAlgebra.isIntegral_iff.mpr hM))
  exact MorphismProperty.pullback_snd (P := @IsIntegralHom) _ _ h

/-- If `S` is nonempty, `D_S(M)` is integral over `S` iff `M` is a torsion group
(SGA 3 VIII 2.1 c')). -/
theorem isIntegralHom_diagonalizableGroup_iff [Nonempty S] :
    IsIntegralHom (diagonalizableGroup S M).hom ↔ IsMulTorsion M := by
  refine ⟨fun h ↦ ?_, fun h ↦ isIntegralHom_diagonalizableGroup S M h⟩
  obtain ⟨K, _, hK⟩ := exists_field_specMap S M @IsIntegralHom h
  exact MonoidAlgebra.isIntegral_iff.mp
    (algebraMap_isIntegral_iff.mp (IsIntegralHom.SpecMap_iff.mp hK))

/-- If `S` is nonempty, `D_S(M)` is the unit group iff `M` is trivial (SGA 3 VIII 2.1 d)). -/
theorem isIso_diagonalizableGroup_iff [Nonempty S] :
    IsIso (diagonalizableGroup S M).hom ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : IsFinite (diagonalizableGroup S M).hom := inferInstance
    have : Finite M := (isFinite_diagonalizableGroup_iff S M).mp this
    have h1 := finrank_diagonalizableGroup S M (Classical.arbitrary S)
    rw [((Scheme.Hom.isIso_iff_finrank_eq _).mp h)] at h1
    exact (Nat.card_eq_one_iff_unique.mp h1.symm).1
  · have : Finite M := inferInstance
    have : Unique M := ⟨⟨1⟩, fun _ ↦ Subsingleton.elim _ _⟩
    refine (Scheme.Hom.isIso_iff_finrank_eq _).mpr (funext fun s ↦ ?_)
    rw [finrank_diagonalizableGroup, Nat.card_unique]
    rfl

variable {S} in
/-- A natural number which is nonzero in the residue fields of `S` is invertible in `R`, if there is
a morphism `Spec R ⟶ S`. -/
lemma isUnit_natCast_of_residueField {R : CommRingCat.{u}} (f : Spec R ⟶ S) {n : ℕ}
    (h : ∀ s : S, (n : S.residueField s) ≠ 0) : IsUnit (n : R) := by
  by_contra hn
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
  let K : CommRingCat.{u} := .of (R ⧸ m)
  let : Field K := Ideal.Quotient.field m
  let g : Spec K ⟶ S := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ f
  let x : Spec K := (⊥ : PrimeSpectrum K)
  have h1 : (n : K) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rwa [map_natCast] at this
  refine h (g x) ((g.residueFieldMap x).hom.injective ?_)
  have := congrArg ((Scheme.ΓSpecIso K).inv ≫ (Spec K).Γevaluation x).hom h1
  rwa [map_natCast, map_zero] at this ⊢

/-- If `M` is finitely generated and the order of its torsion subgroup is nonzero in all residue
fields of `S`, then `D_S(M)` is smooth over `S` (SGA 3 VIII 2.1 e)). -/
theorem smooth_diagonalizableGroup [Group.FG M]
    (h : ∀ s : S, (Nat.card (CommGroup.torsion M) : S.residueField s) ≠ 0) :
    Smooth (diagonalizableGroup S M).hom := by
  refine diagonalizableGroup_hom_of_specMap (S := S) (M := M) @Smooth fun R f _ ↦ ?_
  have hu : IsUnit (Nat.card (CommGroup.torsion M) : R) :=
    isUnit_natCast_of_residueField f h
  have hfs : Algebra.FormallySmooth R (MonoidAlgebra R M) :=
    MonoidAlgebra.formallySmooth_of_fg fun m hm ↦ by
      refine isUnit_of_dvd_unit ?_ hu
      have : orderOf (⟨m, hm⟩ : CommGroup.torsion M) ∣ Nat.card (CommGroup.torsion M) :=
        orderOf_dvd_natCard _
      rw [← Subgroup.orderOf_coe] at this
      exact Nat.cast_dvd_cast this
  have hfp : Algebra.FinitePresentation R (MonoidAlgebra R M) :=
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff _).mp
      (specMap_of_diagonalizableGroup_hom @LocallyOfFinitePresentation
        (locallyOfFinitePresentation_diagonalizableGroup S M) f))
  have : Algebra.Smooth R (MonoidAlgebra R M) := ⟨hfs, hfp⟩
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr this)

/-- If `S` is nonempty, `D_S(M)` is smooth over `S` iff `M` is finitely generated and the order of
its torsion subgroup is nonzero in all residue fields of `S` (SGA 3 VIII 2.1 e)). -/
theorem smooth_diagonalizableGroup_iff [Nonempty S] :
    Smooth (diagonalizableGroup S M).hom ↔ Group.FG M ∧
      ∀ s : S, (Nat.card (CommGroup.torsion M) : S.residueField s) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ smooth_diagonalizableGroup S M h⟩
  have hfg : Group.FG M :=
    (locallyOfFinitePresentation_diagonalizableGroup_iff S M).mp inferInstance
  refine ⟨hfg, fun s ↦ ?_⟩
  let K := S.residueField s
  have hK := specMap_of_diagonalizableGroup_hom @Smooth h (S.fromSpecResidueField s)
  have : Algebra.Smooth K (MonoidAlgebra K M) :=
    RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hK)
  have : _root_.IsReduced (MonoidAlgebra K M) := Algebra.isReduced_of_smooth K _
  intro h0
  have hfin : Finite (CommGroup.torsion M) := finite_torsion_of_fg M
  obtain ⟨p, hp⟩ := CharP.exists K
  have hdvd := (CharP.cast_eq_zero_iff K p _).mp h0
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact Nat.card_pos.ne' (Nat.eq_zero_of_zero_dvd hdvd)
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp0⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  refine MonoidAlgebra.orderOf_ne_zero_of_isReduced (k := K) (m := (x : M)) x.2 ?_
  rw [Subgroup.orderOf_coe, hx, CharP.cast_eq_zero]

end Nonempty

end AlgebraicGeometry
