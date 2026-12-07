/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalSchemeDirectImage
import SGA.SGA4.ExposeX.TorsionSheavesDefinition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.ZariskiRiemann.StalkZeroOffClosure
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.LerayVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.StrictHenselizationStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SupportedSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TrdegSupportVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.IntegralHigherDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.Induction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.DenseOpenRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.PrimaryVanishing

/-!
# SGA 4, Exposé X, 4.1: the conditions, and direct images from a point

Let `X` be a noetherian scheme, and `φ` a function on the points of `X` with values in the natural numbers. This file states the conditions of X.4.1
for sheaves killed by an integer `n` (`IsFibreBound`, `IsSupportBound`). For a point `x` and `i : Spec k(x) ⟶ X`, it describes the points at which
the sheaves `R^q i_* G` are not zero (`underlyingPoint_of_not_isZero_stalk_rightDerived`). The theorem 4.1 is in the file `CohomologyBoundByPoints`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology IsLocalRing TopologicalSpace

namespace SGA.SGA4.ExposeX

variable {X : Scheme.{u}}

/-- The point of `X` below a geometric point. -/
noncomputable abbrev underlyingPoint (s : GeometricPoint X) : X := s.hom (closedPoint s.residueField)

/-- All points at which the sheaf `F` is not zero have `φ < r`. -/
def IsSupportBound (φ : X → ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (r : ℕ) : Prop :=
  ∀ s : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb s.hom).obj F) → φ (underlyingPoint s) < r

/-- The condition (ii) of X.4.1, for sheaves killed by `n`: if `y ≠ x` is in the closure of `x`, and `s` is a geometric point over `y`, then some
`d < φ(x) - φ(y)` is a vanishing bound for `Spec k(x) ×_X Spec 𝒪^sh`, where `𝒪^sh` is the strict localization of `X` at `s`. -/
def IsFibreBound (B : BigEtaleSite.{u}) (hX : B.Contains X) (n : ℕ) (φ : X → ℕ) : Prop :=
  ∀ (x : X) (s : GeometricPoint X), x ⤳ underlyingPoint s → x ≠ underlyingPoint s → ∃ d : ℕ, d + φ (underlyingPoint s) < φ x ∧
    IsTorsionVanishingBound (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s) n d

section Helpers

/-- A filtered colimit of sheaves without cohomology in degree `q` has no cohomology in degree `q`. -/
theorem subsingleton_sheafH_of_isColimit [CompactSpace X] [QuasiSeparatedSpace X] {I : Type (u + 1)} [SmallCategory I] [IsFiltered I]
    (D : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (ι : D ⟶ (Functor.const I).obj F) (hc : IsColimit (Cocone.mk F ι)) (q : ℕ) (h : ∀ i, Subsingleton (Sheaf.H.{u + 1} (D.obj i) q)) :
    Subsingleton (Sheaf.H.{u + 1} F q) := by
  have h03Q5 := Stacks.EtaleCohomology.isIso_colimit_post_rightDerived_Γ_smallEtale.{0, u} X q D
  have hzero : IsZero (colimit (D ⋙ (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived q)) := by
    refine (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun i => ?_)
    exact ((Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).1 (h i)).eq_of_src _ _
  refine (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).2 ?_
  refine (hzero.of_iso (asIso (colimit.post D ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived q))).symm).of_iso ?_
  exact ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived q).mapIso (hc.coconePointUniqueUpToIso (colimit.isColimit D))

/-- A geometric point of `X` over `x` factors through the local scheme at `x`. -/
theorem exists_lift_fromSpecStalk (s : GeometricPoint X) (x : X) (hs : underlyingPoint s = x) :
    ∃ s' : Spec (.of s.residueField) ⟶ Spec (X.presheaf.stalk x), s' ≫ X.fromSpecStalk x = s.hom := by
  subst hs
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk s.hom⟩

/-- The stalk of `F` at a geometric point `s` over `x` is zero if the restriction of `F` to the local scheme at `x` is zero. -/
theorem isZero_stalk_of_isZero_pullback_fromSpecStalk (s : GeometricPoint X) (x : X) (hs : underlyingPoint s = x)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : IsZero ((smallEtalePullbackAb (X.fromSpecStalk x)).obj F)) :
    IsZero ((smallEtaleStalkAb s.hom).obj F) := by
  obtain ⟨s', hs'⟩ := exists_lift_fromSpecStalk s x hs
  have h := ((smallEtaleStalkAb s').map_isZero hF).of_iso ((smallEtaleStalkPullbackAbIso (X.fromSpecStalk x) s').app F).symm
  rwa [hs'] at h

/-- The stalk of an arrow at a geometric point `s` over `x` is an isomorphism if the arrow is an isomorphism on the local scheme at `x`. -/
theorem isIso_stalk_map_of_isIso_pullback_fromSpecStalk (s : GeometricPoint X) (x : X) (hs : underlyingPoint s = x)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (f : F ⟶ G) (hf : IsIso ((smallEtalePullbackAb (X.fromSpecStalk x)).map f)) :
    IsIso ((smallEtaleStalkAb s.hom).map f) := by
  obtain ⟨s', hs'⟩ := exists_lift_fromSpecStalk s x hs
  rw [← hs']
  exact (NatIso.isIso_map_iff (smallEtaleStalkPullbackAbIso (X.fromSpecStalk x) s') f).1 (Functor.map_isIso (smallEtaleStalkAb s') _)

end Helpers

section Support

variable {B : BigEtaleSite.{u}} {hX : B.Contains X} {n : ℕ} {φ : X → ℕ}

/-- The morphism `Spec k(x) ⟶ Spec 𝒪_{X, x}` is a closed immersion. -/
theorem isClosedImmersion_residue (x : X) : IsClosedImmersion (Spec.map (X.residue x)) :=
  IsClosedImmersion.spec_of_surjective _ (X.residue_surjective x)

/-- The morphism `Spec k(x) ⟶ X` is quasi-compact. -/
theorem quasiCompact_fromSpecResidueField [IsLocallyNoetherian X] (x : X) : QuasiCompact (X.fromSpecResidueField x) := by
  have := isClosedImmersion_residue x
  have := quasiCompact_fromSpecStalk x
  exact quasiCompact_comp (Spec.map (X.residue x)) (X.fromSpecStalk x)

/-- The morphism `Spec k(x) ⟶ X` is quasi-separated. -/
theorem quasiSeparated_fromSpecResidueField (x : X) : QuasiSeparated (X.fromSpecResidueField x) :=
  have : IsIso (pullback.diagonal (X.fromSpecResidueField x)) := (pullback.isIso_diagonal_iff _).2 inferInstance
  ⟨quasiCompact_of_isIso _⟩

/-- Let `i : Spec k(x) ⟶ X`. Then `R^q i_* G` is zero at `x` if `q ≥ 1`. -/
theorem isZero_stalk_rightDerived_fromSpecResidueField [IsLocallyNoetherian X] (x : X)
    (G : Sheaf (Spec (X.residueField x)).smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) (hq : 1 ≤ q) (s : GeometricPoint X)
    (hs : underlyingPoint s = x) :
    IsZero ((smallEtaleStalkAb s.hom).obj (((smallEtalePushforwardAb (X.fromSpecResidueField x)).rightDerived q).obj G)) := by
  have hc := isClosedImmersion_residue x
  refine LerayVanishing.isZero_stalk_rightDerived_comp_of_forall_isZero (Spec.map (X.residue x)) (X.fromSpecStalk x) s G q fun p hp => ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp'
  · exact isZero_stalk_of_isZero_pullback_fromSpecStalk s x hs _
      (isZero_pullback_rightDerived_fromSpecStalk x _ (q - 0) (by omega))
  · exact (smallEtaleStalkAb s.hom).map_isZero (Functor.map_isZero _
      (isZero_rightDerived_smallEtalePushforwardAb_of_isIntegralHom (Spec.map (X.residue x)) G p hp'))

/-- Let `i : Spec k(x) ⟶ X`, let `G` be a sheaf on `Spec k(x)` killed by `n`, and suppose (ii). If `R^q i_* G` is not zero at `s`, then either `s` is
over `x` and `q = 0`, or `s` is over a point `y ≠ x` in the closure of `x`, and `q < φ(x) - φ(y)`. -/
theorem underlyingPoint_of_not_isZero_stalk_rightDerived [IsLocallyNoetherian X] (h₂ : IsFibreBound B hX n φ) (x : X)
    (G : Sheaf (Spec (X.residueField x)).smallEtaleTopology AddCommGrpCat.{u + 1}) (hG : n • 𝟙 G = 0) (q : ℕ) (s : GeometricPoint X)
    (h : ¬ IsZero ((smallEtaleStalkAb s.hom).obj (((smallEtalePushforwardAb (X.fromSpecResidueField x)).rightDerived q).obj G))) :
    (underlyingPoint s = x ∧ q = 0) ∨ (x ⤳ underlyingPoint s ∧ x ≠ underlyingPoint s ∧ q + φ (underlyingPoint s) < φ x) := by
  have := quasiCompact_fromSpecResidueField x
  have := quasiSeparated_fromSpecResidueField x
  have key := isZero_stalk_rightDerived_iff_subsingleton_sheafH B hX (X.fromSpecResidueField x) s G q
  by_cases hs : underlyingPoint s = x
  · refine Or.inl ⟨hs, ?_⟩
    by_contra hq
    exact h (isZero_stalk_rightDerived_fromSpecResidueField x G q (by omega) s hs)
  · have hsp : x ⤳ underlyingPoint s := by
      by_contra hsp
      have hempty := isEmpty_strictHenselizationBaseChange_of_not_mem_closure B hX (X.fromSpecResidueField x) s (by
        rw [Scheme.range_fromSpecResidueField, Subsingleton.elim (default : Spec (.of s.residueField)) (closedPoint s.residueField)]
        exact fun h' => hsp (specializes_iff_mem_closure.2 h'))
      exact h (key.2 (subsingleton_sheafH_of_isEmpty_sheafUniverse.{u, 0} _ _))
    refine Or.inr ⟨hsp, Ne.symm hs, ?_⟩
    obtain ⟨d, hd, hb⟩ := h₂ x s hsp (Ne.symm hs)
    by_contra hlt
    refine h (key.2 (hb _ ?_ q ?_))
    · exact (forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2 (nsmul_id_obj_eq_zero _ hG)
    · exact_mod_cast (by omega : d < q)

end Support

end SGA.SGA4.ExposeX
