/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Weil conjectures in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/Topology/Sheaves/Cohomology/HomotopyInvariance.lean
-- They were changed for this repository.
import Weil.AlgebraicGeometry.ComplexPoints.AnalyticSpace
import SGA.Foundations.Topology.SheafCohomologyFibration

/-!
# Homotopy invariance for spaces in `Type 1`

The Weil library proves that cohomology with constant coefficients is homotopy invariant, for spaces and groups
in `Type 0`. Étale sheaves on a scheme in `Type 0` have values in `Type 1`, so here the same is proved for
spaces in `Type 1` and small groups in `Type 1`, in the same way: the interval is acyclic by the case of
`Type 0`.

* `TopCat.SheafH.hULiftAddEquiv`: `Hⁿ(T, M) = Hⁿ(ULift T, ULift M)`.
* `TopCat.SheafH.constantCohomologyPullback_eq_of_homotopic`: homotopic maps induce the same map.
* `TopCat.SheafH.prodInvariant`: a contractible factor does not change the cohomology.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology Topology unitInterval

namespace TopCat.SheafH

noncomputable section

/-- The cohomology of a constant sheaf does not change when space and group move to `Type 1`. -/
def hULiftAddEquiv (T : Type) [TopologicalSpace T] (M : AddCommGrpCat.{0}) (n : ℕ) :
    CategoryTheory.Sheaf.H.{0} ((constantSheaf (Opens.grothendieckTopology (TopCat.of T))
      AddCommGrpCat.{0}).obj M) n ≃+
    CategoryTheory.Sheaf.H.{1} ((cst.{1} (TopCat.of (ULift.{1} T))).obj
      (AddCommGrpCat.uliftFunctor.{1, 0}.obj M)) n :=
  letI := IsGrothendieckAbelian.hasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of T)) AddCommGrpCat.{0})
  letI := IsGrothendieckAbelian.hasExt.{1}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of T)) AddCommGrpCat.{1})
  (TopCat.constantSheafHULiftAddEquiv.{0, 1, 1} (TopCat.of T) M n).trans
    (TopCat.constantSheafHULiftSpaceAddEquiv.{1} T _ n)

/-- A small group in `Type 1` comes from `Type 0`. -/
theorem exists_iso_uliftFunctor (A : AddCommGrpCat.{1}) [Small.{0} A] :
    ∃ M : AddCommGrpCat.{0}, Nonempty (AddCommGrpCat.uliftFunctor.{1, 0}.obj M ≅ A) :=
  ⟨AddCommGrpCat.of (Shrink.{0} A), ⟨AddEquiv.toAddCommGrpIso
    (X := AddCommGrpCat.of (ULift.{1} (Shrink.{0} A))) (Y := A)
    (AddEquiv.ulift.trans (Shrink.addEquiv (α := A)))⟩⟩

/-- The cohomology of `ULift T` with small constant coefficients vanishes if that of `T` does. -/
theorem subsingleton_H_ulift (T : Type) [TopologicalSpace T] (A : AddCommGrpCat.{1}) [Small.{0} A] (n : ℕ)
    (h : ∀ M : AddCommGrpCat.{0}, Subsingleton (CategoryTheory.Sheaf.H.{0}
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of T)) AddCommGrpCat.{0}).obj M) n)) :
    Subsingleton (CategoryTheory.Sheaf.H.{1} ((cst.{1} (TopCat.of (ULift.{1} T))).obj A) n) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_uliftFunctor A
  have h1 := (hULiftAddEquiv T M n).symm.toEquiv.subsingleton
  exact (Equiv.ofBijective _ (constant_map_bijective e n)).symm.subsingleton

/-- The interval as a space in `Type 1`. -/
abbrev interval : TopCat.{1} := TopCat.of (ULift.{1} I)

theorem subsingleton_H_interval (A : AddCommGrpCat.{1}) [Small.{0} A] (n : ℕ) (hn : 0 < n) :
    Subsingleton (CategoryTheory.Sheaf.H.{1}
      ((cst.{1} interval).obj A) n) :=
  subsingleton_H_ulift I A n fun M => unitInterval.subsingleton_H_constantSheaf M n hn

/-- The cylinder on a space in `Type 1`. -/
abbrev cyl (X : TopCat.{1}) : TopCat.{1} := TopCat.of (ULift.{1} I × X)

/-- The projection of the cylinder. -/
def cylProj (X : TopCat.{1}) : cyl X ⟶ X := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The inclusion of `X` in the cylinder at the level `t`. -/
def cylIncl (X : TopCat.{1}) (t : I) : X ⟶ cyl X :=
  TopCat.ofHom ⟨fun x => (⟨t⟩, x), by fun_prop⟩

theorem cylIncl_proj (X : TopCat.{1}) (t : I) : cylIncl X t ≫ cylProj X = 𝟙 X := rfl

theorem isSeparatedMap_cylProj (X : TopCat.{1}) : IsSeparatedMap ((cylProj X).hom : cyl X → X) := by
  rintro ⟨t, x⟩ ⟨s, x'⟩ (h : x = x') hne
  subst h
  have hts : t ≠ s := fun h => hne (by rw [h])
  obtain ⟨u, v, hu, hv, htu, hsv, huv⟩ := t2_separation hts
  refine ⟨u ×ˢ Set.univ, v ×ˢ Set.univ, hu.prod isOpen_univ, hv.prod isOpen_univ, ⟨htu, True.intro⟩,
    ⟨hsv, True.intro⟩, ?_⟩
  exact Set.disjoint_left.2 fun a ha hb => Set.disjoint_left.1 huv ha.1 hb.1

/-- The fibre of the cylinder is the interval. -/
def cylFiberHomeomorph (X : TopCat.{1}) (x : X) :
    TopologicalSpace.ProperBaseChange.fiber (cylProj X) x ≃ₜ interval where
  toFun z := z.1.1
  invFun t := ⟨(t, x), rfl⟩
  left_inv z := by
    obtain ⟨⟨t, y⟩, hy⟩ := z
    have : y = x := hy
    subst this
    rfl
  right_inv t := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem hasAcyclicFibers_cylProj (X : TopCat.{1}) (A : AddCommGrpCat.{1}) [Small.{0} A] :
    HasAcyclicFibers (cylProj X)
      ((cst.{1} (cyl X)).obj A) := by
  intro x q hq
  let i := Stacks.subsetInclusion (cyl X)
    (TopologicalSpace.ProperBaseChange.fiber (cylProj X) x)
  let φ : TopCat.of (TopologicalSpace.ProperBaseChange.fiber (cylProj X) x) ≅ interval :=
    TopCat.isoOfHomeo (cylFiberHomeomorph X x)
  have h1 := subsingleton_H_interval A q hq
  have h2 := (constantCohomologyPullback_bijective_of_iso φ A q).2
  have h3 := (sheafH_map_bijective ((constantSheafIsoPullback i).hom.app A) q).2
  constructor
  intro a b
  obtain ⟨a', rfl⟩ := h3 a
  obtain ⟨b', rfl⟩ := h3 b
  obtain ⟨a'', rfl⟩ := h2 a'
  obtain ⟨b'', rfl⟩ := h2 b'
  rw [Subsingleton.elim a'' b'']

theorem constantCohomologyPullback_cylProj_bijective (X : TopCat.{1})
    (A : AddCommGrpCat.{1}) [Small.{0} A] (n : ℕ) :
    Function.Bijective (constantCohomologyPullback (cylProj X) A n) :=
  constantCohomologyPullback_bijective_of_isProperMap (isProperMap_snd_of_compactSpace)
    (isSeparatedMap_cylProj X)
    (fun x => have : ConnectedSpace interval :=
        (Homeomorph.ulift (X := I)).symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
      (cylFiberHomeomorph X x).symm.surjective.connectedSpace
      (cylFiberHomeomorph X x).symm.continuous)
    A (hasAcyclicFibers_cylProj X A) n

theorem constantCohomologyPullback_cylIncl_eq (X : TopCat.{1}) (A : AddCommGrpCat.{1}) [Small.{0} A]
    (n : ℕ) (s t : I) :
    constantCohomologyPullback (cylIncl X s) A n = constantCohomologyPullback (cylIncl X t) A n := by
  ext y
  obtain ⟨z, rfl⟩ := (constantCohomologyPullback_cylProj_bijective X A n).2 y
  rw [← constantCohomologyPullback_comp, ← constantCohomologyPullback_comp, cylIncl_proj, cylIncl_proj]

/-- Homotopic maps induce the same map on cohomology with small constant coefficients. -/
theorem constantCohomologyPullback_eq_of_homotopic {X Y : TopCat.{1}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (A : AddCommGrpCat.{1}) [Small.{0} A] (n : ℕ) :
    constantCohomologyPullback f A n = constantCohomologyPullback g A n := by
  obtain ⟨F⟩ := h
  let H : cyl X ⟶ Y := TopCat.ofHom ⟨fun z => F (z.1.down, z.2), by fun_prop⟩
  have h0 : cylIncl X 0 ≫ H = f := ConcreteCategory.hom_ext _ _ fun x => F.apply_zero x
  have h1 : cylIncl X 1 ≫ H = g := ConcreteCategory.hom_ext _ _ fun x => F.apply_one x
  ext y
  rw [← h0, ← h1, constantCohomologyPullback_comp, constantCohomologyPullback_comp,
    constantCohomologyPullback_cylIncl_eq X A n 0 1]

/-- Cohomology with small constant coefficients does not change when a contractible factor is added. -/
theorem prodInvariant (A : AddCommGrpCat.{1}) [Small.{0} A] : ProdInvariant A := by
  intro D P _ y n
  let j : P ⟶ TopCat.of (D × P) := fibreIncl D P y
  let r : TopCat.of (D × P) ⟶ P := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  have h1 : j ≫ r = 𝟙 P := rfl
  have hD : ContinuousMap.Homotopic (ContinuousMap.id D) (ContinuousMap.const D y) := by
    obtain ⟨x₀, h⟩ := id_nullhomotopic D
    refine h.trans ?_
    obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ y
    exact ⟨{ toFun := fun z => γ z.1
             continuous_toFun := by fun_prop
             map_zero_left := fun _ => γ.source
             map_one_left := fun _ => γ.target }⟩
  have h2 : ContinuousMap.Homotopic (TopCat.Hom.hom (r ≫ j))
      (TopCat.Hom.hom (𝟙 (TopCat.of (D × P)))) := by
    obtain ⟨F⟩ := hD.symm
    exact ⟨{ toFun := fun z => (F (z.1, z.2.1), z.2.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun z => Prod.ext (F.apply_zero z.1) rfl
             map_one_left := fun z => Prod.ext (F.apply_one z.1) rfl }⟩
  have h3 := constantCohomologyPullback_eq_of_homotopic h2 A n
  refine Function.bijective_iff_has_inverse.2 ⟨constantCohomologyPullback r A n, fun x => ?_, fun x => ?_⟩
  · rw [← constantCohomologyPullback_comp]
    exact (DFunLike.congr_fun h3 x).trans (constantCohomologyPullback_id A n x)
  · rw [← constantCohomologyPullback_comp]
    exact constantCohomologyPullback_id A n x

end

end TopCat.SheafH
