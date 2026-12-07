/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/ProperBaseChangeComposition.lean
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/BaseChangeCubeTorsion.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChangeUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BaseChangeCubeTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChangeComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportLeray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula

/-!
# SGA 4, Exposé XVII, 3.2 and 5.1–5.2: more on `Rf_!`

* 3.2.2: composites, base changes and left factors of compactifiable morphisms are compactifiable;
* 5.1.8 on all of `D(X, Λ)`, for a torsion ring `Λ`: `Rf_!` does not depend on the
  compactification, and `R(g ∘ f)_! = Rg_! Rf_!`;
* 5.1.8.1 for schemes over a field: `RΓ_c(U, K) = RΓ_c(S, Rf_! K)`;
* 5.1.17: for `u` proper, the map `Rg_! K → Rf_! u^* K`;
* 5.2.3: the base change map does not depend on the compactification;
* 5.2.4: the base change map respects composition of morphisms;
* 5.2.7 (iii): base change on all of `D(X, Λ)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-! ### Compactifiable morphisms (3.2.2) -/

section Compactifiable

variable {X Y Z : Scheme.{u}}

/-- XVII.3.2.2 (i): a compactifiable morphism is separated and of finite type. The base of the
compactification is the target `Y`, as in `hasCompactification_of_isSeparated`. -/
theorem isSeparated_locallyOfFiniteType_quasiCompact_of_hasCompactification {f : X ⟶ Y}
    (h : HasCompactification f) : IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f := by
  obtain ⟨j, hj⟩ := h
  have e : j.immersion ≫ j.toBase = f := CompactificationOf.immersion_toBase j
  have : UniversallyClosed j.toBase := IsProper.toUniversallyClosed
  have hp : QuasiCompact j.toBase := instQuasiCompactOfUniversallyClosed j.toBase
  have hs : IsSeparated j.toBase := IsProper.toIsSeparated
  have hl : LocallyOfFiniteType j.toBase := IsProper.toLocallyOfFiniteType
  have hi : LocallyOfFiniteType j.immersion := inferInstance
  have hi' : IsSeparated j.immersion := inferInstance
  rw [← e]
  exact ⟨MorphismProperty.comp_mem _ _ _ hi' hs, MorphismProperty.comp_mem _ _ _ hi hl,
    MorphismProperty.comp_mem _ _ _ hj hp⟩

/-- XVII.3.2.2 (iii): a composite of compactifiable morphisms is compactifiable. Here the last
scheme is quasi-compact and quasi-separated; the proof uses Nagata's theorem. -/
theorem hasCompactification_comp {f : X ⟶ Y} {g : Y ⟶ Z} [CompactSpace Z] [QuasiSeparatedSpace Z]
    (hf : HasCompactification f) (hg : HasCompactification g) : HasCompactification (f ≫ g) := by
  obtain ⟨hf₁, hf₂, hf₃⟩ := isSeparated_locallyOfFiniteType_quasiCompact_of_hasCompactification hf
  obtain ⟨hg₁, hg₂, hg₃⟩ := isSeparated_locallyOfFiniteType_quasiCompact_of_hasCompactification hg
  have h₁ : IsSeparated (f ≫ g) := MorphismProperty.comp_mem _ _ _ hf₁ hg₁
  have h₂ : LocallyOfFiniteType (f ≫ g) := MorphismProperty.comp_mem _ _ _ hf₂ hg₂
  have h₃ : QuasiCompact (f ≫ g) := MorphismProperty.comp_mem _ _ _ hf₃ hg₃
  exact hasCompactification_of_compactSpace_quasiSeparatedSpace (f ≫ g)

/-- XVII.3.2.2 (iv): a base change of a compactifiable morphism is compactifiable. (SGA also asks
the schemes to be quasi-compact and quasi-separated.) -/
theorem hasCompactification_of_isPullback {X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g) (hf : HasCompactification f) :
    HasCompactification f' :=
  hf.of_isPullback sq

/-- XVII.3.2.2 (v): if `g ∘ f` is compactifiable, so is `f`. Instead of "`g` compactifiable" we
only ask that `g` be separated; `Y` is quasi-compact and quasi-separated. -/
theorem hasCompactification_of_comp {f : X ⟶ Y} {g : Y ⟶ Z} [CompactSpace Y]
    [QuasiSeparatedSpace Y] [IsSeparated g] (h : HasCompactification (f ≫ g)) :
    HasCompactification f := by
  obtain ⟨h₁, h₂, h₃⟩ := isSeparated_locallyOfFiniteType_quasiCompact_of_hasCompactification h
  have : QuasiSeparated g := IsSeparated.instQuasiSeparated _
  have : IsSeparated f := IsSeparated.of_comp f g
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f g
  have : QuasiCompact f := QuasiCompact.of_comp f g
  exact hasCompactification_of_compactSpace_quasiSeparatedSpace f

end Compactifiable

/-! ### `Rf_!` on `D(X, Λ)` (5.1.8) -/

section Unbounded

variable (Λ : Type)

/-- XVII.5.1.8 on `D(X, Λ)` (Stacks 0F7I), with `Λ` a ring in which some `m > 0` is zero: `f` has a
compactification; the functors `Rf_!` given by two compactifications are isomorphic, and these
isomorphisms compose. `Λ` is constant; SGA has a torsion sheaf of rings. -/
theorem derivedLowerShriekUnbounded_independent_of_compactification [Ring Λ]
    (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0) {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] :
    (∃ j : CompactificationOf (Over.mk f), QuasiCompact j.immersion) ∧
      ∀ j k l : CompactificationOf (Over.mk f),
        derivedLowerShriekUnboundedCompactificationIso f j k Λ hΛ ≪≫
            derivedLowerShriekUnboundedCompactificationIso f k l Λ hΛ =
          derivedLowerShriekUnboundedCompactificationIso f j l Λ hΛ :=
  have h := Stacks.EtaleCohomology.derivedLowerShriekUnbounded_independent_of_compactification f Λ
    hΛ
  ⟨h.1, h.2.1⟩

/-- XVII.5.1.8 (a) on `D(X, Λ)` (Stacks 0F7J), `Λ` a torsion ring: `R(g ∘ f)_! ≅ Rg_! Rf_!`,
computed with any compactifications. The cocycle condition (i) is proved on `D⁺_tors` only
(`etaleDerivedLowerShriekCompIso_assoc`). -/
noncomputable def derivedLowerShriekUnboundedComp [Ring Λ]
    (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0) {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace Z] [QuasiSeparatedSpace Z] [IsSeparated f] [LocallyOfFiniteType f]
    [IsSeparated g] [LocallyOfFiniteType g] (jf : CompactificationOf (Over.mk f))
    (jg : CompactificationOf (Over.mk g)) (j : CompactificationOf (Over.mk (f ≫ g))) :
    derivedLowerShriekUnbounded.{u, 0} (f ≫ g) j Λ ≅
      derivedLowerShriekUnbounded.{u, 0} f jf Λ ⋙ derivedLowerShriekUnbounded.{u, 0} g jg Λ :=
  derivedLowerShriekUnboundedCompIso Λ hΛ f g jf jg j

/-- XVII.5.2.7 (iii) (Stacks 0F7L), base change on all of `D(X, Λ)`: `g^* Rf_! ≅ Rf'_! g'^*`, for a
cartesian square and a commutative torsion ring `Λ`. (SGA also tensors with a complex `L`.) -/
noncomputable def derivedLowerShriekUnboundedBaseChangeIso [CommRing Λ]
    (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0) {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback g' f' f g)
    (j : CompactificationOf (Over.mk f)) :
    derivedLowerShriekUnbounded.{u, 0} f j Λ ⋙ etaleModuleDerivedInverseImage.{u, 0} Λ g ≅
      etaleModuleDerivedInverseImage.{u, 0} Λ g' ⋙
        derivedLowerShriekUnbounded.{u, 0} f' (j.baseChange sq) Λ :=
  Stacks.EtaleCohomology.derivedLowerShriekUnboundedBaseChangeIso Λ hΛ sq j

/-- For a proper morphism `u`, `Ru_!` computed with `u` itself is `Ru_*`. -/
noncomputable def derivedLowerShriekOfProperIso [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] :
    derivedLowerShriekUnbounded.{u, 0} f (CompactificationOf.ofProper f) Λ ≅
      etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ f :=
  Functor.isoWhiskerRight
      (etaleModuleDerivedExtensionByZeroUnboundedIso.{u, 0} Λ (𝟙 X) ≪≫
        Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
          (etaleModuleExtensionByZeroIdIso.{u, 0} Λ X) ≪≫ Functor.mapDerivedCategoryId _)
      (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ f) ≪≫ Functor.leftUnitor _

/-- XVII.5.1.17: for `u : X → Y` proper, `g : Y → S` and `f = g ∘ u`, the map
`u^* : Rg_! K → Rg_! Ru_* u^* K ≅ Rf_! u^* K` (contravariance of cohomology with proper support).
`Λ` is a constant commutative torsion ring. -/
noncomputable def lowerShriekPullback [CommRing Λ]
    (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0) {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace S] [QuasiSeparatedSpace S] [IsProper f] [IsSeparated g]
    [LocallyOfFiniteType g] (jg : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk (f ≫ g))) :
    derivedLowerShriekUnbounded.{u, 0} g jg Λ ⟶
      etaleModuleDerivedInverseImage.{u, 0} Λ f ⋙
        derivedLowerShriekUnbounded.{u, 0} (f ≫ g) j Λ :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (etaleModuleDerivedInverseImageAdj.{u, 0} Λ f).unit
      (derivedLowerShriekUnbounded.{u, 0} g jg Λ) ≫
    Functor.whiskerLeft (etaleModuleDerivedInverseImage.{u, 0} Λ f)
      (Functor.whiskerRight (derivedLowerShriekOfProperIso Λ f).inv _ ≫
        (derivedLowerShriekUnboundedCompIso Λ hΛ f g (CompactificationOf.ofProper f) jg j).inv)

end Unbounded

/-! ### The base change map (5.2.3, 5.2.4) -/

section BaseChange

variable (Λ : Type) [CommRing Λ]

/-- XVII.5.2.3: the base change map of `Rf_!` does not depend on the compactification. Through the
isomorphisms between the functors `Rf_!` (and `Rf'_!`) given by two compactifications, the two base
change maps agree. Complexes are in `D⁺_tors`; no complex `L`. -/
theorem lowerShriekBaseChange_independent {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y' ⟶ Y} {g' : X' ⟶ X} (sq : IsPullback g' f' f g) [CompactSpace Y]
    [QuasiSeparatedSpace Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [IsSeparated f'] [LocallyOfFiniteType f']
    [QuasiCompact f'] (j₁ j₂ : CompactificationOf (Over.mk f))
    (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (hK : isTorsionPlus.{u, 0} Λ X K) :
    (etaleModuleDerivedInverseImagePlus.{u, 0} Λ g).map
        ((derivedLowerShriekCompactificationIso f j₁ j₂ Λ).hom.app ⟨K, hK⟩) ≫
      (derivedLowerShriekBaseChange.{u, 0} Λ sq j₂).app K =
    (derivedLowerShriekBaseChange.{u, 0} Λ sq j₁).app K ≫
      (derivedLowerShriekCompactificationIso f' (j₁.baseChange sq) (j₂.baseChange sq) Λ).hom.app
        ⟨(etaleModuleDerivedInverseImagePlus.{u, 0} Λ g').obj K,
          isTorsionPlus_etaleModuleDerivedInverseImagePlus_obj Λ g' K hK⟩ :=
  derivedLowerShriekBaseChange_compactificationIso Λ sq j₁ j₂ K hK

/-- XVII.5.2.4: the base change map of `R(g ∘ f)_!` is the composite of those of `Rg_!` and of
`Rf_!`. Complexes are in `D⁺_tors`; no complex `L`; `Λ` is constant and commutative. -/
theorem lowerShriekBaseChange_comp {X Y Z X' Y' Z' : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {hX : X' ⟶ X} {hY : Y' ⟶ Y} {h : Z' ⟶ Z}
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace Z] [QuasiSeparatedSpace Z] [CompactSpace X'] [QuasiSeparatedSpace X']
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Z'] [QuasiSeparatedSpace Z']
    [IsSeparated f] [LocallyOfFiniteType f] [IsSeparated g] [LocallyOfFiniteType g]
    (sqg : IsPullback hY g' g h) (sqf : IsPullback hX f' f hY)
    (jf : CompactificationOf (Over.mk f)) (jg : CompactificationOf (Over.mk g))
    (j : CompactificationOf (Over.mk (f ≫ g))) (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (hK : isTorsionPlus.{u, 0} Λ X K) :
    haveI : IsSeparated f' := MorphismProperty.of_isPullback sqf inferInstance
    haveI : LocallyOfFiniteType f' := MorphismProperty.of_isPullback sqf inferInstance
    haveI : IsSeparated g' := MorphismProperty.of_isPullback sqg inferInstance
    haveI : LocallyOfFiniteType g' := MorphismProperty.of_isPullback sqg inferInstance
    (etaleModuleDerivedInverseImagePlus.{u, 0} Λ h).map
        ((derivedLowerShriekCompIso Λ f g jf jg j).hom.app ⟨K, hK⟩) ≫
      (derivedLowerShriekBaseChange.{u, 0} Λ sqg jg).app
        ((derivedLowerShriek.{u, 0} f jf Λ).obj K) ≫
      (derivedLowerShriek.{u, 0} g' (jg.baseChange sqg) Λ).map
        ((derivedLowerShriekBaseChange.{u, 0} Λ sqf jf).app K) =
    (derivedLowerShriekBaseChange.{u, 0} Λ (sqf.paste_vert sqg) j).app K ≫
      (derivedLowerShriekCompIso Λ f' g' (jf.baseChange sqf) (jg.baseChange sqg)
        (j.baseChange (sqf.paste_vert sqg))).hom.app
          ⟨(etaleModuleDerivedInverseImagePlus.{u, 0} Λ hX).obj K,
            isTorsionPlus_etaleModuleDerivedInverseImagePlus_obj Λ hX K hK⟩ :=
  derivedLowerShriekBaseChange_compIso Λ sqg sqf jf jg j K hK

/-- XVII.5.1.8.1 over a field, as an isomorphism of complexes: `RΓ_c(U, K) ≅ RΓ_c(S, Rf_! K)` for
`f : U → S` and `K` in `D⁺_tors`. SGA states the spectral sequence that follows, over any base. -/
noncomputable def compactSupportLerayIso (k : Type u) [Field k] {U S : Scheme.{u}} (f : U ⟶ S)
    (fS : S ⟶ Spec (.of k)) [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace S]
    [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f] [LocallyOfFiniteType fS]
    [QuasiCompact fS] [IsSeparated fS] [LocallyOfFiniteType (f ≫ fS)] [QuasiCompact (f ≫ fS)]
    [IsSeparated (f ≫ fS)] (jf : CompactificationOf (Over.mk f))
    (jS : CompactificationOf (Over.mk fS)) (j : CompactificationOf (Over.mk (f ≫ fS))) :
    compactlySupportedCohomologyTorsion.{u, 0} k (f ≫ fS) j Λ ≅
      (isTorsionPlus.{u, 0} Λ U).ι ⋙ derivedLowerShriek.{u, 0} f jf Λ ⋙
        compactlySupportedCohomology.{u, 0} k fS jS Λ :=
  compactlySupportedCohomologyLerayIso k f fS jf jS j Λ

end BaseChange

end SGA.SGA4.ExposeXVII
