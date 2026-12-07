/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.SupportedCohomologySheaves
import SGA.Foundations.Etale.LowerShriekOpenClosedMaps
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ForgetEtaleModuleStructure

/-!
# SGA 2, XIV.4.0 and XIV.4.1, (i) ⇔ (ii): depth of a direct image with proper supports

Let `g : X ⟶ S` have a compactification, `i : U ⟶ X` an open immersion and `j : Y ⟶ X` a closed immersion with
complementary images, `f = g ∘ i` and `h = g ∘ j`. Let `G` be a bounded below complex of étale sheaves of
`Λ`-modules on `X`, and `F` its restriction to `U` (or any complex isomorphic to it).

* `properSupportedCohomology` (XIV.4.0): `H^i_{Z!}(X/S, G) = H^i_T(S, R_!g(G))`.
* `hasEtaleDepthComplex_derivedLowerShriek_iff` (XIV.4.1, (i) ⇔ (ii)): `prof_T(R_!f(F)) ≥ n` if and only if
  the canonical map `ℋ^i_T(R_!g(G)) ⟶ ℋ^i_T(R_!h(j^*G))` is bijective for `i < n - 1` and injective for
  `i = n - 1`.

The canonical map is `ℋ^i_T` applied to the second map of the triangle of SGA 4 XVII 5.1.16, which is `R_!g` of
the unit `G ⟶ j_* j^* G` (`exists_distTriang_derivedLowerShriek_openClosed_maps`).

Not formalized: XIV.4.1 (iii), which needs base change of `R_!` along étale maps with its canonical maps; and
the formula `H^i_{Z!}(X/S, G) = H^i_Z(X, G)` of XIV.4.0 for `g` proper.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

namespace SGA.SGA2.ExposeXIV

variable (Λ : Type) [Ring Λ]

/-- A bounded below complex of étale sheaves of `Λ`-modules on `S`, seen as a complex of abelian sheaves. -/
abbrev plusToEtaleDerived (S : Scheme.{u}) :
    DerivedCategory.Plus (EtaleModules.{u, 0} Λ S) ⥤ EtaleDerived S :=
  DerivedCategory.Plus.ι ⋙ etaleModuleForgetDerived.{u, 0} Λ S

/-- **SGA 2 XIV.4.0**: the cohomology of `G` with proper supports and supports in `Z = g⁻¹(T)`,
`H^i_{Z!}(X/S, G) = H^i_T(S, R_!g(G))`. Here `T` is the complement of the open set `V`, `R_!g` is computed
through the compactification `c` of `g` (Stacks' `derivedLowerShriek`), and `G` is a bounded below complex of
sheaves of `Λ`-modules, seen as a complex of abelian sheaves after `R_!g`. SGA takes `g` separated of finite
type and abelian sheaves (`Λ = ℤ`). -/
def properSupportedCohomology {X S : Scheme.{u}} {g : X ⟶ S} (c : CompactificationOf (Over.mk g)) (V : S.Opens)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (i : ℤ) : Type _ :=
  etaleDerivedCohomology.{u, 0} S i
    ((supportedDerived V).obj ((plusToEtaleDerived Λ S).obj ((derivedLowerShriek.{u, 0} g c Λ).obj G)))

variable {X S U Y : Scheme.{u}} {g : X ⟶ S} [QuasiCompact g] (c : CompactificationOf (Over.mk g))
  {i : U ⟶ X} [IsOpenImmersion i] {j : Y ⟶ X} [IsClosedImmersion j]

/-- **SGA 2 XIV.4.1, (i) ⇔ (ii).** Let `G` be a bounded below complex on `X` and `F` a complex on `U` with
`e : G|_U ≅ F`. Let `T` be the complement of the open set `V` of `S`. Then `R_!f(F)` has `T`-depth `≥ n` if and
only if the canonical map `ℋ^k_T(R_!g(G)) ⟶ ℋ^k_T(R_!h(j^*G))` is bijective for `k < n - 1` and injective for
`k = n - 1`.

How this differs from SGA: `R_!g` is computed through a compactification `c` of `g`, and `R_!f`, `R_!h`
through the compactifications it induces (Stacks' `derivedLowerShriek`); SGA takes `g` separated of finite type.
The complexes are complexes of sheaves of `Λ`-modules, for any ring `Λ`, and depth and `ℋ^k_T` are those of
the underlying complexes of abelian sheaves; SGA takes abelian sheaves, the case `Λ = ℤ`. -/
theorem hasEtaleDepthComplex_derivedLowerShriek_iff (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (F : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U))
    (e : (etaleModuleRestriction.{u, 0} Λ i).mapDerivedCategoryPlus.obj G ≅ F) (V : S.Opens) (n : ℤ) :
    HasEtaleDepthComplex V
        ((plusToEtaleDerived Λ S).obj ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).obj F)) n ↔
      (∀ k < n - 1, IsIso ((supportedCohomologySheaf V k).map ((plusToEtaleDerived Λ S).map
        ((derivedLowerShriek.{u, 0} g c Λ).map (etaleModuleClosedUnitPlus Λ j G) ≫
          (derivedLowerShriekRestrictClosedIso.{u, 0} Λ c j).inv.app
            ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategoryPlus.obj G))))) ∧
        Mono ((supportedCohomologySheaf V (n - 1)).map ((plusToEtaleDerived Λ S).map
          ((derivedLowerShriek.{u, 0} g c Λ).map (etaleModuleClosedUnitPlus Λ j G) ≫
            (derivedLowerShriekRestrictClosedIso.{u, 0} Λ c j).inv.app
              ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategoryPlus.obj G)))) := by
  obtain ⟨δ, hT⟩ := exists_distTriang_derivedLowerShriek_openClosed_maps Λ c hij G
  have hT' := (plusToEtaleDerived Λ S).map_distinguished _ hT
  have key := hasEtaleDepthComplex_iff_of_distTriang V _ hT' n
  have e' := (plusToEtaleDerived Λ S).mapIso
    ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).mapIso e)
  exact ⟨fun h ↦ key.1 (h.of_iso e'.symm), fun h ↦ (key.2 h).of_iso e'⟩

end SGA.SGA2.ExposeXIV
