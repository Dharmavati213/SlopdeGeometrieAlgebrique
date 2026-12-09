/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.ProperSupportDepth
import SGA.SGA2.ExposeXIV.SupportedCohomologyGroups
import SGA.Foundations.Etale.LowerShriekEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleBaseChangeMap
import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection

/-!
# SGA 2, XIV.4.1, (i) ⇔ (iii): depth of `R_!f(F)` read on the étale `S`-schemes

Setting of XIV.4.1: `g : X ⟶ S` with a compactification `c`, an open immersion `i : U ⟶ X` and a closed
immersion `j : Y ⟶ X` with complementary images, `f = g ∘ i`, `h = g ∘ j`, a bounded below complex `G` on `X`
and `F ≅ G|_U`. For `S' ⟶ S` étale, `X' = X ×_S S'`, `Y' = Y ×_X X'`, `G' = G|_{X'}` and `T' ⊆ S'` the
inverse image of `T`, the canonical map of (iii) is
`H^k_{T'}(S', R_!g'(G')) ⟶ H^k_{T'}(S', R_!h'(j'^* G'))`; the groups are `H^k_{Z'!}(X'/S', G')` and
`H^k_{Y'∩Z'!}(Y'/S', j'^*G')` of XIV.4.0 (`properSupportedCohomology`).

* `hasEtaleDepthComplex_derivedLowerShriek_iff_etale` (XIV.4.1, (i) ⇔ (iii)).

The proof is SGA's. The triangle of SGA 4 XVII 5.1.16 on `X'` gives a long exact sequence of the groups
`H^k_{T'}(S', -)`, whose first term is `H^k_{T'}(S', R_!f'(F'))`. Base change of `R_!` along the étale map
`S' ⟶ S` (`derivedLowerShriekEtaleBaseChangeIso`) identifies `R_!f'(F')` with `R_!f(F)|_{S'}`, and the
form `(**)` of depth (`hasEtaleDepthComplex_iff_forall_subsingleton`) finishes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.DerivedFunctor Pretriangulated

attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

namespace SGA.SGA2.ExposeXIV

variable (Λ : Type) [Ring Λ]

/-- A bounded below complex of sheaves of `Λ`-modules is still bounded below as a complex of abelian sheaves. -/
lemma exists_isGE_plusToEtaleDerived {S : Scheme.{u}} (L : DerivedCategory.Plus (EtaleModules.{u, 0} Λ S)) :
    ∃ a : ℤ, ((plusToEtaleDerived Λ S).obj L).IsGE a := by
  obtain ⟨a, ha⟩ := L.property
  exact ⟨a, Functor.isGE_obj_mapDerivedCategory _ _ a ha⟩

variable {X S U Y : Scheme.{u}} {g : X ⟶ S} [QuasiCompact g] (c : CompactificationOf (Over.mk g))
  {i : U ⟶ X} [IsOpenImmersion i] {j : Y ⟶ X} [IsClosedImmersion j]

/-- The canonical map `R_!g(G) ⟶ R_!h(j^* G)` of SGA 2 XIV.4.1 (ii), (iii), in `D(S)`: `R_!g` of the unit
`G ⟶ j_* j^* G`, followed by `R_!g ∘ j_* ≅ R_!h`. -/
def closedRestrictionMap (c : CompactificationOf (Over.mk g)) (j : Y ⟶ X) [IsClosedImmersion j]
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) :=
  (plusToEtaleDerived Λ S).map ((derivedLowerShriek.{u, 0} g c Λ).map (etaleModuleClosedUnitPlus Λ j G) ≫
    (derivedLowerShriekRestrictClosedIso.{u, 0} Λ c j).inv.app
      ((etaleModuleInverseImage.{u, 0} Λ j).mapDerivedCategoryPlus.obj G))

omit [QuasiCompact g] in
/-- Restricting a compactification to an open and then changing the base gives the same compactification as
the other order. -/
lemma baseChange_restrictOpen_eq {S' : Scheme.{u}} (s : S' ⟶ S) :
    (c.baseChange (IsPullback.of_hasPullback g s)).restrictOpen (pullback.snd i (pullback.fst g s)) =
      (c.restrictOpen i).baseChange ((IsPullback.of_hasPullback i (pullback.fst g s)).paste_vert
        (IsPullback.of_hasPullback g s)) := by
  have himm : pullback.snd i (pullback.fst g s) ≫
      CompactificationOf.baseChangeImmersion (IsPullback.of_hasPullback g s) c =
      CompactificationOf.baseChangeImmersion ((IsPullback.of_hasPullback i (pullback.fst g s)).paste_vert
        (IsPullback.of_hasPullback g s)) (c.restrictOpen i) := by
    apply pullback.hom_ext
    · simp only [CompactificationOf.baseChangeImmersion, Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst]
      exact (pullback.condition_assoc _).symm
    · simp only [CompactificationOf.baseChangeImmersion, Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd]
  ext1
  exact congrArg StructuredArrow.mk (Over.OverMorphism.ext himm)

/-- For one étale `s : S' ⟶ S`: `H^k_{T'}(S', R_!f(F)|_{S'}) = 0` for `k < n` if and only if the canonical map
of XIV.4.1 (iii) over `S'` is bijective for `k < n - 1` and injective for `k = n - 1`. -/
theorem forall_subsingleton_derivedLowerShriek_iff (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (F : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U))
    (e : (etaleModuleRestriction.{u, 0} Λ i).mapDerivedCategoryPlus.obj G ≅ F) (V : S.Opens) (n : ℤ)
    {S' : Scheme.{u}} (s : S' ⟶ S) [Etale s] :
    (∀ k < n, Subsingleton (etaleDerivedCohomology.{u, 0} S' k ((supportedDerived (s ⁻¹ᵁ V)).obj
      ((etaleAbelianDerivedInverseImage.{u, 0} s).obj ((plusToEtaleDerived Λ S).obj
        ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).obj F)))))) ↔
      (∀ k < n - 1, Function.Bijective (fun x : properSupportedCohomology Λ
          (c.baseChange (IsPullback.of_hasPullback g s)) (s ⁻¹ᵁ V)
          ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G) k ↦
        x ≫ (supportedDerived (s ⁻¹ᵁ V)).map (closedRestrictionMap Λ (c.baseChange (IsPullback.of_hasPullback g s))
          (pullback.snd j (pullback.fst g s))
          ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G)))) ∧
        Function.Injective (fun x : properSupportedCohomology Λ
            (c.baseChange (IsPullback.of_hasPullback g s)) (s ⁻¹ᵁ V)
            ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G) (n - 1) ↦
          x ≫ (supportedDerived (s ⁻¹ᵁ V)).map (closedRestrictionMap Λ
            (c.baseChange (IsPullback.of_hasPullback g s)) (pullback.snd j (pullback.fst g s))
            ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G))) := by
  -- the base changes
  let s' := pullback.fst g s
  let c' := c.baseChange (IsPullback.of_hasPullback g s)
  let i' := pullback.snd i s'
  let u' := pullback.fst i s'
  let G' := (etaleModuleInverseImage.{u, 0} Λ s').mapDerivedCategoryPlus.obj G
  let sqU := (IsPullback.of_hasPullback i s').paste_vert (IsPullback.of_hasPullback g s)
  have hij' : Set.range i'.base = (Set.range (pullback.snd j s').base)ᶜ := by
    have h₁ : Set.range i'.base = s'.base ⁻¹' Set.range i.base := Scheme.Pullback.range_snd i s'
    have h₂ : Set.range (pullback.snd j s').base = s'.base ⁻¹' Set.range j.base :=
      Scheme.Pullback.range_snd j s'
    rw [h₁, h₂, hij, Set.preimage_compl]
  -- the triangle of SGA 4 XVII 5.1.16 on `X'`
  obtain ⟨δ, hT⟩ := exists_distTriang_derivedLowerShriek_openClosed_maps Λ c' hij' G'
  have hT' := (supportedDerived (s ⁻¹ᵁ V)).map_distinguished _
    ((plusToEtaleDerived Λ S').map_distinguished _ hT)
  -- `R_!f'(F') ≅ R_!f(F)|_{S'}`
  let ε : etaleModuleInverseImage.{u, 0} Λ s' ⋙ etaleModuleRestriction.{u, 0} Λ i' ≅
      etaleModuleRestriction.{u, 0} Λ i ⋙ etaleModuleInverseImage.{u, 0} Λ u' :=
    Functor.isoWhiskerLeft _ (etaleModuleInverseImageRestrictionIso.{u, 0} Λ i').symm ≪≫
      (etaleModuleInverseImageCompIso.{u, 0} Λ i' s').symm ≪≫
      eqToIso (congrArg (etaleModuleInverseImage.{u, 0} Λ) pullback.condition.symm) ≪≫
      etaleModuleInverseImageCompIso.{u, 0} Λ u' i ≪≫
      Functor.isoWhiskerRight (etaleModuleInverseImageRestrictionIso.{u, 0} Λ i) _
  let ψ₂ : (etaleModuleRestriction.{u, 0} Λ i').mapDerivedCategoryPlus.obj G' ≅
      (etaleModuleInverseImage.{u, 0} Λ u').mapDerivedCategoryPlus.obj F :=
    (mapDerivedCategoryPlusCompIso _ _).app G ≪≫ (mapDerivedCategoryPlusNatIso ε).app G ≪≫
      ((mapDerivedCategoryPlusCompIso _ _).app G).symm ≪≫
      (etaleModuleInverseImage.{u, 0} Λ u').mapDerivedCategoryPlus.mapIso e
  let ψ₁ : (derivedLowerShriek.{u, 0} (i' ≫ pullback.snd g s) (c'.restrictOpen i') Λ).obj
        ((etaleModuleInverseImage.{u, 0} Λ u').mapDerivedCategoryPlus.obj F) ≅
      (derivedLowerShriek.{u, 0} (i' ≫ pullback.snd g s) ((c.restrictOpen i).baseChange sqU) Λ).obj
        ((etaleModuleInverseImage.{u, 0} Λ u').mapDerivedCategoryPlus.obj F) :=
    eqToIso (by rw [baseChange_restrictOpen_eq c s])
  let ψ₃ := ((derivedLowerShriekEtaleBaseChangeIso Λ sqU (c.restrictOpen i)).app F).symm
  let ψ₄ := (etaleModuleDerivedInverseImageForgetIso.{u, 0} Λ s).app
    (DerivedCategory.Plus.ι.obj ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).obj F))
  let ψ : (plusToEtaleDerived Λ S').obj ((derivedLowerShriek.{u, 0} (i' ≫ pullback.snd g s)
        (c'.restrictOpen i') Λ).obj ((etaleModuleRestriction.{u, 0} Λ i').mapDerivedCategoryPlus.obj G')) ≅
      (etaleAbelianDerivedInverseImage.{u, 0} s).obj ((plusToEtaleDerived Λ S).obj
        ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).obj F)) :=
    (plusToEtaleDerived Λ S').mapIso
      ((derivedLowerShriek.{u, 0} (i' ≫ pullback.snd g s) (c'.restrictOpen i') Λ).mapIso ψ₂ ≪≫ ψ₁ ≪≫ ψ₃) ≪≫
      ψ₄
  refine Iff.trans ?_ (forall_subsingleton_etaleDerivedCohomology_iff _ hT' n)
  refine forall₂_congr fun k _ ↦ ?_
  exact (((Iso.refl _).homCongr ((supportedDerived (s ⁻¹ᵁ V)).mapIso ψ)).subsingleton_congr).symm

/-- **SGA 2 XIV.4.1, (i) ⇔ (iii).** Let `G` be a bounded below complex on `X` and `F` a complex on `U` with
`e : G|_U ≅ F`. Let `T` be the complement of the open set `V` of `S`. Then `R_!f(F)` has `T`-depth `≥ n` if and
only if, for every étale `s : S' ⟶ S`, with `X' = X ×_S S'`, `Y' = Y ×_X X'` and `G' = G|_{X'}`, the canonical
map `H^k_{T'}(S', R_!g'(G')) ⟶ H^k_{T'}(S', R_!h'(G'|_{Y'}))` is bijective for `k < n - 1` and injective for
`k = n - 1`. These groups are `H^k_{Z'!}(X'/S', G')` and `H^k_{Y'∩Z'!}(Y'/S', G'|_{Y'})` of XIV.4.0.

How this differs from SGA: `R_!g` is computed through a compactification `c` of `g`, `R_!g'` through its base
change, and `R_!f`, `R_!h`, `R_!h'` through the compactifications these induce (Stacks' `derivedLowerShriek`);
SGA takes `g` separated of finite type, where `R_!` does not depend on the compactification. The complexes are
complexes of sheaves of `Λ`-modules, for any ring `Λ`; depth and `H^k_{T'}` are those of the underlying
complexes of abelian sheaves. SGA takes abelian sheaves, the case `Λ = ℤ`. -/
theorem hasEtaleDepthComplex_derivedLowerShriek_iff_etale (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X)) (F : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U))
    (e : (etaleModuleRestriction.{u, 0} Λ i).mapDerivedCategoryPlus.obj G ≅ F) (V : S.Opens) (n : ℤ) :
    HasEtaleDepthComplex V
        ((plusToEtaleDerived Λ S).obj ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).obj F)) n ↔
      ∀ (S' : Scheme.{u}) (s : S' ⟶ S) [Etale s],
        (∀ k < n - 1, Function.Bijective (fun x : properSupportedCohomology Λ
            (c.baseChange (IsPullback.of_hasPullback g s)) (s ⁻¹ᵁ V)
            ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G) k ↦
          x ≫ (supportedDerived (s ⁻¹ᵁ V)).map (closedRestrictionMap Λ
            (c.baseChange (IsPullback.of_hasPullback g s)) (pullback.snd j (pullback.fst g s))
            ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G)))) ∧
          Function.Injective (fun x : properSupportedCohomology Λ
              (c.baseChange (IsPullback.of_hasPullback g s)) (s ⁻¹ᵁ V)
              ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G) (n - 1) ↦
            x ≫ (supportedDerived (s ⁻¹ᵁ V)).map (closedRestrictionMap Λ
              (c.baseChange (IsPullback.of_hasPullback g s)) (pullback.snd j (pullback.fst g s))
              ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst g s)).mapDerivedCategoryPlus.obj G))) := by
  obtain ⟨a, ha⟩ := exists_isGE_plusToEtaleDerived Λ
    ((derivedLowerShriek.{u, 0} (i ≫ g) (c.restrictOpen i) Λ).obj F)
  rw [hasEtaleDepthComplex_iff_forall_subsingleton ha]
  exact ⟨fun h S' s _ ↦ (forall_subsingleton_derivedLowerShriek_iff Λ c hij G F e V n s).1 (h S' s),
    fun h S' s _ ↦ (forall_subsingleton_derivedLowerShriek_iff Λ c hij G F e V n s).2 (h S' s)⟩

end SGA.SGA2.ExposeXIV
