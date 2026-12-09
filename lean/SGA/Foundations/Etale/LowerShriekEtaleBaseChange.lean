/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/OpenImmersionBaseChange.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleLocalDerivedBaseChange

/-!
# Base change of `Rf_!` along an étale morphism, on all of `D⁺`

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a cartesian square of schemes with `g` étale, and `j` a compactification of `f`. Stacks' base change map
`g⁻¹ ∘ Rf_! ⟶ Rf'_! ∘ (g')⁻¹` ([Stacks, Tag 0F7L], `Stacks.EtaleCohomology.derivedLowerShriekBaseChange`,
with `Rf'_!` computed through the base change of `j`) is an isomorphism on all bounded below complexes of
sheaves of `Λ`-modules, for any ring `Λ`. Stacks proves this on `D⁺_tors` for any `g`, by proper base change;
for `g` étale no torsion is needed, because the inverse image along an étale map commutes with every derived
direct image ([Stacks, Tag 0D6G], `Stacks.EtaleCohomology.isIso_etaleAbelianDerivedBaseChange_of_isPullback_of_etale`).

* `isIso_etaleModuleDerivedBaseChange_of_etale`: `g⁻¹ Rf_* ≅ Rf'_* (g')⁻¹` for sheaves of `Λ`-modules.
* `isIso_derivedLowerShriekBaseChange_app_of_etale`, `derivedLowerShriekEtaleBaseChangeIso`: the same for `Rf_!`.
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

attribute [-instance] Stacks.SheafOfModules.coefficientSheafification

attribute [-instance] Stacks.EtaleCohomology.etaleAbelianDirectImage_additive

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

namespace AlgebraicGeometry

variable (Λ : Type w) [Ring Λ]

/-- **Étale base change for sheaves of modules**: for a cartesian square with `g` étale and `f` arbitrary,
the base change map `g⁻¹ Rf_* K ⟶ Rf'_* (g')⁻¹ K` is an isomorphism for every `K ∈ D⁺(X_étale, Λ)`. It is
read on a bounded below complex of injectives representing `K`, where it is the base change map of the
underlying complex of abelian sheaves ([Stacks, Tag 0D6G]). -/
theorem isIso_etaleModuleDerivedBaseChange_of_etale {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback g' f' f g)
    [Etale g] (K : DerivedCategory.Plus (EtaleModules.{u, w} Λ X)) :
    IsIso ((etaleModuleDerivedBaseChange.{u, w} Λ f f' g g' sq.w.symm).app K) := by
  have := etaleModules_enoughInjectives.{u, w} Λ X
  have := etaleModules_enoughInjectives.{u, w} Λ X'
  have : Etale g' := MorphismProperty.of_isPullback (P := @Etale) sq.flip ‹Etale g›
  obtain ⟨n, hn⟩ := K.property
  have : K.IsGE n := (K.isGE_ι_obj_iff n).1 hn
  obtain ⟨L₀, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  obtain ⟨I, hI, ⟨e'⟩⟩ : ∃ (I : CochainComplex.Plus (EtaleModules.{u, w} Λ X))
      (_ : ∀ m, Injective (I.obj.X m)),
      Nonempty (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj I) ≅ K) :=
    ⟨(InjectiveObject.ι (EtaleModules.{u, w} Λ X)).mapCochainComplexPlus.obj L₀,
      fun m => (L₀.obj.X m).property,
      ⟨Functor.preimageIso (F := DerivedCategory.Plus.ι)
        (X := DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj
          ((InjectiveObject.ι (EtaleModules.{u, w} Λ X)).mapCochainComplexPlus.obj L₀)))
        (Y := DerivedCategory.Plus.Q.obj
          ((InjectiveObject.ι (EtaleModules.{u, w} Λ X)).mapCochainComplexPlus.obj L₀))
        ((DerivedCategory.quotientCompQhIso (EtaleModules.{u, w} Λ X)).app
          ((InjectiveObject.ι (EtaleModules.{u, w} Λ X)).mapCochainComplexPlus.obj L₀).obj) ≪≫ e⟩⟩
  refine (NatTrans.isIso_app_iff_of_iso _ e').1 ?_
  obtain ⟨n₁, hn₁⟩ := ((etaleModuleInverseImage.{u, w} Λ g').mapCochainComplexPlus.obj I).property
  obtain ⟨L₁, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective
    ((etaleModuleInverseImage.{u, w} Λ g').mapCochainComplexPlus.obj I) n₁
  obtain ⟨L, hL, i', hi'⟩ : ∃ (L : CochainComplex.Plus (EtaleModules.{u, w} Λ X'))
      (_ : ∀ m, Injective (L.obj.X m))
      (i' : (etaleModuleInverseImage.{u, w} Λ g').mapCochainComplexPlus.obj I ⟶ L),
      QuasiIso i'.hom :=
    ⟨(InjectiveObject.ι (EtaleModules.{u, w} Λ X')).mapCochainComplexPlus.obj L₁,
      fun m => (L₁.obj.X m).property, i, hi⟩
  have := isIso_etaleAbelianDerivedBaseChange_of_isPullback_of_etale.{u, w} f g g' f' sq sq.w
  exact isIso_etaleModuleDerivedBaseChange_app_of_isIso_etaleAbelianDerivedBaseChange.{u, w} Λ f sq
    I L i' hi' inferInstance

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  (sq : IsPullback g' f' f g) (j : CompactificationOf (Over.mk f)) [Etale g]

/-- **Base change of `Rf_!` along an étale map** ([Stacks, Tag 0F7L] without torsion): for a cartesian square
with `g` étale, the base change map `g⁻¹ Rf_! K ⟶ Rf'_! (g')⁻¹ K` is an isomorphism for every bounded below
complex `K`. Its first factor is étale base change for `Rf̄_*` at `Rj_! K`
(`isIso_etaleModuleDerivedBaseChange_of_etale`); its second factor is `Rf̄'_*` of an isomorphism. -/
theorem isIso_derivedLowerShriekBaseChange_app_of_etale
    (K : DerivedCategory.Plus (EtaleModules.{u, w} Λ X)) :
    IsIso ((derivedLowerShriekBaseChange.{u, w} Λ sq j).app K) :=
  IsIso.comp_isIso' (isIso_etaleModuleDerivedBaseChange_of_etale Λ j.toBase
      (IsPullback.of_hasPullback j.toBase g) _)
    (Functor.map_isIso (etaleModuleDerivedDirectImage.{u, w} Λ (pullback.snd j.toBase g))
      ((etaleModuleDerivedExtensionByZeroBaseChangeIso.{u, w} Λ sq j).inv.app K))

/-- **The isomorphism `g⁻¹ ∘ Rf_! ≅ Rf'_! ∘ (g')⁻¹` for `g` étale**, on all bounded below complexes of
sheaves of `Λ`-modules. `Rf'_!` is computed through the base change of `j`. The components are Stacks' base
change maps (`derivedLowerShriekEtaleBaseChangeIso_hom_app`). -/
def derivedLowerShriekEtaleBaseChangeIso :
    derivedLowerShriek.{u, w} f j Λ ⋙ etaleModuleDerivedInverseImagePlus.{u, w} Λ g ≅
      etaleModuleDerivedInverseImagePlus.{u, w} Λ g' ⋙ derivedLowerShriek.{u, w} f' (j.baseChange sq) Λ :=
  haveI : ∀ K, IsIso ((derivedLowerShriekBaseChange.{u, w} Λ sq j).app K) :=
    fun K ↦ isIso_derivedLowerShriekBaseChange_app_of_etale Λ sq j K
  haveI := NatIso.isIso_of_isIso_app (derivedLowerShriekBaseChange.{u, w} Λ sq j)
  asIso (derivedLowerShriekBaseChange.{u, w} Λ sq j)

/-- The components of `derivedLowerShriekEtaleBaseChangeIso` are Stacks' base change maps. -/
@[simp]
lemma derivedLowerShriekEtaleBaseChangeIso_hom_app (K : DerivedCategory.Plus (EtaleModules.{u, w} Λ X)) :
    (derivedLowerShriekEtaleBaseChangeIso Λ sq j).hom.app K =
      (derivedLowerShriekBaseChange.{u, w} Λ sq j).app K :=
  rfl

end AlgebraicGeometry
