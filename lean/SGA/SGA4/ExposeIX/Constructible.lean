/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstructibleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.ConstructibleDescent

/-!
# SGA 4 IX §2: constructible sheaves of modules

SGA 4 IX 2.3: a sheaf of `A`-modules on `X_ét` is *constructible* if every affine open of `X` is a
finite union of constructible locally closed subschemes on which it is locally constant with
values finitely presented. This file records the first properties (IX 2.4, 2.6, 2.7.2, 2.8,
2.14 (i)) for sheaves of `Λ`-modules on mathlib's small étale site, `Λ` a noetherian ring, from
the Stacks Project in Lean.

Constructibility is Stacks' `Stacks.EtaleCohomology.IsConstructibleEtaleModule Λ F` (Stacks 03RW
(3)): `F` is constructible on the bounded small étale site of a big étale site containing `X`,
which does not depend on the big site (`isConstructibleEtaleModule_iff`); Stacks requires the
strata to be locally constant of finite type with finite type values, which for `Λ` noetherian
is SGA's condition.

* IX 2.3: constant sheaves on finite modules are constructible
  (`isConstructibleEtaleModule_constantSheaf`);
* IX 2.4 (i), "if" direction: a sheaf which is locally constant of finite type on the strata of
  a cover by constructible locally closed subschemes is constructible
  (`isConstructibleEtaleModule_of_stratification`, Stacks 09YR);
* IX 2.4 (ii): constructibility is local for the Zariski topology
  (`isConstructibleEtaleModule_iff_forall_restriction_opens`, Stacks 095F);
* IX 2.4 (iii): inverse images of constructible sheaves are constructible
  (`isConstructibleEtaleModule_inverseImage`, Stacks 095G);
* IX 2.6 (i), (ii): constructible sheaves form a weak Serre subcategory: kernels, cokernels,
  images and extensions of constructible sheaves are constructible
  (`isWeakSerreClass_isConstructibleEtaleModule`, Stacks 03RZ (3));
* IX 2.7.2: on a quasi-compact quasi-separated scheme every sheaf of `Λ`-modules is a filtered
  colimit of constructible ones (`exists_isFilteredColimit_isConstructibleEtaleModule`,
  Stacks 03SA);
* IX 2.8: for `f` surjective between quasi-compact quasi-separated schemes, `F` is constructible
  iff `f^* F` is (`isConstructibleEtaleModule_inverseImage_iff_of_surjective`, Stacks 095Q,
  095G);
* IX 2.14 (i): direct images along finite morphisms of finite presentation preserve
  constructibility (`isConstructibleEtaleModule_directImage_of_isFinite`, Stacks 095R; also
  `isConstructibleEtaleModule_directImage_of_isClosedImmersion` for any universe of `Λ`); and
  extension by zero along a quasi-compact open immersion
  (`isConstructibleEtaleModule_extensionByZero`).

Missing: sheaves of sets and of groups on mathlib's site (Stacks has the sets version only on the
bounded site, `IsConstructibleEtaleSetSheaf`); IX 2.4 (i) "only if", (iv)–(v), 2.5, 2.7, 2.7.1,
2.7.3, 2.7.4, 2.9–2.13, 2.14 (ii), in this vocabulary.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

section General

attribute [local instance] SmallEtale.isRightAdjointPushforward_moduleCat
  SmallEtale.hasWeakSheafifyOver_moduleCat Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable (Λ : Type r) [CommRing Λ] [IsNoetherianRing Λ]

omit [IsNoetherianRing Λ] in
/-- IX.2.3 (definition; Stacks 03RW (3)): a sheaf of `Λ`-modules on mathlib's small étale site of
`X` is constructible iff its transport to the bounded small étale site of *any* big étale site
`B` containing `X` is constructible there (by a stratification of every affine open into
constructible locally closed subschemes on which it is locally constant of finite type). -/
theorem isConstructibleEtaleModule_iff {X : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X) (F : EtaleModules.{u, r} Λ X) :
    IsConstructibleEtaleModule Λ F ↔
      IsConstructibleModuleSheaf B (B.obj X hX) Λ ((etaleModuleToBoundedSite Λ B hX).obj F) :=
  isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hX F

/-- IX.2.3: the constant sheaf on a finite `Λ`-module is constructible. -/
theorem isConstructibleEtaleModule_constantSheaf (X : Scheme.{u})
    (E : ModuleCat.{max (u + 1) r} Λ) [Module.Finite Λ E] :
    IsConstructibleEtaleModule Λ
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ)).obj E) :=
  Stacks.EtaleCohomology.isConstructibleEtaleModule_constantSheaf Λ X E

/-- IX.2.4 (i), "if" direction (Stacks 09YR): let `X` be quasi-compact and quasi-separated and
`(j_i : T_i ⟶ X)` immersions with constructible images covering `X`. If every `j_i^* F` is locally
constant of finite type, then `F` is constructible. (SGA asks for a finite partition; here any
cover by constructible locally closed subschemes is allowed. The converse is Stacks'
`isConstructibleModuleSheaf_iff_exists_stratification` on the bounded site.) -/
theorem isConstructibleEtaleModule_of_stratification {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (F : EtaleModules.{u, r} Λ X) {I : Type*} (T : I → Scheme.{u})
    (j : ∀ i, T i ⟶ X) [∀ i, IsImmersion (j i)]
    (hc : ∀ i, Topology.IsConstructible (Set.range (j i).base))
    (hcover : ⋃ i, Set.range (j i).base = Set.univ)
    (hF : ∀ i, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, r}
      (T i).smallEtaleTopology Λ ((etaleModuleInverseImage.{u, r} Λ (j i)).obj F)) :
    IsConstructibleEtaleModule Λ F :=
  isConstructibleEtaleModule_of_constructible_immersion_cover Λ F T j hc hcover
    fun i ↦ Scheme.isConstructibleEtaleModule_of_isLocallyConstant Λ _ (hF i)

/-- IX.2.4 (ii) (Stacks 095F): for an open covering `(U_k)` of `X`, a sheaf of `Λ`-modules `F` is
constructible iff every restriction `F|U_k` is. -/
theorem isConstructibleEtaleModule_iff_forall_restriction_opens {X : Scheme.{u}}
    (F : EtaleModules.{u, r} Λ X) {I : Type*} (U : I → X.Opens) (hU : ⨆ k, U k = ⊤) :
    IsConstructibleEtaleModule Λ F ↔
      ∀ k, IsConstructibleEtaleModule Λ ((etaleModuleRestriction.{u, r} Λ (U k).ι).obj F) :=
  isConstructibleEtaleModule_iff_forall_etaleModuleRestriction_opens Λ F U hU

/-- IX.2.4 (iii) (Stacks 095G): for every morphism `g : X' ⟶ X`, the inverse image `g^* F` of a
constructible sheaf of `Λ`-modules is constructible. -/
theorem isConstructibleEtaleModule_inverseImage {X X' : Scheme.{u}} (g : X' ⟶ X)
    (F : EtaleModules.{u, r} Λ X) (hF : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule Λ ((etaleModuleInverseImage.{u, r} Λ g).obj F) :=
  isConstructibleEtaleModule_etaleModuleInverseImage Λ g F hF

/-- IX.2.6 (i)–(iii), for sheaves of modules (Stacks 03RZ (3)): for `Λ` noetherian, the
constructible sheaves of `Λ`-modules form a weak Serre subcategory of all sheaves of
`Λ`-modules: it contains `0`, is closed under isomorphisms, kernels, cokernels (hence images,
2.6 (i)) and extensions (2.6 (ii)). The five-term form 2.6 (iii) follows by the usual argument and
is not stated; finite limits and colimits of sheaves of sets (2.6 (i bis)) are not covered. -/
theorem isWeakSerreClass_isConstructibleEtaleModule (X : Scheme.{u}) :
    (IsConstructibleEtaleModule.{u, r} Λ (X := X)).IsWeakSerreClass :=
  inferInstance

/-- IX.2.14 (i), for a closed immersion `i : Z ⟶ X` with quasi-compact open complement, `X`
quasi-compact and quasi-separated (Stacks 095R in this case): `i_* F` is constructible if `F` is. -/
theorem isConstructibleEtaleModule_directImage_of_isClosedImmersion {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : IsCompact (Set.range i.base)ᶜ) (F : EtaleModules.{u, r} Λ Z)
    (hF : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule Λ ((etaleModuleDirectImage.{u, r} Λ i).obj F) :=
  isConstructibleEtaleModule_etaleModuleDirectImage_of_isClosedImmersion Λ i hi F hF

/-- Extension by zero along a quasi-compact open immersion `ι : U ⟶ X`, `X` quasi-compact and
quasi-separated, preserves constructibility (Stacks 03S8; used throughout SGA 4 IX §2, e.g. in
the proof of IX 2.14 (ii)). -/
theorem isConstructibleEtaleModule_extensionByZero {U X : Scheme.{u}} (ι : U ⟶ X)
    [IsOpenImmersion ι] [CompactSpace U] [CompactSpace X] [QuasiSeparatedSpace X]
    (F : EtaleModules.{u, r} Λ U) (hF : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule Λ ((etaleModuleExtensionByZero.{u, r} Λ ι).obj F) :=
  isConstructibleEtaleModule_etaleModuleExtensionByZero Λ ι F hF

end General

section UniverseSucc

variable (Λ : Type (u + 1)) [CommRing Λ] [IsNoetherianRing Λ]

/-- IX.2.7.2, for sheaves of modules (Stacks 03SA (3)): on a quasi-compact quasi-separated
scheme `X`, every sheaf of `Λ`-modules on `X_ét` is a filtered colimit of constructible sheaves of
`Λ`-modules. -/
theorem exists_isFilteredColimit_isConstructibleEtaleModule {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (F : EtaleModules.{u, u + 1} Λ X) :
    ∃ (I : Type (u + 1)) (_ : SmallCategory I) (_ : IsFiltered I)
      (D : I ⥤ EtaleModules.{u, u + 1} Λ X) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧
        ∀ i, IsConstructibleEtaleModule Λ (D.obj i) :=
  Scheme.exists_isFilteredColimit_isConstructibleEtaleModule Λ F

/-- IX.2.8 (Stacks 095Q and 095G): let `f : X ⟶ Y` be a surjective morphism of quasi-compact
quasi-separated schemes. A sheaf of `Λ`-modules `F` on `Y_ét` is constructible iff `f^* F` is.
SGA assumes `f` locally of finite presentation and no finiteness on `X`, `Y`. -/
theorem isConstructibleEtaleModule_inverseImage_iff_of_surjective {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Surjective f] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (F : EtaleModules.{u, u + 1} Λ Y) :
    IsConstructibleEtaleModule Λ ((etaleModuleInverseImage.{u, u + 1} Λ f).obj F) ↔
      IsConstructibleEtaleModule Λ F :=
  ⟨isConstructibleEtaleModule_of_inverseImage_of_surjective Λ f F,
    isConstructibleEtaleModule_etaleModuleInverseImage Λ f F⟩

/-- IX.2.14 (i) (Stacks 095R): for a finite morphism of finite presentation `f : X' ⟶ X`, the
direct image `f_* F` of a constructible sheaf of `Λ`-modules is constructible. Exact (sheaves of
modules, `Λ` noetherian). -/
theorem isConstructibleEtaleModule_directImage_of_isFinite {X X' : Scheme.{u}} (f : X' ⟶ X)
    [IsFinite f] (hfp : FinitePresentation f) (F : EtaleModules.{u, u + 1} Λ X')
    (hF : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule Λ ((etaleModuleDirectImage.{u, u + 1} Λ f).obj F) :=
  isConstructibleEtaleModule_etaleModuleDirectImage_of_isFinite Λ f hfp F hF

end UniverseSucc

end SGA.SGA4.ExposeIX
