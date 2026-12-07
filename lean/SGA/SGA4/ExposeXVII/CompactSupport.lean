/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/OpenClosedTriangle.lean
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/ProperBaseChange.lean
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/CompactificationIndependence/Independence.lean
-- They were changed for this repository.
import SGA.Foundations.Etale.CompactSupportFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula

/-!
# SGA 4 XVII §3, §5.1–5.2: cohomology with proper supports

SGA 4 XVII defines, for a compactifiable morphism `f : X ⟶ Y` (XVII 3.2: `f` factors as an open
immersion `j` followed by a proper morphism `f̄`), the direct image with proper supports
`Rf_! = Rf̄_* ∘ j_!` on complexes of torsion sheaves (XVII 5.1.8), shows that it does not depend on
the factorization and is compatible with composition (5.1.8 (a)), commutes with base change
(5.2.6), computes stalks as cohomology with proper supports of the fibres (5.2.8), has
cohomological amplitude `≤ 2d` (5.2.8.1) and satisfies the projection formula (5.2.9).

Formalized here, from the Stacks Project in Lean (on mathlib's small étale site, with sheaves of
`Λ`-modules for a ring `Λ : Type`, `Stacks.EtaleCohomology.EtaleModules Λ X`, and
`D⁺_tors(X_ét, Λ)` the bounded below complexes with torsion cohomology sheaves, XVII 5.1.13):

* Nagata's theorem: a separated morphism of finite type over a quasi-compact quasi-separated base
  is compactifiable (`hasCompactification_of_isSeparated`, Stacks 0F41). SGA does not use it: XVII
  works with the morphisms assumed compactifiable (3.2.1), and 3.2.2 (ii) is the quasi-finite case;
* XVII 3.2.6 (ii): the compactifications of a morphism form a cofiltered category
  (`isCofiltered_compactificationOf`);
* XVII 5.1.8: `Rf_!` through the chosen compactification (`Scheme.Hom.etaleDerivedLowerShriek`)
  and its independence of the compactification
  (`derivedLowerShriek_independent_of_compactification`,
  Stacks 0F7I), the transitivity isomorphisms (`etaleDerivedLowerShriekCompIso`, Stacks 0F7J)
  and their associativity (`etaleDerivedLowerShriekCompIso_assoc`, Stacks 0F7K), and
  `Rf_! ≅ Rf_*` for `f` proper (`etaleDerivedLowerShriekIsoOfIsProper`);
* XVII 5.1.16, the exact triangle of an open subscheme and its closed complement
  (`exists_distTriang_derivedLowerShriek_openClosed`, Stacks 0GKP);
* XVII 5.2.6, base change (`etaleDerivedLowerShriekBaseChangeIso`, Stacks 0F7L);
* XVII 5.2.8, the fibres of `Rf_!` (`compactlySupportedCohomologyBaseChangeIso`, Stacks 0GK0);
* XVII 5.2.8.1, finite cohomological amplitude (`exists_amplitude_etaleDerivedLowerShriek`,
  Stacks 0G2A), with an unspecified bound `N` instead of SGA's `2d`;
* XVII 5.2.9, the projection formula (`isIso_etaleDerivedLowerShriekTensorMap`, Stacks 0GL5), on
  the unbounded derived category for a torsion commutative ring.

Differences with SGA: Stacks works with a constant ring `Λ` (SGA allows a sheaf of rings on the
base), and with schemes `X`, `Y` quasi-compact and quasi-separated (SGA: `Y` quasi-compact
quasi-separated, the general case by gluing in XVII 3.3). The pseudofunctor `f ↦ Rf_!` of
5.1.8 is given by its components (functors, transitivity isomorphisms and associativity), not
packaged as a pseudofunctor. Missing: the gluing formalism of XVII 3.3, the non-abelian variants
5.1.11–5.1.15, Tor-dimension 5.2.10–5.2.11, Künneth 5.4, 5.5, and §6–7 (the traces of §6.2 exist
in Stacks on the bounded site only); constructibility 5.3.6 and finiteness 5.3.8.
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard

/-! ### Compactifications (XVII 3.2) -/

/-- Nagata's compactification theorem (Stacks 0F41), which contains XVII.3.2.2 (ii) (a separated
quasi-finite morphism is compactifiable): a separated morphism of finite type `f : X ⟶ S` with `S`
quasi-compact and quasi-separated factors as a quasi-compact open immersion followed by a proper
morphism. SGA's notion (XVII 3.2.1) is relative to a base over which `P` is proper and allows
separated quasi-finite morphisms instead of open immersions; here the base is the target. -/
theorem hasCompactification_of_isSeparated {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace S]
    [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    HasCompactification f :=
  hasCompactification_of_compactSpace_quasiSeparatedSpace f

/-- XVII.3.2.6 (ii) (Stacks 0ATU): the compactifications of a separated morphism of finite type over
a quasi-compact quasi-separated base form a cofiltered category. -/
theorem isCofiltered_compactificationOf {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace S]
    [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    IsCofiltered (CompactificationOf (Over.mk f)) :=
  inferInstance

/-! ### The functor `Rf_!` (XVII 5.1) -/

section Definition

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f] (Λ : Type) [Ring Λ]

/-- XVII.5.1.8, independence of the compactification (Stacks 0F7I): for `f` separated of finite
type over a quasi-compact quasi-separated base, `f` has a compactification, and the functors
`Rf_! = Rf̄_* ∘ j_!` on `D⁺_tors(X_ét, Λ)` computed through any two compactifications `j`, `k`
are related by isomorphisms `Rf_!^j ≅ Rf_!^k` which compose and, along a morphism of
compactifications, are the canonical ones. `Scheme.Hom.etaleDerivedLowerShriek f Λ` is `Rf_!`
through a chosen compactification. -/
theorem derivedLowerShriek_independent_of_compactification :
    (∃ j : CompactificationOf (Over.mk f), QuasiCompact j.immersion) ∧
      (∀ j k l : CompactificationOf (Over.mk f),
        derivedLowerShriekCompactificationIso f j k Λ ≪≫
            derivedLowerShriekCompactificationIso f k l Λ =
          derivedLowerShriekCompactificationIso f j l Λ) ∧
      ∀ {j k : CompactificationOf (Over.mk f)} (g : j ⟶ k),
        derivedLowerShriekCompactificationIso f k j Λ = derivedLowerShriekHomIso Λ g :=
  Stacks.EtaleCohomology.derivedLowerShriek_independent_of_compactification f Λ

end Definition

section Proper

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsProper f]
  (Λ : Type) [Ring Λ]

/- With the Stacks library imported, instance search for `LocallyOfFiniteType f` from `IsProper f`
times out unless the projection is tried first. -/
attribute [local instance high] IsProper.toLocallyOfFiniteType

/-- XVII.5.1.8 (a) (ii), proper morphisms: for `f` proper, `Rf_! ≅ Rf_*` on `D⁺_tors(X_ét, Λ)`. -/
noncomputable def etaleDerivedLowerShriekIsoOfIsProper :
    (isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ≅
      (isTorsionPlus.{u, 0} Λ X).ι ⋙ etaleModuleDerivedDirectImage.{u, 0} Λ f :=
  f.etaleDerivedLowerShriekIsoOfIsProper Λ

end Proper

section Composition

variable {X Y Z T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) [CompactSpace X]
  [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Z]
  [QuasiSeparatedSpace Z] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g] (Λ : Type) [Ring Λ]

/-- XVII.5.1.8 (a), the transitivity isomorphisms `c_{g,f} : R(g ∘ f)_! ≅ Rg_! ∘ Rf_!` on
`D⁺_tors(X_ét, Λ)` (Stacks 0F7J), for separated morphisms of finite type between quasi-compact
quasi-separated schemes. -/
noncomputable def etaleDerivedLowerShriekCompIso :
    (isTorsionPlus.{u, 0} Λ X).ι ⋙ (f ≫ g).etaleDerivedLowerShriek Λ ≅
      (isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ⋙
        g.etaleDerivedLowerShriek Λ :=
  f.etaleDerivedLowerShriekCompIso g Λ

/-- XVII.5.1.8 (a) (i), the cocycle condition (Stacks 0F7K): the two
isomorphisms `R(h ∘ g ∘ f)_! ≅ Rh_! ∘ Rg_! ∘ Rf_!` coincide. -/
theorem etaleDerivedLowerShriekCompIso_assoc [CompactSpace T] [QuasiSeparatedSpace T]
    [IsSeparated h] [LocallyOfFiniteType h] [QuasiCompact h]
    (K : (isTorsionPlus.{u, 0} Λ X).FullSubcategory) :
    (f.etaleDerivedLowerShriekCompIso (g ≫ h) Λ).hom.app K ≫
        (g.etaleDerivedLowerShriekCompIso h Λ).hom.app
          ⟨(f.etaleDerivedLowerShriek Λ).obj K.obj,
            isTorsionPlus_derivedLowerShriek_obj Λ f _ K.obj K.property⟩ =
      ((f ≫ g).etaleDerivedLowerShriekCompIso h Λ).hom.app K ≫
        (h.etaleDerivedLowerShriek Λ).map ((f.etaleDerivedLowerShriekCompIso g Λ).hom.app K) :=
  Scheme.Hom.etaleDerivedLowerShriekCompIso_assoc f g h Λ K

end Composition

section OpenClosed

variable (Λ : Type r) [Ring Λ] {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) {U Z : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]
  (i : Z ⟶ X) [IsClosedImmersion i]

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- XVII.5.1.16 (Stacks 0GKP), on `D⁺(X_ét, Λ)`: for `U ⊆ X` open with closed complement `Z`, and
`g = f|_U`, `h = f|_Z`, there is an exact triangle
`Rg_!(K|_U) → Rf_! K → Rh_!(K|_Z) → Rg_!(K|_U)[1]` in `D⁺(Y_ét, Λ)`. Here `Rf_!` is computed through
a compactification `j` of `f`, and `Rg_!`, `Rh_!` through the compactifications it induces. Only the
existence of a triangle is stated; its maps are not identified. -/
theorem exists_distTriang_derivedLowerShriek_openClosed
    (hij : Set.range jU.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory.Plus (EtaleModules.{u, r} Λ X)) :
    ∃ (a : (derivedLowerShriek.{u, r} (jU ≫ f) (j.restrictOpen jU) Λ).obj
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategoryPlus.obj K) ⟶
        (derivedLowerShriek.{u, r} f j Λ).obj K)
      (b : (derivedLowerShriek.{u, r} f j Λ).obj K ⟶
        (derivedLowerShriek.{u, r} (i ≫ f) (j.restrictClosed i) Λ).obj
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategoryPlus.obj K))
      (c : (derivedLowerShriek.{u, r} (i ≫ f) (j.restrictClosed i) Λ).obj
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategoryPlus.obj K) ⟶
        ((derivedLowerShriek.{u, r} (jU ≫ f) (j.restrictOpen jU) Λ).obj
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategoryPlus.obj K))⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk a b c ∈ distTriang _ :=
  (Stacks.EtaleCohomology.exists_distTriang_derivedLowerShriek_openClosed Λ j jU i hij).1 K

/-- XVII.5.1.16 (Stacks 0GKP), on the unbounded `D(X_ét, Λ)`, the category SGA uses (with torsion
coefficients); see `exists_distTriang_derivedLowerShriek_openClosed`. -/
theorem exists_distTriang_derivedLowerShriekUnbounded_openClosed
    (hij : Set.range jU.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory (EtaleModules.{u, r} Λ X)) :
    ∃ (a : (derivedLowerShriekUnbounded.{u, r} (jU ≫ f) (j.restrictOpen jU) Λ).obj
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategory.obj K) ⟶
        (derivedLowerShriekUnbounded.{u, r} f j Λ).obj K)
      (b : (derivedLowerShriekUnbounded.{u, r} f j Λ).obj K ⟶
        (derivedLowerShriekUnbounded.{u, r} (i ≫ f) (j.restrictClosed i) Λ).obj
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategory.obj K))
      (c : (derivedLowerShriekUnbounded.{u, r} (i ≫ f) (j.restrictClosed i) Λ).obj
          ((etaleModuleInverseImage.{u, r} Λ i).mapDerivedCategory.obj K) ⟶
        ((derivedLowerShriekUnbounded.{u, r} (jU ≫ f) (j.restrictOpen jU) Λ).obj
          ((etaleModuleRestriction.{u, r} Λ jU).mapDerivedCategory.obj K))⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk a b c ∈ distTriang _ :=
  (Stacks.EtaleCohomology.exists_distTriang_derivedLowerShriek_openClosed Λ j jU i hij).2 K

end OpenClosed

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  (sq : IsPullback g' f' f g) (Λ : Type) [Ring Λ]

/-- XVII.5.2.6 (base change for `Rf_!`; Stacks 0F7L): for a cartesian square `X' = X ×_Y Y'` with
`Y`, `Y'` quasi-compact and quasi-separated and `f` separated of finite type,
`g^* ∘ Rf_! ≅ Rf'_! ∘ g'^*` on `D⁺_tors(X_ét, Λ)`. -/
noncomputable def etaleDerivedLowerShriekBaseChangeIso [CompactSpace Y] [QuasiSeparatedSpace Y]
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f'] [LocallyOfFiniteType f'] [QuasiCompact f'] :
    (isTorsionPlus.{u, 0} Λ X).ι ⋙ f.etaleDerivedLowerShriek Λ ⋙
        etaleModuleDerivedInverseImagePlus.{u, 0} Λ g ≅
      (isTorsionPlus.{u, 0} Λ X).ι ⋙ etaleModuleDerivedInverseImagePlus.{u, 0} Λ g' ⋙
        f'.etaleDerivedLowerShriek Λ :=
  Scheme.Hom.etaleDerivedLowerShriekBaseChangeIso sq Λ

/-- XVII.5.2.8 (the fibres of `Rf_!`; Stacks 0GK0): for a geometric point (more generally any
point) `ȳ : Spec k ⟶ Y` with fibre `X_ȳ = X ×_Y Spec k`, and `K ∈ D⁺_tors(X_ét, Λ)`,
`RΓ(Spec k, ȳ^* Rf_! K) ≅ RΓ_c(X_ȳ, K|X_ȳ)`; for `k` separably closed the left side is the stalk
`(Rf_! K)_ȳ`. Both sides are computed through a compactification `j` of `f` and its base change. -/
noncomputable def compactlySupportedCohomologyBaseChangeIso {k : Type u} [Field k]
    {f : X ⟶ Y} {g : Spec (.of k) ⟶ Y} {g' : X' ⟶ X} {f' : X' ⟶ Spec (.of k)}
    [LocallyOfFiniteType f'] [QuasiCompact f'] [IsSeparated f'] (sq : IsPullback g' f' f g)
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (hK : isTorsionPlus.{u, 0} Λ X K) :
    (etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of k))).obj
        ((etaleModuleDerivedInverseImagePlus.{u, 0} Λ g).obj
          ((derivedLowerShriek.{u, 0} f j Λ).obj K)) ≅
      (compactlySupportedCohomology.{u, 0} k f' (j.baseChange sq) Λ).obj
        ((etaleModuleDerivedInverseImagePlus.{u, 0} Λ g').obj K) :=
  Stacks.EtaleCohomology.compactlySupportedCohomologyBaseChangeIso Λ sq j K hK

end BaseChange

section Amplitude

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f] (Λ : Type) [Ring Λ]

/-- XVII.5.2.8.1 (finite cohomological amplitude of `Rf_!`; Stacks 0G2A (3)): there is an integer
`N` such that for every `E ∈ D⁺_tors(X_ét, Λ)` concentrated in degrees `≥ a` (resp. `≤ b`),
`Rf_! E` is concentrated in degrees `≥ a` (resp. `≤ b + N`). Weaker than SGA, which gives `N = 2d`,
`d` a bound for the dimension of the fibres of `f`. -/
theorem exists_amplitude_etaleDerivedLowerShriek :
    ∃ N : ℕ, ∀ E : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X), isTorsionPlus.{u, 0} Λ X E →
      (∀ a : ℤ, E.IsGE a → ((f.etaleDerivedLowerShriek Λ).obj E).IsGE a) ∧
        ∀ b : ℤ, E.IsLE b →
          (DerivedCategory.Plus.ι.obj ((f.etaleDerivedLowerShriek Λ).obj E)).IsLE (b + N) := by
  obtain ⟨N, hN, -⟩ := exists_bounded_derivedLowerShriek Λ f f.chosenCompactification
  exact ⟨N, fun E hE ↦ ⟨(hN E hE).2.2.1, (hN E hE).2.2.2⟩⟩

end Amplitude

section ProjectionFormula

/-- XVII.5.2.9 (projection formula; Stacks 0GL5): for `f : X ⟶ Y` separated of finite type
between quasi-compact quasi-separated schemes and `Λ` a commutative ring with `n = 0` in `Λ` for
some `n > 0`, the canonical map `Rf_! E ⊗^L_Λ K → Rf_!(E ⊗^L_Λ f^* K)` is an isomorphism for all
`E ∈ D(X_ét, Λ)` and `K ∈ D(Y_ét, Λ)`. SGA takes bounded above complexes and a sheaf of rings on
the base; here `E`, `K` are unbounded, and `Λ` is a constant commutative ring. -/
theorem isIso_etaleDerivedLowerShriekTensorMap (Λ : Type) [CommRing Λ] (n : ℕ) (hn : 0 < n)
    (hΛ : (n : Λ) = 0) {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (E : DerivedCategory (EtaleModules.{u, 0} Λ X))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    IsIso (derivedLowerShriekUnboundedTensorMap.{u, 0} Λ f.chosenCompactification E K) :=
  (Stacks.EtaleCohomology.isIso_derivedLowerShriekUnboundedTensorMap Λ n hn hΛ f).2 _ E K

end ProjectionFormula

end SGA.SGA4.ExposeXVII
