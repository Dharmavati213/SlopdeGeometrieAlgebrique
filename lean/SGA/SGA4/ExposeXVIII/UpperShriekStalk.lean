/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.UpperShriek
import SGA.Foundations.Etale.AffineEtalePoint

/-!
# SGA 4, Exposé XVIII, 3.1.17 (i) at a point, for `Rf^!` (Example 3.1.18)

`derivedUpperShriek_homology_affineEtale` (Stacks 0GLK) gives the sheaf form: on affine étale objects, the
cohomology sheaf `ℋ^m(Rf^! K)` is the sheaf associated to the presheaf `U ↦ Ext^m(K(U), K)`, where
`K(U) = R(U → Y)_! Λ`. Here we take stalks at a geometric point `s : Spec Ω ⟶ X`.

* `nonempty_derivedUpperShriek_homology_stalk_iso`: the stalk of `ℋ^m(Rf^! K)` at the point `pointAffineEtale s` of
  the affine étale site is the colimit of `Ext^m(K(U), K)` over the affine étale neighbourhoods `U` of `s` (this is
  the presheaf stalk).
* `nonempty_derivedUpperShriek_homology_stalkSmallEtale_iso`: the same for the stalk at `s` on the small étale site
  `X_ét` itself.

Differences from SGA. SGA's colimit runs over all étale neighbourhoods `V(x)`; here it runs over the affine ones,
which are cofinal (`exists_precomp_affineEtaleSpec_hom`), so the colimit is the same. The ring `Λ` is a constant
ring killed by `n > 0`, `f` is separated of finite type between quasi-compact quasi-separated schemes, and `Rf^!` is
computed through a chosen compactification `j` (as in `derivedUpperShriek_homology_affineEtale`). The stalks are of
the underlying abelian groups, lifted to the universe `u + 2`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

variable (Λ : Type) [CommRing Λ] (n : ℕ) (hn : 0 < n) (hΛ : (n : Λ) = 0) {X Y : Scheme.{u}} (f : X ⟶ Y)
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] (j : CompactificationOf (Over.mk f))
  (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) (m : ℤ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- XVIII.3.1.17 (i) at a point, for `Rf^!` (Example 3.1.18): the stalk of `ℋ^m(Rf^! K)` at the geometric point
`s` is the colimit of `Ext^m(K(U), K) = Hom_{D(Y)}(R(U → Y)_! Λ, K[m])` over the affine étale neighbourhoods `U`
of `s`. The left side is the stalk at the point `pointAffineEtale s` of the affine étale site; the right side is,
by definition, the colimit over the neighbourhoods. Differences from SGA: see the module docstring. -/
theorem nonempty_derivedUpperShriek_homology_stalk_iso :
    letI := DerivedUpperShriek.isLeftAdjoint_derivedLowerShriekUnbounded Λ n hn hΛ f j
    Nonempty ((Scheme.pointAffineEtale s).sheafFiber.obj
        ((affineEtaleAbelianRestriction.{u, 0} Λ X).obj ((DerivedCategory.homologyFunctor _ m).obj
          ((derivedLowerShriekUnbounded.{u, 0} f j Λ).rightAdjoint.obj K))) ≅
      (Scheme.pointAffineEtale s).presheafFiber.obj
        (affineEtaleLowerShriekHomPresheafUnbounded.{u, 0} f j Λ K m)) := by
  obtain ⟨e⟩ := derivedUpperShriek_homology_affineEtale Λ n hn hΛ f j K m
  exact ⟨(Scheme.pointAffineEtale s).sheafFiber.mapIso e.symm ≪≫
    ((Scheme.pointAffineEtale s).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u + 1 + 1}).app _⟩

/-- XVIII.3.1.17 (i) at a point, for `Rf^!`, on the small étale site `X_ét`: the stalk at `s` of the sheaf of
abelian groups underlying `ℋ^m(Rf^! K)` (lifted to the universe `u + 2`) is the colimit of `Ext^m(K(U), K)` over
the affine étale neighbourhoods `U` of `s`. Differences from SGA: see the module docstring. -/
theorem nonempty_derivedUpperShriek_homology_stalkSmallEtale_iso :
    letI := DerivedUpperShriek.isLeftAdjoint_derivedLowerShriekUnbounded Λ n hn hΛ f j
    Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) ⋙
          sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{u + 1 + 1}).obj
          ((DerivedCategory.homologyFunctor _ m).obj
            ((derivedLowerShriekUnbounded.{u, 0} f j Λ).rightAdjoint.obj K))) ≅
      (Scheme.pointAffineEtale s).presheafFiber.obj
        (affineEtaleLowerShriekHomPresheafUnbounded.{u, 0} f j Λ K m)) := by
  obtain ⟨e⟩ := nonempty_derivedUpperShriek_homology_stalk_iso Λ n hn hΛ f j K m s
  exact ⟨(Scheme.presheafFiberPointAffineEtaleIso s _).symm ≪≫ e⟩

end SGA.SGA4.ExposeXVIII
