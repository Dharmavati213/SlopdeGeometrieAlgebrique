/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DerivedOpenClosedConservativity

/-!
# SGA 4, Exposé VIII, 6.4: abelian sheaves which vanish off a closed subscheme

Let `i : Z → X` be a closed immersion and `j : U → X` an open immersion onto the complement of `Z`.

* `essImage_pushforward_iff`: an abelian étale sheaf `F` on `X` is of the form `i_* G` if and only
  if `j^* F = 0`.
* `isEquivalence_pushforward_vanishing` (6.4): `i_*` is an equivalence from abelian sheaves on `Z`
  to abelian sheaves on `X` whose restriction to `U` is zero.

6.5 (the exact sequence `0 → j_! j^* F → F → i_* i^* F → 0`) is Stacks'
`Stacks.EtaleCohomology.shortExact_extensionByZero_etaleAbelianDirectImage`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeVIII

variable {Z U X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
  (hij : Set.range j.base = (Set.range i.base)ᶜ)

/-- The abelian étale sheaves on `X` whose inverse image along `j` is zero. -/
def vanishingOn : ObjectProperty (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  fun F => IsZero ((Scheme.etalePullbackAb j).obj F)

omit [IsClosedImmersion i] in
include hij in
theorem vanishingOn_pushforward (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    vanishingOn j ((Scheme.etalePushforwardAb i).obj G) :=
  (isZero_etaleRestriction_etaleAbelianDirectImage.{u, 0} i j hij G).of_iso
    ((etaleAbelianInverseImageRestrictionIso.{u, 0} j).app _)

include hij in
/-- If `j^* F = 0`, then `F → i_* i^* F` is an isomorphism. -/
theorem isIso_unit_of_vanishingOn (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : vanishingOn j F) : IsIso ((Scheme.etaleAdjunctionAb i).unit.app F) := by
  obtain ⟨w, h⟩ := shortExact_extensionByZero_etaleAbelianDirectImage.{u, 0} i j hij F
  have hr : IsZero ((etaleRestriction.{u, 0} j).obj F) :=
    hF.of_iso ((etaleAbelianInverseImageRestrictionIso.{u, 0} j).symm.app F)
  have h0 : IsZero ((extensionByZero.{u, 0} j).obj ((etaleRestriction.{u, 0} j).obj F)) :=
    (extensionByZero.{u, 0} j).map_isZero hr
  exact h.isIso_g_iff.2 h0

include hij in
/-- VIII.6.4, the image: an abelian étale sheaf on `X` is of the form `i_* G` if and only if its
restriction to the complement `U` of `Z` is zero. -/
theorem essImage_pushforward_iff (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (Scheme.etalePushforwardAb i).essImage F ↔ vanishingOn j F := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    exact (vanishingOn_pushforward i j hij G).of_iso ((Scheme.etalePullbackAb j).mapIso e.symm)
  · intro hF
    have := isIso_unit_of_vanishingOn i j hij F hF
    exact ⟨_, ⟨(asIso ((Scheme.etaleAdjunctionAb i).unit.app F)).symm⟩⟩

/-- `i_*` as a functor to the abelian étale sheaves on `X` whose restriction to `U` is zero. -/
noncomputable def pushforwardVanishing :
    Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ (vanishingOn j).FullSubcategory :=
  (vanishingOn j).lift (Scheme.etalePushforwardAb i) (vanishingOn_pushforward i j hij)

/-- VIII.6.4: `i_*` is an equivalence from the abelian étale sheaves on `Z` to the abelian étale
sheaves on `X` whose restriction to the complement `U` of `Z` is zero. -/
theorem isEquivalence_pushforward_vanishing : (pushforwardVanishing i j hij).IsEquivalence := by
  let ff := etaleAbelianDirectImageFullyFaithful.{u, 0} i
  have : (Scheme.etalePushforwardAb i).Full := ff.full
  have : (Scheme.etalePushforwardAb i).Faithful := ff.faithful
  have h1 : (pushforwardVanishing i j hij).Full :=
    inferInstanceAs ((vanishingOn j).lift (Scheme.etalePushforwardAb i) _).Full
  have h2 : (pushforwardVanishing i j hij).Faithful :=
    inferInstanceAs ((vanishingOn j).lift (Scheme.etalePushforwardAb i) _).Faithful
  have h3 : (pushforwardVanishing i j hij).EssSurj := ⟨fun F => by
    obtain ⟨G, ⟨e⟩⟩ := (essImage_pushforward_iff i j hij F.obj).2 F.property
    exact ⟨G, ⟨(vanishingOn j).isoMk e⟩⟩⟩
  exact { }

end SGA.SGA4.ExposeVIII
