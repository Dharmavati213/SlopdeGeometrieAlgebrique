/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOverASheafOfSets
import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction
import SGA.SGA4.ExposeV.FlasqueSheaves

/-!
# SGA 4 V 2.2, 4.11 (1): cohomology and flasque sheaves on a slice topos

`(C, J)` is a small site, and `K` is a sheaf of sets on it. The slice topos `E/K` is the topos of
the
site of elements of `K`. Its objects are the pairs `(X, x)` with `x ∈ K(X)`. The functor `j_K^*` is
restriction to this site; it is Stacks' `SheafOfSets.inverseImage`. Sheaves of coefficients are
abelian sheaves.

* `cohomologyOverSheafEquiv`: 2.2, `H^q(K, F) = H^q(E/K, j_K^* F)` (Stacks 07A0).
* `isTotallyAcyclic_inverseImage`, `injective_inverseImage`: 4.11 (1).
-/

universe w w₁ w₂

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) (K : Sheaf J (Type w))

instance preservesFiniteLimits_extensionByZero :
    PreservesFiniteLimits (SheafOfSets.extensionByZero J K) :=
  ((exact_iff_preservesInjectiveObjects_of_adjunction (SheafOfSets.inverseImage J K)
    (SheafOfSets.extensionByZero J K) (SheafOfSets.extensionByZeroAdjunction J K)).2.2
      inferInstance).1

/-- V.2.2 (Stacks 07A0): `H^q(K, F) = H^q(E/K, j_K^* F)`, for an abelian sheaf `F` and an object `K`
of the topos. -/
noncomputable def cohomologyOverSheafEquiv [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{w} (Sheaf (SheafOfSets.localizedTopology J K) AddCommGrpCat.{w})]
    (F : Sheaf J AddCommGrpCat.{w}) (q : ℕ) :
    cohomologyOverSheaf.{w} J K F q ≃+ Sheaf.H ((SheafOfSets.inverseImage J K).obj F) q :=
  ((SheafOfSets.cohomologyOnSheafIso J K q).app F).addCommGroupIsoToAddEquiv

/-- V.4.11 (1), flasque case, abelian sheaves: if `F` is flasque, then so is `j_K^* F`. -/
theorem isTotallyAcyclic_inverseImage [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{w₁} (Sheaf (SheafOfSets.localizedTopology J K) AddCommGrpCat.{w})]
    {F : Sheaf J AddCommGrpCat.{w}} (hF : IsTotallyAcyclic.{w₂} J F) :
    IsTotallyAcyclic.{w₁} (SheafOfSets.localizedTopology J K)
      ((SheafOfSets.inverseImage J K).obj F) :=
  isTotallyAcyclic_pushforward (K := SheafOfSets.localizedTopology J K)
    (CostructuredArrow.proj (yoneda (C := C)) K.obj) hF

/-- V.4.11 (1), injective case, abelian sheaves (Stacks 07A0): if `F` is injective, then so is
`j_K^* F`. -/
theorem injective_inverseImage (F : Sheaf J AddCommGrpCat.{w}) [Injective F] :
    Injective ((SheafOfSets.inverseImage J K).obj F) :=
  (SheafOfSets.inverseImage J K).injective_obj F

end SGA.SGA4.ExposeV
