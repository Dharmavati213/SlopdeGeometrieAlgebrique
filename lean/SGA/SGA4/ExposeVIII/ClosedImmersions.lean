/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedImmersionsPushforward.SetSheafEssentialImage

/-!
# SGA 4 VIII §6: sheaves supported on a closed subscheme

SGA 4 VIII 6.3: for a closed immersion `i : Y ⟶ X` with open complement `j : U ⟶ X`, `i_*` is
fully faithful on étale sheaves of sets, and `F` is in its essential image if and only if
`j^* F` is the final sheaf.

Formalized: VIII 6.3 for sheaves with values in `Type (u + 1)` (Stacks 04CA (1)). Missing: the
abelian form VIII 6.4 on mathlib's site (Stacks proves it on the bounded small étale site,
`smallEtalePushforward_essImage_iff_abelian`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- VIII.6.3 (first assertion): for a closed immersion `i`, the direct image `i_*` of étale sheaves
of sets is fully faithful (Stacks 04CA (1)). Stated for sheaves with values in `Type (u + 1)`. -/
theorem full_and_faithful_smallEtalePushforward_of_isClosedImmersion :
    ((Stacks.EtaleCohomology.smallEtaleBaseChange i).sheafPushforwardContinuous (Type (u + 1))
        X.smallEtaleTopology Z.smallEtaleTopology).Full ∧
      ((Stacks.EtaleCohomology.smallEtaleBaseChange i).sheafPushforwardContinuous (Type (u + 1))
        X.smallEtaleTopology Z.smallEtaleTopology).Faithful :=
  ⟨(Stacks.EtaleCohomology.smallEtalePushforwardFullyFaithful.{u, 0} i).full,
    (Stacks.EtaleCohomology.smallEtalePushforwardFullyFaithful.{u, 0} i).faithful⟩

/-- VIII.6.3 (second assertion): for a closed immersion `i` with open complement `U`, an étale
sheaf of sets `F` on `X` is isomorphic to some `i_* G` if and only if its restriction to `U` is a
final sheaf (Stacks 04CA (1)). Stated for sheaves with values in `Type (u + 1)`. -/
theorem smallEtalePushforward_essImage_iff (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    ((Stacks.EtaleCohomology.smallEtaleBaseChange i).sheafPushforwardContinuous (Type (u + 1))
        X.smallEtaleTopology Z.smallEtaleTopology).essImage F ↔
      Nonempty (IsTerminal ((Stacks.EtaleCohomology.smallEtaleInverseImage.{u, 0}
        (Stacks.EtaleCohomology.openComplement i).ι).obj F)) :=
  Stacks.EtaleCohomology.smallEtalePushforward_essImage_iff.{u, 0} i F

end SGA.SGA4.ExposeVIII
