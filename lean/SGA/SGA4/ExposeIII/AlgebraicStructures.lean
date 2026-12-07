/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Pullback
import StacksFrontier.CategoryTheory.Sites.Presheaf.AlgebraicStructure.Sheaves

/-!
# SGA 4 III 1.7: inverse images of sheaves with values in a category

Let `u : C → C'` be a continuous functor between small sites. SGA looks at sheaves of groups, rings
and so on. Here the values are in any category `A` with sheafification and with left Kan extensions
along `u`; groups, rings and modules are examples.

* `restriction_isRightAdjoint`: `u_s` has a left adjoint `u^s`.
* `inverseImageIso`, `sheafifyInverseImageIso`, `inverseImage_preservesColimits`: parts 1, 2, 3.
* `isIso_inverseImage_comparison`: part 4, `u^s` commutes with "underlying set".
* `freeInverseImageIso`: part 5, `u^s` commutes with "free object".
-/

universe w w' v v' u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIII

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (u : C ⥤ D) (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) [u.IsContinuous J K] (A : Type w) [Category.{v} A]

section

variable [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F] [HasWeakSheafify K A]

/-- III.1.7: restriction along `u` has a left adjoint `u^s`, for sheaves with values in `A`. -/
theorem restriction_isRightAdjoint : (u.sheafPushforwardContinuous A J K).IsRightAdjoint :=
  inferInstance

/-- III.1.7, 1): `u^s` is "extend the presheaf along `u`, then sheafify". -/
noncomputable def inverseImageIso :
    u.sheafPullback A J K ≅ sheafToPresheaf J A ⋙ u.op.lan ⋙ presheafToSheaf K A :=
  Functor.sheafPullbackConstruction.sheafPullbackIso u A J K

/-- III.1.7, 2): sheafify and then apply `u^s`, or extend along `u` and then sheafify: the results
agree. Both are left adjoint to the same functor. -/
noncomputable def sheafifyInverseImageIso [HasWeakSheafify J A] :
    presheafToSheaf J A ⋙ u.sheafPullback A J K ≅ u.op.lan ⋙ presheafToSheaf K A :=
  Adjunction.leftAdjointUniq
    ((sheafificationAdjunction J A).comp (u.sheafAdjunctionContinuous A J K))
    (((u.op.lanAdjunction A).comp (sheafificationAdjunction K A)).ofNatIsoRight (Iso.refl _))

/-- III.1.7, 3): `u^s` commutes with colimits. -/
theorem inverseImage_preservesColimits : PreservesColimitsOfSize.{u, u} (u.sheafPullback A J K) :=
  (u.sheafAdjunctionContinuous A J K).leftAdjoint_preservesColimits

end

section

variable {A} {B : Type w'} [Category.{v'} B] (s : A ⥤ B) [J.HasSheafCompose s]
  [K.HasSheafCompose s]

/-- III.1.7, 4) (Stacks): let `s : A → B` commute with filtered colimits and with sheafification;
the
main case is "underlying set". If `u` is flat, which makes `u^s` left exact, then the canonical map
`u^s (s F) → s (u^s F)` is an isomorphism. (SGA: whenever `u^s` is left exact on sheaves of sets.)
-/
theorem isIso_inverseImage_comparison [RepresentablyFlat u]
    [HasFilteredColimitsOfSize.{u, u} A] [HasFilteredColimitsOfSize.{u, u} B]
    [PreservesFilteredColimitsOfSize.{u, u} s] [HasWeakSheafify K A] [HasWeakSheafify K B]
    [K.PreservesSheafification s] :
    IsIso ((mateEquiv (u.sheafAdjunctionContinuous A J K) (u.sheafAdjunctionContinuous B J K)).symm
      (TwoSquare.mk (u.sheafPushforwardContinuous A J K) (sheafCompose K s) (sheafCompose J s)
        (u.sheafPushforwardContinuous B J K) (𝟙 _))).natTrans :=
  Functor.isIso_mateEquiv_sheafAdjunctionContinuous u J K s

/-- III.1.7, 5): if "underlying set" has a left adjoint "free object" on both sites, then `u^s`
sends
free objects to free objects. Both composites are left adjoint to the same functor. -/
noncomputable def freeInverseImageIso [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
    [(u.sheafPushforwardContinuous B J K).IsRightAdjoint]
    {lib : Sheaf J B ⥤ Sheaf J A} {lib' : Sheaf K B ⥤ Sheaf K A}
    (adj : lib ⊣ sheafCompose J s) (adj' : lib' ⊣ sheafCompose K s) :
    lib ⋙ u.sheafPullback A J K ≅ u.sheafPullback B J K ⋙ lib' :=
  Adjunction.leftAdjointUniq (adj.comp (u.sheafAdjunctionContinuous A J K))
    (((u.sheafAdjunctionContinuous B J K).comp adj').ofNatIsoRight (Iso.refl _))

end

end SGA.SGA4.ExposeIII
