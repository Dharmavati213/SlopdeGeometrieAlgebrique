/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import SGA.SGA1.ExposeXIII.ConstructibleGroupEmbedding
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafPushforwardNormal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FinitePushforwardEmbedding

/-!
# SGA 4, Exposé IX, 2.14 (ii) for abelian sheaves and for groups, and 2.14.1

* 2.14 (ii): a constructible abelian sheaf embeds in a finite sum of direct images of constant sheaves
  (`exists_mono_biproduct_constantSheaf`).
* 2.14 (ii) for sheaves of groups: such a sheaf, if it is constructible as a sheaf of sets, embeds in the direct image, by an
  integral morphism, of a constant sheaf of finite groups (`embedsInConstant_group`).
* 2.14.1, second part: let `X` be an integral normal scheme. A constant sheaf on `X` is the direct image of the constant sheaf on
  the generic point (`isIso_constantSheaf_genericPoint`), or on a nonempty open subset (`isIso_constantSheaf_open`).
  SGA asks that `X` is geometrically unibranch, which is weaker.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

attribute [local instance 3000] Abelian.hasFiniteBiproducts

/-- IX.2.14 (ii), for abelian sheaves (Stacks 09Z7): let `X` be quasi-compact and quasi-separated. Every constructible abelian
sheaf on `X` embeds in a finite sum of sheaves `p_* M`, with `p` finite of finite presentation and `M` a constant sheaf of
finite abelian groups. -/
theorem exists_mono_biproduct_constantSheaf (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : IsConstructibleSmallEtaleAbelianSheaf.{u, 0} F) :
    ∃ (J : Type) (_ : Finite J) (Y : J → Scheme.{u}) (p : ∀ j, Y j ⟶ X) (_ : ∀ j, IsFinite (p j))
      (_ : ∀ j, FinitePresentation (p j)) (M : J → AddCommGrpCat.{u + 1}) (_ : ∀ j, Finite (M j))
      (m : F ⟶ ⨁ fun j => (etaleAbelianDirectImage.{u, 0} (p j)).obj
        ((constantSheaf (Y j).smallEtaleTopology AddCommGrpCat.{u + 1}).obj (M j))), Mono m :=
  exists_mono_biproduct_etaleAbelianDirectImage_constantSheaf_of_qcqs X F hF

/-- IX.2.14 (ii), for sheaves of groups (proved for SGA 1 XIII.5.7): let `X` be quasi-compact and quasi-separated. A sheaf of groups on
`X` that is constructible as a sheaf of sets embeds in `p_* C`, with `p` integral and `C` a constant sheaf of finite groups. (SGA:
`p` is finite, and there is a finite product.) -/
theorem embedsInConstant_group {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))
    (hc : Scheme.IsConstructibleSheaf (SGA.SGA1.ExposeXIII.groupSheaf hG)) : SGA.SGA1.ExposeXIII.EmbedsInConstant G :=
  SGA.SGA1.ExposeXIII.embedsInConstant_of_isConstructibleSheaf hG hc

/-- IX.2.14.1, for the generic point of an integral normal scheme (Stacks 09Z5): the constant sheaf on `X` is the direct image of
the constant sheaf on the generic point. -/
theorem isIso_constantSheaf_genericPoint (X : Scheme.{u}) [IsIntegral X] [IsNormal X] (C : Type (u + 1)) :
    IsIso (constantSheafPushforwardComparison.{u, 0} (genericPointInclusion X) C) :=
  isIso_constantSheafPushforwardComparison_genericPointInclusion X C

/-- IX.2.14.1, for a nonempty open subset of an integral normal scheme (Stacks 09Z5): the constant sheaf on `X` is the direct image
of the constant sheaf on `U`. -/
theorem isIso_constantSheaf_open {X : Scheme.{u}} [IsIntegral X] [IsNormal X] (U : X.Opens) (hU : (U : Set X).Nonempty)
    (C : Type (u + 1)) : IsIso (constantSheafPushforwardComparison.{u, 0} U.ι C) :=
  isIso_constantSheafPushforwardComparison_opensIota U hU C

end SGA.SGA4.ExposeIX
