/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth
import SGA.SGA1.ExposeXIII.SpecializationFiniteStalks
import SGA.SGA1.ExposeXIII.SpecializationR1OverBase
import SGA.SGA1.ExposeXIII.TamePrimeToPCorollaries

/-!
# SGA 1, Exposé XIII, 2.9

Let `f : X ⟶ S` be proper and smooth, and `U` the complement of a divisor with normal crossings relative to `S`. Let `F` be a locally constant sheaf of finite groups on `U`, whose
orders are invertible on `S`, and which is tame.

* `isConstantAlongSpecializations_directImageR1_of_isTamelyRamifiedSheaf`: the specialization maps of `R¹f_* F` are bijective.
* `isLocallyConstantFiniteSheaf_directImageR1_of_isTamelyRamifiedSheaf`: so `R¹f_* F` is locally constant with finite values, if `S` is locally noetherian and the fibres of
  `R¹f_* F` are finite. The finiteness of the fibres is not proved here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (hL : IsLocallyConstantIndLGroup (primesInvertibleOn S) F)
  (htame : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U (groupSheaf hF)) (hprime : IsPrimeToResidueChars f (U : Set X)ᶜ U (groupSheaf hF))

include hY hfin hL htame hprime in
/-- **XIII 2.9**, the specialization maps: let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to `S`, and `F` a locally constant
sheaf of finite groups on `U` whose orders are invertible on `S`, tame relative to `S`. The specialization maps of `R¹f_* F` are bijective. (The hypothesis `hprime` says that the
orders are prime to the characteristics of the geometric fibres at the maximal points of the divisor.) -/
theorem isConstantAlongSpecializations_directImageR1_of_isTamelyRamifiedSheaf : IsConstantAlongSpecializations (directImageR1 (U.ι ≫ f) hF) :=
  isConstantAlongSpecializations_directImageR1 hL
    (isCohomologicallyProperLEOneGroup_restrict_of_isProper (Y := (U : Set X)ᶜ) f (compl_compl _).symm hY hF hfin htame hprime)
    (localAsphericitySmoothStatement (U.ι ≫ f)).isLocallyAcyclicFor

include hY hfin hL htame hprime in
/-- **XIII 2.9**, if `S` is locally noetherian and the fibres of `R¹f_* F` are finite: then `R¹f_* F` is locally constant with finite values. (SGA proves that the fibres are finite,
and does not suppose that `S` is locally noetherian.) -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_isTamelyRamifiedSheaf [IsLocallyNoetherian S]
    (hR : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S),
      Finite (((etalePullback ξ).obj (directImageR1 (U.ι ≫ f) hF)).obj.obj (op (Scheme.Etale.top (Spec (.of Ω)))))) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) hF) :=
  isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_directImageR1_of_isTamelyRamifiedSheaf f hY hF hfin hL htame hprime) hR

end SGA.SGA1.ExposeXIII
