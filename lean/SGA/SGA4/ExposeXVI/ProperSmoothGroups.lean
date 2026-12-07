/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperSmoothHomotopySequence
import SGA.SGA4.ExposeXV.LocalAsphericity
import SGA.SGA4.ExposeXVI.ProperLocallyAcyclicGroups

/-!
# SGA 4 XVI 2.2 for sheaves of groups

Let `f : X ⟶ Y` be a proper and smooth morphism, and `L` the set of the primes which are not residue characteristics of `Y`.

* `isConstantAlongSpecializations_directImageR1_of_smooth`: if `F` is a locally constant sheaf of ind-`L`-groups on `X`, the specialization maps of `R¹f_* F` are bijective.
* `isLocallyConstantFiniteSheaf_directImageR1_of_smooth`: if `R¹f_* F` is also constructible, it is locally constant.
* `isLocallyConstantFiniteSheaf_directImageR1_locConstGroup`: if `F` is a constant finite `L`-group, the geometric fibres of `f` are connected and `Y` is locally noetherian, then
  `R¹f_* F` is locally constant with finite values.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup)
open SGA.SGA1.ExposeXIII

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [IsProper f] [Smooth f]

/-- XVI.2.2 for `q = 1`, the specialization maps: let `f` be proper and smooth, `L` the set of the primes which are not residue characteristics of `Y`, and `F` a locally constant
sheaf of ind-`L`-groups on `X`. Then the specialization maps of `R¹f_* F` are bijective. -/
theorem isConstantAlongSpecializations_directImageR1_of_smooth {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hL : IsLocallyConstantIndLGroup (primesInvertibleOn Y) F) :
    IsConstantAlongSpecializations (directImageR1 f hF) :=
  isConstantAlongSpecializations_directImageR1_of_isProper hF (isLocallyOneAspherical_of_smooth_base f) hL

/-- XVI.2.2 for `q = 1`: with the same hypotheses, if `R¹f_* F` is constructible, it is locally constant with finite values. (In SGA, `F` is constructible and `R¹f_* F` is
constructible by XIV.1.1. Here `R¹f_* F` is supposed to be constructible, locally for the étale topology of `Y`. SGA forgets to say here that `F` is locally constant.) -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_smooth {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hL : IsLocallyConstantIndLGroup (primesInvertibleOn Y) F)
    (hc : IsEtaleLocallyConstructible (directImageR1 f hF)) : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f hF) :=
  isLocallyConstantFiniteSheaf_directImageR1_of_isProper hF (isLocallyOneAspherical_of_smooth_base f) hL hc

/-- XVI.2.2 for `q = 1` and a constant group: let `f` be proper and smooth with connected geometric fibres, `Y` locally noetherian, and `C` a finite group whose order is invertible on
`Y`. Then `R¹f_* C` is locally constant with finite values. (In SGA, `Y` is any scheme, the fibres need not be connected, and the group is locally constant.) -/
theorem isLocallyConstantFiniteSheaf_directImageR1_locConstGroup [GeometricallyConnected f] [IsLocallyNoetherian Y] (C : Type u) [Group C]
    (hC : IsLGroup (primesInvertibleOn Y) C) : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)) := by
  have hfin : Finite C := hC.1
  exact isLocallyConstantFiniteSheaf_of_finite_fibres
    (isConstantAlongSpecializations_directImageR1_of_smooth (isSheaf_locConstGroup X C) (isLocallyConstantIndLGroup_locConstGroup hC))
    fun Ω _ _ ξ => finite_fibre_directImageR1_of_isProper f C Ω ξ

end SGA.SGA4.ExposeXVI
