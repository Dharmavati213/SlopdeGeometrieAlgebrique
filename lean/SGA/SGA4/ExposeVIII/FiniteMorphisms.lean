/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import SGA.Foundations.Etale.IntegralBaseChange
import SGA.Foundations.EtaleStalkPushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.IntegralDirectImageAcyclic

/-!
# SGA 4 VIII §5: the cohomology of finite and integral morphisms

SGA 4 VIII 5.5: for `f : X ⟶ Y` finite and a geometric point `ȳ` of `Y`,
`(f_* F)_ȳ ≅ ∏_{x̄ ↦ ȳ} F_x̄`, so `f_*` commutes with base change, and `R^q f_* F = 0` for
`q > 0` and `F` abelian; VIII 5.6: the same vanishing and base change for `f` integral.

Formalized: all of these. The stalk formula and base change are for sheaves of sets with values
in `Type u` (`SGA.Foundations.EtaleStalkPushforward`, `SGA.Foundations.Etale.IntegralBaseChange`,
from Stacks 0EYP); the vanishing of `R^q f_*` is Stacks 03QP. Also, for `f` integral,
`H^q(Y, f_* F) ≅ H^q(X, F)` (`Scheme.etaleSheafHPushforwardAbAddEquiv`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeVIII

/-- VIII.5.5 (stalk formula): for `f : X ⟶ Y` finite, a geometric point `y : Spec Ω ⟶ Y` (`Ω`
algebraically closed) and an étale sheaf of sets `F` on `X`, the canonical map
`(f_* F)_y → ∏_{x ↦ y} F_x` (product over the geometric points `x` of `X` over `y`) is
bijective. -/
theorem bijective_etalePushforwardStalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (F : Sheaf X.smallEtaleTopology (Type u))
    (y : Spec (.of Ω) ⟶ Y) :
    Function.Bijective (f.etalePushforwardStalkMap F y) :=
  f.bijective_etalePushforwardStalkMap y F

/-- VIII.5.6 (first assertion), hence VIII.5.5 (last assertion): for `f : X ⟶ Y` integral (for
instance finite) and `F` an abelian sheaf on `X_ét`, `R^q f_* F = 0` for `q > 0`
(Stacks 03QP). -/
theorem isZero_etaleHigherDirectImage_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ)
    (hq : 0 < q) : IsZero ((Scheme.etaleHigherDirectImage f q).obj F) :=
  Stacks.EtaleCohomology.isZero_rightDerived_etaleAbelianDirectImage_of_isIntegralHom.{u, 0}
    f F q hq

/-- VIII.5.6 (second assertion): for `f : X ⟶ Y` integral, the formation of `f_*` on étale
sheaves of sets commutes with every base change `g : Y' ⟶ Y`: the base change morphism
`g^* f_* F ⟶ f'_* h^* F` is an isomorphism (Stacks 0EYP). -/
theorem isIso_etaleBaseChangeMap_of_isIntegralHom {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hsq : IsPullback h f' f g) [IsIntegralHom f]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F) :=
  Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom hsq F

end SGA.SGA4.ExposeVIII
