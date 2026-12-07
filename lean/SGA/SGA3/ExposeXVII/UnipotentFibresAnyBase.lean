/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.LimitModels
import SGA.SGA3.ExposeXVII.UnipotentFibres

/-!
# SGA 3, Exposé XVII, 2.5 over any base

* `hom_eq_one_of_unipotent_fibres_of_finitePresentation`: a homomorphism from a group of multiplicative type and of finite type to a group of finite
  presentation with unipotent fibres is trivial.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXVII

variable {S : Scheme.{u}} {M U : Grp (Over S)}

/-- XVII 2.5: let `M` be a group of multiplicative type and of finite type over `S`, and `U` a group scheme of finite presentation with unipotent
fibres. Every homomorphism `M ⟶ U` is trivial. -/
theorem hom_eq_one_of_unipotent_fibres_of_finitePresentation (hM : IsMultiplicativeType M) [LocallyOfFiniteType M.X.hom]
    [LocallyOfFinitePresentation U.X.hom] [QuasiCompact U.X.hom] [QuasiSeparated U.X.hom] (hU : ∀ s, IsUnipotentAt U s) (v : M ⟶ U) :
    v = trivialHom M U :=
  eq_of_agreeOver (f := 𝟙 S) (𝟙 S) (Category.comp_id _)
    (trivialOver_of_forall_of_finitePresentation hM v (Over.mk (𝟙 S)) fun _ ↦ trivialOver_of_isUnipotentAt hM v (hU _))

end SGA.SGA3.ExposeXVII
