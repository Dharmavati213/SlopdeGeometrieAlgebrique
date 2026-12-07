/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.RigiditySmooth
import SGA.SGA3.ExposeXVII.UnipotentSeries

/-!
# SGA 3, Exposé XVII, 2.5: groups with unipotent fibres

* `hom_eq_one_of_unipotent_fibres`: 2.5 over a locally noetherian base. A homomorphism from a group of multiplicative type and of finite type to a
  group with unipotent fibres is trivial.
* `hom_eq_one_of_unipotent_fibres_of_smooth`: 2.5 over any base, for a smooth and separated group with unipotent fibres.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXVII

variable {S : Scheme.{u}} {M U : Grp (Over S)}

/-- The fibre of `U` at `s` is unipotent. -/
def IsUnipotentAt (U : Grp (Over S)) (s : S) : Prop :=
  IsUnipotent (k := S.residueField s) ((GroupScheme.baseChange (S.fromSpecResidueField s)).obj U)

/-- A homomorphism from a group of multiplicative type is trivial over a fibre where the target is unipotent. -/
lemma trivialOver_of_isUnipotentAt (hM : IsMultiplicativeType M) (v : M ⟶ U) {s : S} (hU : IsUnipotentAt U s) : TrivialOver v (fibreOver s) := by
  let f : Spec (S.residueField s) ⟶ S := S.fromSpecResidueField s
  have h1 (w : M ⟶ U) := hom_eq_one_of_isUnipotent (k := S.residueField s) (hM.baseChange f) hU ((GroupScheme.baseChange f).map w)
  exact (agreeOver_iff v (trivialHom M U) f).mpr (Grp.hom_ext _ _ ((h1 v).trans (h1 (trivialHom M U)).symm))

/-- XVII 2.5 over a locally noetherian base: let `M` be a group of multiplicative type and of finite type over `S`, and `U` a group scheme with
unipotent fibres. Every homomorphism `M ⟶ U` is trivial. (SGA: any base, with `U` of finite presentation.) -/
theorem hom_eq_one_of_unipotent_fibres [IsLocallyNoetherian S] (hM : IsMultiplicativeType M) [LocallyOfFiniteType M.X.hom]
    (hU : ∀ s, IsUnipotentAt U s) (v : M ⟶ U) : v = trivialHom M U :=
  eq_of_agreeOver (f := 𝟙 S) (𝟙 S) (Category.comp_id _)
    (trivialOver_of_forall hM v (Over.mk (𝟙 S)) fun _ ↦ trivialOver_of_isUnipotentAt hM v (hU _))

/-- XVII 2.5 over any base, for a smooth and separated group `U` with unipotent fibres: every homomorphism from a group `M` of multiplicative type to `U`
is trivial. (SGA: `M` is of finite type, and `U` is of finite presentation, not necessarily smooth.) -/
theorem hom_eq_one_of_unipotent_fibres_of_smooth (hM : IsMultiplicativeType M) [Smooth U.X.hom] [IsSeparated U.X.hom]
    (hU : ∀ s, IsUnipotentAt U s) (v : M ⟶ U) : v = trivialHom M U :=
  eq_of_agreeOver (f := 𝟙 S) (𝟙 S) (Category.comp_id _)
    (trivialOver_of_forall_smooth hM v (Over.mk (𝟙 S)) fun _ ↦ trivialOver_of_isUnipotentAt hM v (hU _))

end SGA.SGA3.ExposeXVII
