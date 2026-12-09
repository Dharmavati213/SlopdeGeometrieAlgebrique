/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.AffineGroupCohomology
import SGA.SGA3.ExposeI.CohomologyOfGroups
import SGA.Foundations.CommAlg.ComoduleGradedAlgebra

/-!
# SGA 3, Exposé I, 4.6, 4.7 and 5.3 over an affine base: comodules and cohomology

Here `S = Spec R` is affine and `G = Spec A` is an affine group over `S`, given by a commutative
Hopf algebra `A` over `R`. A quasi-coherent module on `S` is an `R`-module `M`.

Difference with SGA: the functors `W(M)` and `G` are considered on affine schemes over `S` (the
category `AffOver R`), not on all schemes over `S`. Since `G` is affine, the objects that represent
`Gⁿ` are affine.

In 4.7.3, `M` is written multiplicatively, and `D_S(M)` is `Spec R[M]`.

4.7.3.1 is done on algebras (`isMultiplicative_iff_isAlgebraGrading`); actions of `D_S(M)` on
`Spec B` and coactions on `B` correspond bijectively (`ExposeIX.coactionEquivAct`), and equivariant
maps are the graded maps (`ExposeIX.equivariant_iff_coaction`). It is not packaged as an
equivalence of categories.

Missing: the case of a base `S` which is not affine; modules that are not quasi-coherent.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct

namespace SGA.SGA3.ExposeI

section

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- I.4.6.1, on affine schemes over `Spec R`: the functor `W(M)`, `B ↦ B ⊗ M`. -/
noncomputable alias moduleFunctorW := AffOver.W

/-- I.4.6.2 (ii), on affine schemes over `Spec R`: `W` is fully faithful. -/
noncomputable alias wHomEquiv := AffOver.wHomEquiv

/-- I.4.7.2, for `S = Spec R`: an action of the affine group `Spec A` on `W(M)` is the same thing
as a structure of (right) comodule over `A` on `M`. -/
noncomputable alias comoduleEquiv := AffOver.comoduleEquiv

/-- I.4.7.2, for `S = Spec R`: a linear map is a morphism of comodules iff it commutes with the
action of the group. -/
alias comodule_hom_iff := AffOver.comodule_hom_iff

/-- I.4.7.2, for `S = Spec R`: the functor from `A`-comodules to `G`-`O`-modules is fully
faithful. Its objects are the actions on the modules `W(M)`, by `comoduleEquiv`. -/
noncomputable def comoduleFunctorFullyFaithful (R A : Type u) [CommRing R] [CommRing A]
    [HopfAlgebra R A] : (ComodCat.toGModule R A).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-- I.4.7.2.1, for `S = Spec R`: if `A` is flat over `R`, the category of `A`-comodules is
abelian. -/
@[instance_reducible]
noncomputable def abelianComodules (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]
    [Module.Flat R A] : Abelian (ComodCat R A) := inferInstance

/-- I.4.7.3, for `S = Spec R`: if `G` is the diagonalizable group defined by `Γ`, a comodule
structure on `M` is the same thing as a grading of `M` by `Γ`. -/
noncomputable alias gradingEquiv := Comodule.gradingEquiv

/-- I.4.7.3, for `S = Spec R`: the morphisms of comodules are the maps which respect the
gradings. -/
alias comodule_hom_iff_graded := Comodule.map_weight_le_iff

/-- I.4.7.3.1 and the remark before it, for `S = Spec R`, on algebras: for an `R`-algebra `B` with
an action of `D_S(Γ)`, the coaction `B ⟶ B ⊗ R[Γ]` is a morphism of algebras iff the grading of
`B` is an algebra grading. -/
alias isMultiplicative_iff_isAlgebraGrading := Comodule.isMultiplicative_iff

/-- I.4.7.4, for `S = Spec R`: if `G` is diagonalizable, an injective morphism of comodules which
has a linear retraction has a retraction which is a morphism of comodules. -/
alias exists_comodule_retraction := Comodule.exists_retraction

/-- I.5.3, for `S = Spec R`: the cohomology of the affine group `Spec A` with values in a
comodule. -/
noncomputable alias comoduleCohomology := ComodCat.cohomology

/-- I.5.3, for `S = Spec R`: the group of cochains of degree `n` is `(A ⊗ ⋯ ⊗ A) ⊗ M`, where the
algebra `A ⊗ ⋯ ⊗ A` (`n` factors) is the one which represents `Gⁿ`. -/
noncomputable def cochainsEquiv (c : Comodule R A M) (n : ℕ) :
    (internalMaps (groupPower (AffOver.groupFunctor R A) n)
      c.toGModule.module).globalSectionsSubgroup ≃+
        AffOver.alg (AffOver.powerPoint R A n).obj ⊗[R] M :=
  GModule.globalCochainsEquiv (AffOver.isTerminalSpec R) c.toGModule (AffOver.powerPoint R A n)

/-- I.5.3.1: if `S = Spec R` is affine and `G = Spec A` is affine and flat over `S`, the functors
`Hⁿ(G, -)` are the derived functors of `H⁰(G, -)` on quasi-coherent `G`-modules, that is, on
`A`-comodules. -/
noncomputable alias comoduleCohomologyIsoRightDerived := ComodCat.cohomologyIsoRightDerived

/-- I.5.3.1.1 (i): the functor `N ↦ N ⊗ A` is right adjoint to the forgetful functor. (Flatness is
not needed.) -/
noncomputable alias forgetAdjCofree := ComodCat.adj

/-- I.5.3.1.1 (ii): if `I` is an injective module, `I ⊗ A` is an injective comodule. -/
theorem injective_cofree [Module.Flat R A] (I : ModuleCat.{u} R) [Injective I] :
    Injective ((ComodCat.cofree R A).obj I) := inferInstance

/-- I.5.3.1.2: there are enough injective comodules. -/
theorem enoughInjectives_comodules [Module.Flat R A] : EnoughInjectives (ComodCat R A) :=
  inferInstance

/-- I.5.3.2. -/
alias isZero_comoduleCohomology_of_splitting := ComodCat.isZero_cohomology_of_splitting

/-- I.5.3.3: the cohomology of a diagonalizable group `Spec R[Γ]` over an affine scheme, with values
in a quasi-coherent module, is zero in positive degrees. -/
alias isZero_comoduleCohomology_diagonalizable := ComodCat.isZero_cohomology_monoidAlgebra

end

end SGA.SGA3.ExposeI
