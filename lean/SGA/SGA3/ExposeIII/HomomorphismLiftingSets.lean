/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.HomLiftingSets
import SGA.SGA3.ExposeIII.HomomorphismLifting


/-!
# SGA 3, Exposé III, 2.1 (ii), (iii): the set of all liftings of a homomorphism

The setting of `HomomorphismLifting`: the base is `Spec R`, with ideals `J ⊇ 𝔞 ⊇ 𝔟`, `J 𝔞 ⊆ 𝔟`;
`X` is a group functor `F`, and `Y = Spec A` is a flat affine group. A homomorphism `Y → X` over
`R / 𝔞` which lifts to a map over `R / 𝔟` gives the lifting problem `liftingProblem`, whose set of
solutions is `HomLift` (SGA's `E`).

* `homLiftEquivLieCocycles` (2.1 (ii)): `E` is a principal homogeneous set under `Z¹(Y₀, L₀)`;
* `homLiftQuotEquivLieH1` (2.1 (ii)): modulo conjugation by the points that are trivial over
  `R / 𝔞`, it is a principal homogeneous set under `H¹(Y₀, L₀)`;
* `conjugatesEquiv` (2.1 (iii)): the conjugates of one lifting are in bijection with
  `Γ(L) / H⁰(Y, L)`, and `lieConjugatesEquiv` with `Γ(L₀) / H⁰(Y₀, L₀)`.

The general statements are in `SGA.Foundations.GroupScheme.HomLiftingSets` (SGA 3 III 1.2.4).
-/

universe u

open CategoryTheory AlgebraicGeometry Limits GroupScheme GroupPoints Opposite TensorProduct AffOver
open SGA.SGA3.ExposeIX
open scoped MonObj

namespace SGA.SGA3.ExposeIII

variable {R : Type u} [CommRing R] {𝔟 𝔞 J : Ideal R} {V : Type u} [AddCommGroup V] [Module R V]
variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) (T : ThickeningModule 𝔟 𝔞 J V)
  {A : Type u} [CommRing A] [HopfAlgebra R A] {u : Pt F (A ⧸ extIdeal 𝔟 A)}
  (hu : IsHomPoint F 𝔞 (pt F (trans A T.le) u))

/-- **III.2.1 (ii)**, first part: let `Y = Spec A` be flat. If the homomorphism `Y → X` over
`R / 𝔞` lifts to a homomorphism `g₀` over `R / 𝔟`, then `g ↦ d(g₀, g)` is a bijection of the set
`E` of all such liftings with `Z¹(Y₀, L₀)` (through `Z¹(Y, L) ≃ Z¹(Y₀, L₀)`): `E` is a principal
homogeneous set under `Z¹(Y₀, L₀)`. -/
noncomputable def homLiftEquivLieCocycles [Module.Flat R A]
    (hu₀ : IsHomPoint F J (pt F (trans A (T.le.trans T.le')) u))
    (g₀ : (liftingProblem hF T hu).HomLift) :
    (liftingProblem hF T hu).HomLift ≃ (lieModule hF hu₀ V).cocycles 1 :=
  (HomLiftingData.homLiftEquivCocycles g₀).trans
    (GModuleComparison.cocyclesEquiv (T.comparison_isGood hF hu hu₀) 1).symm.toEquiv

/-- **III.2.1 (ii)**, second part: modulo conjugation by the points of `X` over `R / 𝔟` which are
trivial over `R / 𝔞`, the liftings are a principal homogeneous set under `H¹(Y₀, L₀)`: given one
of them, `g₀`, the class of `d(g₀, g)` is a bijection of the conjugacy classes with `H¹(Y₀, L₀)`. -/
noncomputable def homLiftQuotEquivLieH1 [Module.Flat R A]
    (hu₀ : IsHomPoint F J (pt F (trans A (T.le.trans T.le')) u))
    (g₀ : (liftingProblem hF T hu).HomLift) :
    Quot (HomLiftingData.IsConj (L := liftingProblem hF T hu)) ≃
      (GModule.cohomology _ _ 1).obj (lieModule hF hu₀ V) :=
  (HomLiftingData.homLiftQuotEquivH1 g₀).trans (lie_cohomologyEquiv hF T hu hu₀ 0).symm.toEquiv

/-- **III.2.1 (iii)**: the conjugates of a lifting by the points of `X` over `R / 𝔟` which are
trivial over `R / 𝔞` are in bijection with `Γ(L) / H⁰(Y, L)`. -/
noncomputable def conjugatesEquiv (s : (liftingProblem hF T hu).MapLift) :
    (T.kerModule hF hu).module.globalSectionsSubgroup ⧸
        HomLiftingData.invariantSections (T.kerModule hF hu) ≃
      Set.range fun m ↦ HomLiftingData.conjLift m s :=
  HomLiftingData.conjugatesEquiv s

/-- **III.2.1 (iii)**, with `L₀`: the conjugates of a lifting by the points of `X` over `R / 𝔟`
which are trivial over `R / 𝔞` are in bijection with `Γ(L₀) / H⁰(Y₀, L₀)`, if `Y` is flat. -/
noncomputable def lieConjugatesEquiv [Module.Flat R A]
    (hu₀ : IsHomPoint F J (pt F (trans A (T.le.trans T.le')) u))
    (s : (liftingProblem hF T hu).MapLift) :
    (lieModule hF hu₀ V).module.globalSectionsSubgroup ⧸
        HomLiftingData.invariantSections (lieModule hF hu₀ V) ≃
      Set.range fun m ↦ HomLiftingData.conjLift m s :=
  (HomLiftingData.sectionsQuotEquiv (T.comparison_isGood hF hu hu₀)).toEquiv.trans
    (conjugatesEquiv hF T hu s)

end SGA.SGA3.ExposeIII
