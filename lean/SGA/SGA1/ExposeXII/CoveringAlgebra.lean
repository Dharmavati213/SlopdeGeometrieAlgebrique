/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGA
import SGA.SGA1.ExposeXII.AnalyticGluingPoints
import SGA.Foundations.Analytic.CoveringModule
import SGA.Foundations.Topology.FiniteCovering

/-!
# SGA 1, Exposé XII, 4.6 and 5.1: the coherent algebra of a finite covering of `X(ℂ)`

For a separated `ℂ`-scheme `X` locally of finite type and a finite covering `E → X(ℂ)`
(`TopCat.FiniteCovering`), SGA gives `E` the structure of a finite étale analytic space over
`X^an` (the analytic structure lifts uniquely along a local homeomorphism), so that `E` is the
analytic spectrum of the coherent `𝒪_{X^an}`-algebra `p_* 𝒪_E = p_* p⁻¹ 𝒪_{X^an}` (XII.4.6).
Here:

* `AnalyticGluing.coveringMap E : E → X^an`, the projection read through `X^an ≃ₜ X(ℂ)`
  (`pointsHomeomorph`); a covering map with finite fibres;
* `AnalyticGluing.coveringAlgebra E`, the `𝒪_{X^an}`-module `p_* p⁻¹ 𝒪_{X^an}`
  (`LocallyRingedSpace.coveringModule`), with its multiplication
  `LocallyRingedSpace.coveringMul`;
* `AnalyticGluing.analyticOpen U = φ⁻¹(U)` for an open `U ⊆ X`, and the `Γ(X, U)`-algebra
  structure of `𝒜(φ⁻¹(U))` through `φ^♯`;
* for an `𝒪_X`-module `F` and `θ : F^an ⟶ 𝒜`, the `Γ(X, U)`-linear map
  `coveringSectionMap θ U : Γ(U, F) → 𝒜(φ⁻¹(U))`, `s ↦ θ(φ^* s)`;
* `stalkAlgebra U x hx`, the `Γ(X, U)`-algebra structure of `𝒪_{X^an,x}` for `x ∈ φ⁻¹(U)`, and
  `coveringGermAt U hx t : 𝒜(φ⁻¹(U)) → 𝒪_{X^an,x}`, evaluation at a point `t` of the fibre
  `p⁻¹(x)`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]
  (E : TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X)))

/-- The projection of a finite covering `E → X(ℂ)`, read as a map to `X^an` through the
homeomorphism `X^an ≃ₜ X(ℂ)` (`pointsHomeomorph`). -/
def coveringMap : C(E.obj.left, (analyticSpace X).carrier) :=
  ⟨(pointsHomeomorph X).symm ∘ E.obj.hom, (pointsHomeomorph X).symm.continuous.comp
    E.obj.hom.hom.continuous⟩

lemma coveringMap_apply (e : E.obj.left) :
    coveringMap E e = (pointsHomeomorph X).symm (E.obj.hom e) := rfl

lemma pointsHomeomorph_coveringMap (e : E.obj.left) :
    pointsHomeomorph X (coveringMap E e) = E.obj.hom e :=
  (pointsHomeomorph X).apply_symm_apply _

lemma isCoveringMap_coveringMap : IsCoveringMap (coveringMap E) :=
  E.isCoveringMap.homeomorph_comp (pointsHomeomorph X).symm

lemma finite_coveringMap_preimage (x : analyticSpace X) : (coveringMap E ⁻¹' {x}).Finite := by
  refine (E.property.2 (pointsHomeomorph X x)).subset fun e he ↦ ?_
  have he' : coveringMap E e = x := he
  change E.obj.hom e = pointsHomeomorph X x
  rw [← he', pointsHomeomorph_coveringMap]

/-- XII.4.6, XII.5.1: the `𝒪_{X^an}`-algebra `p_* p⁻¹ 𝒪_{X^an}` of a finite covering
`p : E → X(ℂ) = X^an`, the direct image of the structure sheaf of `E` with its analytic structure
lifted from `X^an`. -/
def coveringAlgebra : (analyticSpace X).Modules :=
  coveringModule (coveringMap E)

/-- The open `φ⁻¹(U) ⊆ X^an` over an open `U ⊆ X`. -/
abbrev analyticOpen (U : X.Opens) : Opens (analyticSpace X).carrier :=
  (Opens.map (toScheme X).base).obj U

/-- `𝒜(φ⁻¹(U))` is a `Γ(X, U)`-algebra through `φ^♯ : Γ(X, U) → 𝒪_{X^an}(φ⁻¹(U))`. -/
instance (U : X.Opens) :
    Algebra Γ(X, U) (coveringSections (coveringMap E) (analyticOpen U)) :=
  ((algebraMap ((analyticSpace X).presheaf.obj (op (analyticOpen U)))
    (coveringSections (coveringMap E) (analyticOpen U))).comp
      ((toScheme X).c.app (op U)).hom).toAlgebra

lemma algebraMap_coveringSections (U : X.Opens) (a : Γ(X, U)) :
    algebraMap Γ(X, U) (coveringSections (coveringMap E) (analyticOpen U)) a =
      algebraMap ((analyticSpace X).presheaf.obj (op (analyticOpen U)))
        (coveringSections (coveringMap E) (analyticOpen U)) ((toScheme X).c.app (op U) a) :=
  rfl

variable {E}

/-- For an `𝒪_X`-module `F` and `θ : F^an ⟶ 𝒜`, the map `Γ(U, F) → 𝒜(φ⁻¹(U))`,
`s ↦ θ(φ^* s)` (`φ^* s` the image of `s` under the unit `F → φ_* φ^* F`); it is
`Γ(X, U)`-linear. -/
def coveringSectionMap {F : X.Modules} (θ : (analytification X).obj F ⟶ coveringAlgebra E)
    (U : X.Opens) :
    Γ(F, U) →ₗ[Γ(X, U)] coveringSections (coveringMap E) (analyticOpen U) where
  toFun s := coveringModuleSectionsEquiv (coveringMap E) (analyticOpen U)
    (θ.val.app (op (analyticOpen U))
      (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U) s))
  map_add' s t := by
    erw [map_add, map_add]
    rfl
  map_smul' a s := by
    erw [(((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U)).hom.map_smul,
      (θ.val.app (op (analyticOpen U))).hom.map_smul]
    rfl

lemma coveringSectionMap_apply {F : X.Modules} (θ : (analytification X).obj F ⟶ coveringAlgebra E)
    (U : X.Opens) (s : Γ(F, U)) :
    coveringSectionMap θ U s = coveringModuleSectionsEquiv (coveringMap E) (analyticOpen U)
      (θ.val.app (op (analyticOpen U))
        (((pullbackPushforwardAdjunction (toScheme X)).unit.app F).val.app (op U) s)) :=
  rfl

/-- The `Γ(X, U)`-algebra structure of `𝒪_{X^an,x}`, `x ∈ φ⁻¹(U)`: `a ↦ (φ^♯ a)_x`. -/
abbrev stalkAlgebra (U : X.Opens) (x : analyticSpace X) (hx : x ∈ analyticOpen U) :
    Algebra Γ(X, U) ((analyticSpace X).presheaf.stalk x) :=
  ((toScheme X).c.app (op U) ≫ (analyticSpace X).presheaf.germ (analyticOpen U) x hx).hom.toAlgebra

variable (E) in
/-- Evaluation of a section of `𝒜` over `φ⁻¹(U)` at a point `t` of the fibre `p⁻¹(x)`, an element
of `𝒪_{X^an,x}`, as a `Γ(X, U)`-algebra map. -/
def coveringGermAt (U : X.Opens) {x : analyticSpace X} (hx : x ∈ analyticOpen U)
    (t : coveringMap E ⁻¹' {x}) :
    letI := stalkAlgebra U x hx
    coveringSections (coveringMap E) (analyticOpen U) →ₐ[Γ(X, U)]
      (analyticSpace X).presheaf.stalk x :=
  letI := stalkAlgebra U x hx
  { coveringEvalFibre (coveringMap E) hx t with
    commutes' _ := coveringEvalFibre_algebraMap (coveringMap E) hx t _ }

lemma coveringGermAt_apply (U : X.Opens) {x : analyticSpace X} (hx : x ∈ analyticOpen U)
    (t : coveringMap E ⁻¹' {x}) (r : coveringSections (coveringMap E) (analyticOpen U)) :
    coveringGermAt E U hx t r = coveringEvalFibre (coveringMap E) hx t r :=
  rfl

end AnalyticGluing

end SGA.SGA1.ExposeXII
