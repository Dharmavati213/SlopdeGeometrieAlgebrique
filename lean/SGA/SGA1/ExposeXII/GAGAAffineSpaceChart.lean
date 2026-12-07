/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAAffineSpace
import SGA.SGA1.ExposeXII.GAGAValues

/-!
# SGA 1, Exposé XII, 1.1: affine-space charts of `X^an`

Let `X` be a separated `ℂ`-scheme locally of finite type and `U ⊆ X` an affine open with an
isomorphism `E : ℂ[x_t, t ∈ τ] ≃ Γ(U, 𝒪_X)` (`τ` finite), i.e. `U ≅ 𝔸^τ`. Then `U^an ⊆ X^an` is
`ℂ^τ` with its sheaf of holomorphic functions (`affineSpaceIso`), and we get an open immersion of
locally ringed spaces `AnalyticGluing.affineChart U E : ℂ^τ → X^an` onto `φ⁻¹(U)`
(`exists_affineChart_base_eq`), where `φ : X^an → X` is `AnalyticGluing.toScheme`. We record:

* on sections, `affineChart U E` sends `s` to the function of its values
  (`affineChart_c_app_apply`), and it is bijective over the opens `φ⁻¹(V)`, `V ⊆ U`
  (`bijective_affineChart_c_app`): the analytic functions on `φ⁻¹(V)` are the holomorphic
  functions on the corresponding open subset of `ℂ^τ`;
* the point `w ∈ ℂ^τ` is the `ℂ`-point `a ↦ (E⁻¹ a)(w)` of `U` (`toPoints_affineChart_base`), and
  it lies over the basic open `D(t)`, `t ∈ Γ(U, 𝒪_X)`, iff `(E⁻¹ t)(w) ≠ 0`
  (`toScheme_affineChart_base_mem_basicOpen_iff`);
* the point of `X^an` attached to a `ℂ`-point of an affine open (`chartPoint`) and the values of
  algebraic functions there (`value_toScheme_chartPoint`).

These statements are made for an arbitrary `X`: instantiated directly at `X = ℙⁿ`, the kernel
spends seconds unfolding `Proj` to compare instance paths of `ℂ`, so `GAGAProjectiveChart*.lean`
only instantiates them.
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open AffineAnalytification

attribute [local instance] SchemePoints.sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-! ### Points of the charts of affine opens -/

/-- The point of `X^an` attached to a `ℂ`-point `p` of an affine open `U`. -/
def chartPoint (U : X.affineOpens) (p : Points ℂ Γ(X, U)) : analyticSpace X :=
  (ι U).base (affinePointsHomeomorph ℂ Γ(X, U) p)

lemma toPoints_chartPoint (U : X.affineOpens) (p : Points ℂ Γ(X, U)) :
    toPoints X (chartPoint U p) = SchemePoints.chart (isAffineOpen U) p :=
  toPoints_ι U p

lemma toScheme_chartPoint_mem (U : X.affineOpens) (p : Points ℂ Γ(X, U)) :
    (toScheme X).base (chartPoint U p) ∈ (U : X.Opens) := by
  rw [chartPoint, ← comp_base_apply', ι_toScheme]
  exact chartToScheme_base_mem U _

/-- **XII.1.1**: the value of `φ*(a)` at the point of `X^an` attached to `p ∈ U(ℂ)` is `p(a|_U)`. -/
lemma value_toScheme_chartPoint (U : X.affineOpens) {V : X.Opens} (hUV : (U : X.Opens) ≤ V)
    (a : Γ(X, V)) (p : Points ℂ Γ(X, U))
    (hx : chartPoint U p ∈ (Opens.map (toScheme X).base).obj V) :
    value ((toScheme X).c.app (op V) a) (chartPoint U p) hx =
      p (X.presheaf.map (homOfLE hUV).op a) :=
  value_toScheme_ι U hUV a p hx

/-! ### Affine-space charts -/

variable {τ : Type} [Fintype τ] (U : X.affineOpens) (E : MvPolynomial τ ℂ ≃ₐ[ℂ] Γ(X, U))

/-- The chart `ℂ^τ → X^an` of an affine open `U ≅ 𝔸^τ`. -/
def affineChart : modelSpace ℂ (τ → ℂ) ⟶ analyticSpace X :=
  (affineSpaceIso E).hom ≫ ι U

instance : LocallyRingedSpace.IsOpenImmersion (affineChart U E) := by
  unfold affineChart
  infer_instance

lemma isOpenEmbedding_affineChart_base : IsOpenEmbedding (affineChart U E).base :=
  (inferInstance : LocallyRingedSpace.IsOpenImmersion (affineChart U E)).base_open

lemma affineChart_base_apply (w : τ → ℂ) :
    (affineChart U E).base w = chartPoint U (affineSpacePoint E w) := by
  rw [chartPoint, ← affineSpaceIso_hom_base]
  rfl

omit [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))]
  [X.Over (Spec (CommRingCat.of ℂ))] in
lemma comp_c_app_apply_model {Y Z : LocallyRingedSpace}
    (f : modelSpace ℂ (τ → ℂ) ⟶ Y) (g : Y ⟶ Z) {W : Opens Z} (s : Z.presheaf.obj (op W))
    (w : τ → ℂ) (h₁ : f.base w ∈ (Opens.map g.base).obj W) (h₂ : (f ≫ g).base w ∈ W) :
    ((f ≫ g).c.app (op W) s).1 ⟨w, h₂⟩ =
      (f.c.app (op ((Opens.map g.base).obj W)) (g.c.app (op W) s)).1 ⟨w, h₁⟩ := rfl

/-- On sections, the chart `affineChart U E` sends an analytic function on `X^an` to the function
of its values. -/
lemma affineChart_c_app_apply {W : Opens (analyticSpace X)}
    (s : (analyticSpace X).presheaf.obj (op W)) (w : τ → ℂ) (hw : (affineChart U E).base w ∈ W) :
    ((affineChart U E).c.app (op W) s).1 ⟨w, hw⟩ = value s _ hw :=
  (comp_c_app_apply_model (affineSpaceIso E).hom (ι U) s w hw hw).trans
    ((affineSpaceIso_hom_c_app_apply E _ _ w hw).trans (value_ι s _ _ hw).symm)

/-- The point `w` of the chart of `U ≅ 𝔸^τ` is the `ℂ`-point `a ↦ (E⁻¹ a)(w)` of `U`. -/
lemma toPoints_affineChart_base (w : τ → ℂ) :
    toPoints X ((affineChart U E).base w) =
      SchemePoints.chart (isAffineOpen U) (affineSpacePoint E w) := by
  rw [affineChart_base_apply, toPoints_chartPoint]

lemma toScheme_affineChart_base (w : τ → ℂ) :
    (toScheme X).base ((affineChart U E).base w) =
      (chartToScheme U).base ((affineSpaceIso E).hom.base w) := by
  change (toScheme X).base ((ι U).base _) = _
  rw [← comp_base_apply', ι_toScheme]
  rfl

lemma toScheme_affineChart_base_mem (w : τ → ℂ) :
    (toScheme X).base ((affineChart U E).base w) ∈ (U : X.Opens) := by
  rw [toScheme_affineChart_base]
  exact chartToScheme_base_mem U _

/-- The point `w` of the chart of `U ≅ 𝔸^τ` lies over the basic open `D(t)` iff
`(E⁻¹ t)(w) ≠ 0`. -/
lemma toScheme_affineChart_base_mem_basicOpen_iff (t : Γ(X, U)) (w : τ → ℂ) :
    (toScheme X).base ((affineChart U E).base w) ∈ X.basicOpen t ↔
      MvPolynomial.eval w (E.symm t) ≠ 0 := by
  rw [toScheme_affineChart_base, chartToScheme_base_mem_basicOpen_iff,
    affineToSpec_base_affineSpaceIso_hom, RingHom.mem_ker, affineSpacePoint_apply]

/-- Every point of `X^an` over `U` is in the chart of `U ≅ 𝔸^τ`. -/
lemma exists_affineChart_base_eq (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ (U : X.Opens)) : ∃ w, (affineChart U E).base w = x := by
  obtain ⟨y, rfl⟩ := exists_ι_base_eq U x hx
  refine ⟨(affineSpaceIso E).inv.base y, ?_⟩
  change (ι U).base ((affineSpaceIso E).hom.base ((affineSpaceIso E).inv.base y)) = (ι U).base y
  congr 1
  rw [← comp_base_apply', Iso.inv_hom_id]
  rfl

/-- For `V ⊆ U`, `φ⁻¹(V)` is the image of its preimage in the chart of `U`. -/
lemma functor_obj_affineChart_preimage {V : X.Opens} (hV : V ≤ (U : X.Opens)) :
    (isOpenEmbedding_affineChart_base U E).functor.obj ((Opens.map (affineChart U E).base).obj
      ((Opens.map (toScheme X).base).obj V)) = (Opens.map (toScheme X).base).obj V := by
  apply Opens.ext
  rw [IsOpenMap.coe_functor_obj, Opens.map_coe]
  refine Set.image_preimage_eq_of_subset fun x hx ↦ ?_
  obtain ⟨w, rfl⟩ := exists_affineChart_base_eq U E x (hV hx)
  exact ⟨w, rfl⟩

/-- For `V ⊆ U`, the chart identifies the analytic functions on `φ⁻¹(V)` with the holomorphic
functions on the corresponding open subset of `ℂ^τ`. -/
lemma bijective_affineChart_c_app {V : X.Opens} (hV : V ≤ (U : X.Opens)) :
    Function.Bijective
      ((affineChart U E).c.app (op ((Opens.map (toScheme X).base).obj V))) := by
  have : IsIso ((affineChart U E).c.app (op ((Opens.map (toScheme X).base).obj V))) :=
    PresheafedSpace.IsOpenImmersion.c_iso' (affineChart U E).toHom
      ((Opens.map (affineChart U E).base).obj ((Opens.map (toScheme X).base).obj V))
      (functor_obj_affineChart_preimage U E hV).symm
  exact ConcreteCategory.bijective_of_isIso _

/-- The image of the chart is `φ⁻¹(U)`. -/
lemma affineChart_base_eq_chartPoint_iff (w : τ → ℂ) {U' : X.affineOpens}
    (p : Points ℂ Γ(X, U')) :
    (affineChart U E).base w = chartPoint U' p ↔
      SchemePoints.chart (isAffineOpen U) (affineSpacePoint E w) =
        SchemePoints.chart (isAffineOpen U') p := by
  rw [← toPoints_affineChart_base, ← toPoints_chartPoint]
  exact bijective_toPoints.1.eq_iff.symm

end AnalyticGluing

end SGA.SGA1.ExposeXII
