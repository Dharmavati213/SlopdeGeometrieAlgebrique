/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticGluingPoints
import SGA.SGA1.ExposeXII.Analytic

/-!
# SGA 1, Exposé XII, 1.1: values of analytic functions on `X^an`

For a separated `ℂ`-scheme `X` locally of finite type, a section `s` of `𝒪_{X^an}` over an open
`W` has a value `s(x) ∈ ℂ` at every point `x ∈ W` (`AnalyticGluing.value`): read `s` in the chart
`U^an` of an affine open `U` through `x` (`AnalyticGluing.ι`), where it is a family of classes in
the local rings `𝒪_{ℂᵐ,y}/(g)` of a local model, and evaluate the class at `y`. This does not
depend on the chart (`value_ι`), because the chart maps `V^an → U^an` are given by analytic maps
of ambient spaces (`chartValue_chartMap`). The value is compatible with restriction
(`value_res`), additive and multiplicative (`valueHom`), and on algebraic functions it is the
value at the `ℂ`-point `x ∈ X(ℂ)` (`value_toScheme_ι`, for `x` in the chart of an affine open):
`φ : X^an → X` sends an algebraic function to the analytic function of its values (XII.1.1).

These values are the analytic input of Serre's GAGA on `ℙⁿ` (XII.4.3,
`GAGAProjectiveChart.lean`), where analytic functions on `φ⁻¹(V)` are compared through their
values on the torus.
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- On global sections, `φ : Spec(A)^an → Spec A` (`A = 𝕜[x]/(g)`) sends `a ∈ A` to its section
`algebraToSections g a`. -/
lemma toSpec_c_app_top_ΓSpecIso_inv {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) 𝕜)
    (a : PresentedAlgebra g) :
    (toSpec g).c.app (op ⊤) ((Scheme.ΓSpecIso (.of (PresentedAlgebra g))).inv a) =
      algebraToSections g a := by
  have h₁ := congrArg (fun f ↦ f.hom a)
    (Spec_Γ_naturality (CommRingCat.ofHom (algebraToSections g)))
  have h₂ := congrArg (fun f ↦ f.hom (algebraToSections g a))
    (analytification g).Γ_Spec_left_triangle
  exact (congrArg ((analytification g).toΓSpec.c.app (op ⊤)) h₁.symm).trans h₂

/-- The value at `x` of the section of `Spec(A)^an` defined by `a ∈ A = 𝕜[x]/(g)` is `a(x)`. -/
lemma evalFiber_toSpec_c_app_top {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) 𝕜)
    (a : PresentedAlgebra g) (x : (polynomialModel g).zeroSet) :
    (polynomialModel g).evalFiber x (((toSpec g).c.app (op ⊤)
      ((Scheme.ΓSpecIso (.of (PresentedAlgebra g))).inv a)).1 ⟨x, trivial⟩) = evalPoint x a := by
  rw [toSpec_c_app_top_ΓSpecIso_inv]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [algebraToSections_mk]
  change (polynomialModel g).evalFiber x ((polynomialSection p).1 ⟨x, trivial⟩) = _
  rw [polynomialSection_apply, LocalModelData.evalFiber_classOf, evalPoint_mk]

variable (A : Type) [CommRing A] [Algebra 𝕜 A] [Algebra.FinitePresentation 𝕜 A]

/-- XII.1.1: the value at the point `p ∈ X(𝕜)` of `Spec(A)^an` of the section defined by `a ∈ A`
is `p(a)`. -/
theorem evalFiber_affineToSpec_c_app_top (a : A) (p : Points 𝕜 A) :
    (polynomialModel (presentationPolys 𝕜 A)).evalFiber (affinePointsHomeomorph 𝕜 A p)
      (((affineToSpec 𝕜 A).c.app (op ⊤) ((Scheme.ΓSpecIso (.of A)).inv a)).1
        ⟨affinePointsHomeomorph 𝕜 A p, trivial⟩) = p a := by
  have h := congrArg (fun f ↦ f.hom a)
    (Spec_Γ_naturality (CommRingCat.ofHom (presentationEquiv 𝕜 A).symm.toRingHom))
  change (polynomialModel _).evalFiber _ (((toSpec (presentationPolys 𝕜 A)).c.app (op ⊤)
    ((Spec.locallyRingedSpaceMap (CommRingCat.ofHom (presentationEquiv 𝕜 A).symm.toRingHom)).c.app
      (op ⊤) ((Scheme.ΓSpecIso (.of A)).inv a))).1 ⟨_, trivial⟩) = _
  erw [← h]
  refine (evalFiber_toSpec_c_app_top (presentationPolys 𝕜 A) ((presentationEquiv 𝕜 A).symm a)
    (affinePointsHomeomorph 𝕜 A p)).trans ?_
  simp only [affinePointsHomeomorph, Homeomorph.trans_apply, evalPoint_pointsHomeomorph]
  change p (presentationEquiv 𝕜 A ((presentationEquiv 𝕜 A).symm a)) = p a
  rw [AlgEquiv.apply_symm_apply]

end AffineAnalytification

namespace AnalyticGluing

open AffineAnalytification SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-! ### Values on a chart -/

/-- The value at `y` of a section of `𝒪_{U^an}` over `W ∋ y`: the value of its class in
`𝒪_{ℂᵐ,y}/(g)`. -/
def chartValue {U : X.affineOpens} {W : Opens (chart X U)}
    (t : (chart X U).presheaf.obj (op W)) (y : chart X U) (hy : y ∈ W) : ℂ :=
  (polynomialModel (presentationPolys ℂ Γ(X, U))).evalFiber y (t.1 ⟨y, hy⟩)

/-- The value at `y` as a ring homomorphism. -/
def chartValueHom {U : X.affineOpens} (W : Opens (chart X U)) (y : chart X U) (hy : y ∈ W) :
    (chart X U).presheaf.obj (op W) →+* ℂ :=
  ((polynomialModel (presentationPolys ℂ Γ(X, U))).evalFiber y).comp
    ((Pi.evalRingHom _ (⟨y, hy⟩ : W)).comp
      ((polynomialModel (presentationPolys ℂ Γ(X, U))).sectionsSubring W).subtype)

lemma chartValueHom_apply {U : X.affineOpens} {W : Opens (chart X U)}
    (t : (chart X U).presheaf.obj (op W)) (y : chart X U) (hy : y ∈ W) :
    chartValueHom W y hy t = chartValue t y hy := rfl

/-- Values are compatible with restriction. -/
lemma chartValue_map {U : X.affineOpens} {W W' : Opens (chart X U)} (i : W' ⟶ W)
    (t : (chart X U).presheaf.obj (op W)) (y : chart X U) (hy : y ∈ W') :
    chartValue ((chart X U).presheaf.map i.op t) y hy = chartValue t y (leOfHom i hy) := rfl

/-- Values are compatible with the chart maps `V^an → U^an`. -/
lemma chartValue_chartMap {U V : X.affineOpens} (h : V ≤ U) {W : Opens (chart X U)}
    (t : (chart X U).presheaf.obj (op W)) (y : chart X V) (hy : (chartMap h).base y ∈ W) :
    chartValue ((chartMap h).c.app (op W) t) y hy = chartValue t ((chartMap h).base y) hy :=
  LocalModelData.AnalyticMap.evalFiber_fiberMap _ _ _

/-- Values along equal morphisms `U^an → Y` agree. -/
lemma chartValue_congr {U : X.affineOpens} {Y : LocallyRingedSpace} {f g : chart X U ⟶ Y}
    (e : f = g) {W : Opens Y} (s : Y.presheaf.obj (op W)) (y : chart X U) (hf : f.base y ∈ W)
    (hg : g.base y ∈ W) :
    chartValue (f.c.app (op W) s) y hf = chartValue (g.c.app (op W) s) y hg := by
  subst e
  rfl

/-- Values along a composite `U^an → Y → Z`. -/
lemma chartValue_comp {U : X.affineOpens} {Y Z : LocallyRingedSpace} (f : chart X U ⟶ Y)
    (g : Y ⟶ Z) {W : Opens Z} (s : Z.presheaf.obj (op W)) (y : chart X U)
    (h₁ : f.base y ∈ (Opens.map g.base).obj W) (h₂ : (f ≫ g).base y ∈ W) :
    chartValue (f.c.app (op ((Opens.map g.base).obj W)) (g.c.app (op W) s)) y h₁ =
      chartValue ((f ≫ g).c.app (op W) s) y h₂ := rfl

/-- Values are compatible with the restriction maps of the target of a morphism `U^an → Y`. -/
lemma chartValue_c_app_map {U : X.affineOpens} {Y : LocallyRingedSpace} (f : chart X U ⟶ Y)
    {W W' : Opens Y} (i : W' ⟶ W) (s : Y.presheaf.obj (op W)) (y : chart X U)
    (hy : f.base y ∈ W') :
    chartValue (f.c.app (op W') (Y.presheaf.map i.op s)) y hy =
      chartValue (f.c.app (op W) s) y (leOfHom i hy) := by
  have := congrArg (fun g ↦ g.hom s) (f.c.naturality i.op)
  simp only [CommRingCat.comp_apply] at this
  erw [this]
  rfl

variable [IsSeparated (X ↘ Spec (.of ℂ))]

/-- Every point of `X^an` lying over an affine open `V` is in the chart `V^an`. -/
lemma exists_ι_base_eq (V : X.affineOpens) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ (V : X.Opens)) : ∃ y, (ι V).base y = x := by
  have hc : (toScheme X).base x ∈ closedPoints X := by
    rw [← range_toScheme_base]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := closedPoints_inter_subset_range_chartToScheme_base V ⟨hc, hx⟩
  refine ⟨y, injective_toScheme_base ?_⟩
  rw [← comp_base_apply', ι_toScheme, hy]

/-- The value of a section of `𝒪_{X^an}` at a point does not depend on the chart. -/
lemma chartValue_ι_eq {U U' : X.affineOpens} {W : Opens (analyticSpace X)}
    (s : (analyticSpace X).presheaf.obj (op W)) (y : chart X U) (y' : chart X U')
    (h : (ι U).base y = (ι U').base y') (hy : (ι U).base y ∈ W) (hy' : (ι U').base y' ∈ W) :
    chartValue ((ι U).c.app (op W) s) y hy = chartValue ((ι U').c.app (op W) s) y' hy' := by
  set x := (ι U).base y with hx
  have hxU : (toScheme X).base x ∈ (U : X.Opens) := by
    rw [hx, ← comp_base_apply', ι_toScheme]
    exact chartToScheme_base_mem U y
  have hxU' : (toScheme X).base x ∈ (U' : X.Opens) := by
    rw [h, ← comp_base_apply', ι_toScheme]
    exact chartToScheme_base_mem U' y'
  obtain ⟨z, hz⟩ := exists_ι_base_eq (inter U U') x ⟨hxU, hxU'⟩
  have e₁ : (chartMap (inter_le_left U U')).base z = y := by
    apply (isOpenEmbedding_ι_base U).injective
    rw [← comp_base_apply', chartMap_ι, hz]
  have e₂ : (chartMap (inter_le_right U U')).base z = y' := by
    apply (isOpenEmbedding_ι_base U').injective
    rw [← comp_base_apply', chartMap_ι, hz, h]
  have hzW : (ι (inter U U')).base z ∈ W := hz ▸ hy
  subst e₁ e₂
  refine (chartValue_chartMap (inter_le_left U U') _ z _).symm.trans ?_
  refine Eq.trans ?_ (chartValue_chartMap (inter_le_right U U') _ z _)
  exact (chartValue_congr (chartMap_ι (inter_le_left U U')) s z _ hzW).trans
    (chartValue_congr (chartMap_ι (inter_le_right U U')) s z _ hzW).symm

/-! ### Values on `X^an` -/

/-- The value `s(x) ∈ ℂ` of a section `s` of `𝒪_{X^an}` over `W` at a point `x ∈ W`, computed in
any chart through `x` (`value_ι`). -/
def value {W : Opens (analyticSpace X)} (s : (analyticSpace X).presheaf.obj (op W))
    (x : analyticSpace X) (hx : x ∈ W) : ℂ :=
  chartValue ((ι (ι_jointly_surjective x).choose).c.app (op W) s)
    (ι_jointly_surjective x).choose_spec.choose
    (by change (ι _).base _ ∈ W; rw [(ι_jointly_surjective x).choose_spec.choose_spec]; exact hx)

/-- The value of a section at a point of the chart `U^an`. -/
lemma value_ι {W : Opens (analyticSpace X)} (s : (analyticSpace X).presheaf.obj (op W))
    (U : X.affineOpens) (y : chart X U) (hy : (ι U).base y ∈ W) :
    value s ((ι U).base y) hy = chartValue ((ι U).c.app (op W) s) y hy :=
  chartValue_ι_eq s _ _ (ι_jointly_surjective ((ι U).base y)).choose_spec.choose_spec _ _

/-- The value at `x`, as a ring homomorphism. -/
def valueHom (W : Opens (analyticSpace X)) (x : analyticSpace X) (hx : x ∈ W) :
    (analyticSpace X).presheaf.obj (op W) →+* ℂ :=
  (chartValueHom _ (ι_jointly_surjective x).choose_spec.choose
    (by
      change (ι _).base _ ∈ W
      rw [(ι_jointly_surjective x).choose_spec.choose_spec]
      exact hx)).comp
      ((ι (ι_jointly_surjective x).choose).c.app (op W)).hom

lemma valueHom_apply {W : Opens (analyticSpace X)} (s : (analyticSpace X).presheaf.obj (op W))
    (x : analyticSpace X) (hx : x ∈ W) : valueHom W x hx s = value s x hx := rfl

/-- Values are compatible with restriction. -/
lemma value_res {W W' : Opens (analyticSpace X)} (h : W' ≤ W)
    (s : (analyticSpace X).presheaf.obj (op W)) (x : analyticSpace X) (hx : x ∈ W') :
    value ((analyticSpace X).presheaf.map (homOfLE h).op s) x hx = value s x (h hx) := by
  obtain ⟨U, y, rfl⟩ := ι_jointly_surjective x
  rw [value_ι, value_ι]
  have := congrArg (fun f ↦ f.hom s) ((ι U).c.naturality (homOfLE h).op)
  simp only [CommRingCat.comp_apply] at this
  erw [this]
  rfl

omit [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
lemma schemePointsValue_congr {V : X.Opens} (a : Γ(X, V)) {q q' : SchemePoints ℂ X} (e : q = q')
    (h : q.pt ∈ V) : SchemePoints.value a q h = SchemePoints.value a q' (e ▸ h) := by
  subst e
  rfl

omit [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- XII.1.1, on a chart: the value at `p ∈ U(ℂ)` of `φ_U^*(a)` is `p(a|_U)`. -/
lemma chartValue_chartToScheme (U : X.affineOpens) {V : X.Opens} (hUV : (U : X.Opens) ≤ V)
    (a : Γ(X, V)) (p : Points ℂ Γ(X, U))
    (hc : (chartToScheme U).base (affinePointsHomeomorph ℂ Γ(X, U) p) ∈ V) :
    chartValue ((chartToScheme U).c.app (op V) a) _ hc = p (X.presheaf.map (homOfLE hUV).op a) := by
  have e : chartToScheme U = affineToSpec ℂ Γ(X, U) ≫ fromSpecLRS U := rfl
  refine (chartValue_congr e _ _ hc hc).trans ?_
  refine (chartValue_comp (affineToSpec ℂ Γ(X, U)) (fromSpecLRS U) a _ hc hc).symm.trans ?_
  change chartValue ((affineToSpec ℂ Γ(X, U)).c.app
    (op ((isAffineOpen U).fromSpec ⁻¹ᵁ V)) ((isAffineOpen U).fromSpec.app V a)) _ hc = _
  rw [IsAffineOpen.fromSpec_app_of_le (isAffineOpen U) V hUV, CommRingCat.comp_apply,
    CommRingCat.comp_apply]
  exact (chartValue_c_app_map (affineToSpec ℂ Γ(X, U)) (homOfLE le_top) _ _ hc).trans
    (evalFiber_affineToSpec_c_app_top Γ(X, U) _ p)

/-- **XII.1.1**, on a chart: the value of `φ*(a)` at the point `p ∈ U(ℂ)` of `U^an ⊆ X^an` is
`p(a|_U)`. -/
theorem value_toScheme_ι (U : X.affineOpens) {V : X.Opens} (hUV : (U : X.Opens) ≤ V)
    (a : Γ(X, V)) (p : Points ℂ Γ(X, U))
    (hx : (ι U).base (affinePointsHomeomorph ℂ Γ(X, U) p) ∈ (Opens.map (toScheme X).base).obj V) :
    value ((toScheme X).c.app (op V) a) _ hx = p (X.presheaf.map (homOfLE hUV).op a) := by
  have hc : (chartToScheme U).base (affinePointsHomeomorph ℂ Γ(X, U) p) ∈ V := by
    rw [← ι_toScheme]
    exact hx
  rw [value_ι]
  exact ((chartValue_comp (ι U) (toScheme X) a _ hx hx).trans
    (chartValue_congr (ι_toScheme U) _ _ hx hc)).trans (chartValue_chartToScheme U hUV a p hc)

end AnalyticGluing

end SGA.SGA1.ExposeXII
