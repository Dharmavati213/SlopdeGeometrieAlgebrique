/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassMap
import SGA.Foundations.Analytic.ModulesExactness
import SGA.Foundations.Analytic.StructureSheafCoherentStacksClosure

/-!
# Closed subspaces of Weierstrass models

Let `Z(ω) → Z(D)` be the projection of a Weierstrass model (`SGA.Foundations.Analytic.
WeierstrassMap`) and `Y = Z(ω, e₁, …, e_r) ⊆ Z(ω)` the closed subspace cut out by finitely many
functions `e_j` analytic on `U × 𝕜` (`LocalModelData.addEquations`). The direct image of `𝒪_Y`
under the projection is the cokernel of the map `(𝒪_{Z(D)}ᵇ)ʳ → 𝒪_{Z(D)}ᵇ` given by
multiplication by the `e_j` on `π_* 𝒪_{Z(ω)} ≅ 𝒪_{Z(D)}ᵇ`; in particular it is of finite
presentation (`LocalModelData.isFinitePresentation_weierstrassSubspaceDirectImage`). This is
Grauert's finite mapping theorem for the structure sheaf of a closed analytic subspace of
`Z(D) × 𝕜` contained in the zero set of a monic polynomial (Grauert–Remmert, *Coherent analytic
sheaves*, 2.3–2.4). It is the one-variable case of the comparison needed for SGA 1 XII.4.6: for
`D` the analytification of `Spec A` and `Y` that of `Spec A[t]/(ω, e)` (`ω` monic) it would give
the direct image of `𝒪_Y`; that identification of analytifications (coordinates of
`AnalyticGeometry.polynomialModel` versus Weierstrass models) is not formalized here.
-/

universe u

open MvPowerSeries Filter CategoryTheory TopologicalSpace Opposite
open scoped Polynomial Topology

noncomputable section

namespace AnalyticGeometry

namespace LocalModelData

section Model

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type u}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The local model `Z(D, e)` cut out in `Z(D)` by finitely many more functions `e_j` analytic
on the ambient open set of `D`. -/
def addEquations (D : LocalModelData 𝕜 E) {r : ℕ} (e : Fin r → E → 𝕜)
    (he : ∀ j, ∀ x ∈ D.U, AnalyticAt 𝕜 (e j) x) : LocalModelData 𝕜 E where
  U := D.U
  isOpen_U := D.isOpen_U
  k := D.k + r
  f := Fin.append D.f e
  analyticAt_f := Fin.addCases (fun i x hx ↦ by simpa using D.analyticAt_f i x hx)
    fun j x hx ↦ by simpa using he j x hx

variable {D : LocalModelData 𝕜 E} {r : ℕ} {e : Fin r → E → 𝕜}
  {he : ∀ j, ∀ x ∈ D.U, AnalyticAt 𝕜 (e j) x}

omit [CompleteSpace 𝕜] in
lemma mem_addEquations_zeroSet {x : E} :
    x ∈ (D.addEquations e he).zeroSet ↔ x ∈ D.zeroSet ∧ ∀ j, e j x = 0 := by
  constructor
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun i ↦ by simpa [addEquations] using h (Fin.castAdd r i)⟩,
      fun j ↦ by simpa [addEquations] using h (Fin.natAdd D.k j)⟩
  · rintro ⟨⟨hU, h₁⟩, h₂⟩
    exact ⟨hU, Fin.addCases (fun i ↦ by simpa [addEquations] using h₁ i)
      fun j ↦ by simpa [addEquations] using h₂ j⟩

/-- The ideal of `Z(D, e)` at a point: that of `D` and the germs of the `e_j`. -/
lemma addEquations_ideal (x : E) (hx : x ∈ (D.addEquations e he).U) :
    (D.addEquations e he).ideal x hx =
      D.ideal x hx ⊔ Ideal.span (Set.range fun j ↦ germOf (e j) (he j x hx)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      refine Ideal.mem_sup_left (Ideal.subset_span ⟨i, ?_⟩)
      exact germOf_congr _ (Eventually.of_forall fun y ↦ by simp [addEquations])
    | right j =>
      refine Ideal.mem_sup_right (Ideal.subset_span ⟨j, ?_⟩)
      exact germOf_congr _ (Eventually.of_forall fun y ↦ by simp [addEquations])
  · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd r i, ?_⟩
      exact germOf_congr _ (Eventually.of_forall fun y ↦ by simp [addEquations])
    · rintro _ ⟨j, rfl⟩
      refine Ideal.subset_span ⟨Fin.natAdd D.k j, ?_⟩
      exact germOf_congr _ (Eventually.of_forall fun y ↦ by simp [addEquations])

lemma ideal_le_addEquations_ideal (x : E) (hx : x ∈ (D.addEquations e he).U) :
    D.ideal x hx ≤ (D.addEquations e he).ideal x hx := by
  rw [addEquations_ideal]
  exact le_sup_left

/-- The point of `Z(D)` underlying a point of `Z(D, e)`. -/
abbrev addEquationsPoint (y : (D.addEquations e he).zeroSet) : D.zeroSet :=
  ⟨y.1, (mem_addEquations_zeroSet.mp y.2).1⟩

/-- The restriction map `𝒪_{Z(D),y} → 𝒪_{Z(D,e),y}`: reduction modulo the `e_j`. -/
def addEquationsFiberMap (y : (D.addEquations e he).zeroSet) :
    D.Fiber (addEquationsPoint y) →+* (D.addEquations e he).Fiber y :=
  Ideal.Quotient.factor
    (ideal_le_addEquations_ideal (e := e) (he := he) y.1 (D.mem_U (addEquationsPoint y)))

@[simp] lemma addEquationsFiberMap_mk (y : (D.addEquations e he).zeroSet)
    (s : (analyticPresheaf 𝕜 E).stalk (y : E)) :
    addEquationsFiberMap y (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s :=
  rfl

lemma addEquationsFiberMap_classOf (y : (D.addEquations e he).zeroSet) (G : E → 𝕜)
    (hG : AnalyticAt 𝕜 G y) :
    addEquationsFiberMap y (D.classOf (addEquationsPoint y) G hG) =
      (D.addEquations e he).classOf y G hG :=
  rfl

lemma addEquationsFiberMap_classOf_e (y : (D.addEquations e he).zeroSet) (j : Fin r) :
    addEquationsFiberMap y (D.classOf (addEquationsPoint y) (e j) (he j _ (D.mem_U _))) = 0 := by
  rw [addEquationsFiberMap_classOf, classOf, Ideal.Quotient.eq_zero_iff_mem, addEquations_ideal]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)

lemma surjective_addEquationsFiberMap (y : (D.addEquations e he).zeroSet) :
    Function.Surjective (addEquationsFiberMap y) :=
  Ideal.Quotient.factor_surjective _

/-- The kernel of the reduction modulo the `e_j` is generated by their classes. -/
lemma mem_span_of_addEquationsFiberMap_eq_zero (y : (D.addEquations e he).zeroSet)
    {s : D.Fiber (addEquationsPoint y)} (hs : addEquationsFiberMap y s = 0) :
    ∃ h : Fin r → D.Fiber (addEquationsPoint y),
      s = ∑ j, h j * D.classOf (addEquationsPoint y) (e j) (he j _ (D.mem_U _)) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [addEquationsFiberMap_mk, Ideal.Quotient.eq_zero_iff_mem, addEquations_ideal,
    Submodule.mem_sup] at hs
  obtain ⟨u, hu, v, hv, rfl⟩ := hs
  rw [Ideal.mem_span_range_iff_exists_fun] at hv
  obtain ⟨h, rfl⟩ := hv
  refine ⟨fun j ↦ Ideal.Quotient.mk _ (h j), ?_⟩
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, map_sum]
  simp only [map_mul]
  rfl

end Model

/-! ### Closed subspaces of a Weierstrass model -/

section Subspace

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type u} [Fintype σ]
  {D : LocalModelData 𝕜 (σ → 𝕜)} {b : ℕ} {c : Fin b → (σ → 𝕜) → 𝕜}
  {hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z} {r : ℕ} {e : Fin r → (Option σ → 𝕜) → 𝕜}
  {he : ∀ j, ∀ x ∈ (D.weierstrassModel c hc).U, AnalyticAt 𝕜 (e j) x}

variable (D c hc e he) in
/-- The closed subspace `Y = Z(ω, e)` of the Weierstrass model `Z(ω)` cut out by the `e_j`. -/
abbrev weierstrassSubspace : LocalModelData 𝕜 (Option σ → 𝕜) :=
  (D.weierstrassModel c hc).addEquations e he

variable (D c hc e he) in
/-- The projection `Z(ω, e) → Z(D)`. -/
def weierstrassSubspaceProjection : AnalyticMap (weierstrassSubspace D c hc e he) D where
  toFun := baseCoordinates
  analyticAt y _ := analyticAt_baseCoordinates y
  mapsTo _ hy := hy.1
  mem_ideal y i := by
    rw [stalkPullback_germOf, addEquations_ideal]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i.succ, rfl⟩)

variable (D c hc e he) in
/-- The inclusion `Z(ω, e) → Z(ω)`. -/
def weierstrassSubspaceInclusion :
    AnalyticMap (weierstrassSubspace D c hc e he) (D.weierstrassModel c hc) where
  toFun := id
  analyticAt _ _ := analyticAt_id
  mapsTo _ hy := hy.1
  mem_ideal y i := by
    rw [stalkPullback_germOf, addEquations_ideal]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)

lemma weierstrassSubspaceInclusion_fiberMap (y : (weierstrassSubspace D c hc e he).zeroSet)
    (x : (D.weierstrassModel c hc).Fiber (addEquationsPoint y)) :
    (weierstrassSubspaceInclusion D c hc e he).fiberMap y x = addEquationsFiberMap y x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction x using germOf_induction with
  | h G hG =>
    have h1 : (weierstrassSubspaceInclusion D c hc e he).fiberMap y
        (Ideal.Quotient.mk _ (germOf G hG)) = Ideal.Quotient.mk _
          (stalkPullback id analyticAt_id (germOf G hG)) :=
      Ideal.Quotient.lift_mk _ _ _
    refine h1.trans ?_
    rw [stalkPullback_germOf]
    rfl

lemma weierstrassSubspaceProjection_fiberMap (y : (weierstrassSubspace D c hc e he).zeroSet)
    (x : D.Fiber ((D.weierstrassProjection c hc).pointMap (addEquationsPoint y))) :
    (weierstrassSubspaceProjection D c hc e he).fiberMap y x =
      addEquationsFiberMap y ((D.weierstrassProjection c hc).fiberMap (addEquationsPoint y) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction x using germOf_induction with
  | h G hG => rfl

variable (c hc e) in
/-- The roots `t` of `ω(a, ·)` with `e(a, t) = 0`: the points of `Z(ω, e)` over `a`. -/
abbrev subspaceRoots (a : D.zeroSet) : Type u :=
  {t : residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a) //
    ∀ j, e j (fiberPoint a.1 t) = 0}

/-- The point `(a, t)` of `Z(ω, e)`. -/
abbrev subspaceRootPoint (a : D.zeroSet) (t : subspaceRoots c hc e a) :
    (weierstrassSubspace D c hc e he).zeroSet :=
  ⟨fiberPoint a.1 t.1, mem_addEquations_zeroSet.mpr ⟨(rootPoint a t.1).2, t.2⟩⟩

/-- The stalk map `(r_k) ↦ (∑ r_k tᵏ)_{(a,t)}` for `Z(ω, e)`. -/
def weierstrassSubspaceFiberMap (a : D.zeroSet) (r : Fin b → D.Fiber a)
    (t : subspaceRoots c hc e a) :
    (weierstrassSubspace D c hc e he).Fiber (subspaceRootPoint a t) :=
  addEquationsFiberMap (subspaceRootPoint a t) (weierstrassFiberMap a r t.1)

lemma surjective_weierstrassSubspaceFiberMap [IsAlgClosed 𝕜] (a : D.zeroSet) :
    Function.Surjective (weierstrassSubspaceFiberMap (he := he) a) := by
  classical
  intro v
  choose w hw using fun t ↦ surjective_addEquationsFiberMap (subspaceRootPoint (he := he) a t) (v t)
  obtain ⟨q, hq⟩ := (bijective_weierstrassFiberMap (c := c) (hc := hc) a).2 fun t ↦
    if h : ∀ j, e j (fiberPoint a.1 t) = 0 then w ⟨t, h⟩ else 0
  refine ⟨q, funext fun t ↦ ?_⟩
  rw [weierstrassSubspaceFiberMap, hq]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true t.2)]
  exact hw t

/-- The kernel of the stalk map of `Z(ω, e)`: if `∑ r_k tᵏ` vanishes at the points of `Z(ω, e)`
over `a`, it is a combination of the `e_j` at all the points of `Z(ω)` over `a`. -/
lemma exists_eq_sum_of_weierstrassSubspaceFiberMap_eq_zero [IsAlgClosed 𝕜] (a : D.zeroSet)
    {q : Fin b → D.Fiber a} (hq : weierstrassSubspaceFiberMap (he := he) a q = 0) :
    ∃ s : Fin r → Fin b → D.Fiber a, ∀ t,
      weierstrassFiberMap a q t = ∑ j, (D.weierstrassModel c hc).classOf (rootPoint a t) (e j)
        (he j _ ((D.weierstrassModel c hc).mem_U _)) * weierstrassFiberMap a (s j) t := by
  classical
  have hloc (t : residueRoots a.1 (weierstrassGermPolynomial (c := c) (hc := hc) a)) :
      ∃ h : Fin r → (D.weierstrassModel c hc).Fiber (rootPoint a t),
        weierstrassFiberMap a q t = ∑ j, (D.weierstrassModel c hc).classOf (rootPoint a t) (e j)
          (he j _ ((D.weierstrassModel c hc).mem_U _)) * h j := by
    by_cases ht : ∀ j, e j (fiberPoint a.1 t) = 0
    · obtain ⟨h, hh⟩ := mem_span_of_addEquationsFiberMap_eq_zero
        (subspaceRootPoint (he := he) a ⟨t, ht⟩) (congrFun hq ⟨t, ht⟩)
      exact ⟨h, hh.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)⟩
    · push Not at ht
      obtain ⟨j₀, hj₀⟩ := ht
      have hu : IsUnit ((D.weierstrassModel c hc).classOf (rootPoint a t) (e j₀)
          (he j₀ _ ((D.weierstrassModel c hc).mem_U _))) := by
        rw [isUnit_fiber_iff, evalFiber_classOf]
        exact hj₀
      refine ⟨Pi.single j₀ (hu.unit⁻¹ * weierstrassFiberMap a q t), ?_⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), Pi.single_eq_same, ← mul_assoc,
        IsUnit.mul_val_inv, one_mul]
  choose h hh using hloc
  choose s hs using fun j ↦ (bijective_weierstrassFiberMap (c := c) (hc := hc) a).2
    fun t ↦ h t j
  exact ⟨s, fun t ↦ (hh t).trans (Finset.sum_congr rfl fun j _ ↦ by rw [hs j])⟩

end Subspace

/-! ### Direct images -/

section Sheaf

-- as in `SGA.Foundations.Analytic.ModulesStalk`: needed for the module structure on sections
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry LocallyRingedSpace Modules

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type} [Fintype σ]

/-- The module structure of the sections of an `𝒪_{Z(D)}`-module over those of `𝒪_{Z(D)}` (as in
`SGA.Foundations.Analytic.WeierstrassMap`). -/
local instance {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)
    (M : D.toLocallyRingedSpace.Modules) (V : Opens D.toLocallyRingedSpace) :
    Module (D.toLocallyRingedSpace.presheaf.obj (op V)) (M.presheaf.obj (op V)) :=
  Modules.modulePresheafSections M V

/-- The module structure of the stalks of an `𝒪_{Z(D)}`-module (as above). -/
local instance {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (D : LocalModelData 𝕜 E)
    (M : D.toLocallyRingedSpace.Modules) (x : D.toLocallyRingedSpace) :
    Module (D.toLocallyRingedSpace.presheaf.stalk x) (M.presheaf.stalk x) :=
  Modules.moduleStalk M x

section General

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {D : LocalModelData 𝕜 E} {D' : LocalModelData 𝕜 E'} {Φ : AnalyticMap D' D}

/-- For a closed morphism of local models, two sections of `Φ_* 𝒪_{Z(D')}` with the same values at
the points over `a` have the same germ at `a`. -/
lemma germ_eq_of_directImageEval_eq (hΦ : IsClosedMap Φ.pointMap)
    {V W : Opens D.toLocallyRingedSpace}
    {a₀ : D.zeroSet} (hV : a₀ ∈ V) (hW : a₀ ∈ W) (u : Φ.directImage.presheaf.obj (op V))
    (w : Φ.directImage.presheaf.obj (op W))
    (h : ∀ y (hyV : Φ.pointMap y ∈ V) (hyW : Φ.pointMap y ∈ W), Φ.pointMap y = a₀ →
      directImageEval u y hyV = directImageEval w y hyW) :
    Φ.directImage.presheaf.germ V a₀ hV u = Φ.directImage.presheaf.germ W a₀ hW w := by
  set V₁ : Opens D.toLocallyRingedSpace := V ⊓ W
  have hV₁ : a₀ ∈ V₁ := ⟨hV, hW⟩
  set u₁ := Φ.directImage.presheaf.map (homOfLE (inf_le_left : V₁ ≤ V)).op u
  set w₁ := Φ.directImage.presheaf.map (homOfLE (inf_le_right : V₁ ≤ W)).op w
  have hfib (y : D'.zeroSet) (hy : Φ.pointMap y = a₀) :
      directImageEval (u₁ - w₁) y (hy ▸ hV₁) = 0 := by
    rw [directImageEval_sub, sub_eq_zero]
    exact h y _ _ hy
  choose N hNo hyN hN using fun y (hy : Φ.pointMap y = a₀) ↦
    exists_nhds_directImageEval_eq_zero (u₁ - w₁) y (hy ▸ hV₁) (hfib y hy)
  obtain ⟨W', hW'o, ha₀W', hW'sub⟩ := hΦ.exists_isOpen_preimage_subset
    (isOpen_iUnion fun y ↦ isOpen_iUnion fun hy ↦ hNo y hy)
    fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, hyN y hy⟩
  let W₂ : Opens D.toLocallyRingedSpace := ⟨W' ∩ SetLike.coe V₁, hW'o.inter V₁.2⟩
  have hW₂ : W₂ ≤ V₁ := fun _ hx ↦ hx.2
  have hres : Φ.directImage.presheaf.map (homOfLE hW₂).op u₁ =
      Φ.directImage.presheaf.map (homOfLE hW₂).op w₁ := by
    refine directImage_ext fun z hz ↦ ?_
    obtain ⟨y, hy, hzN⟩ := Set.mem_iUnion₂.mp (hW'sub hz.1)
    exact sub_eq_zero.mp (hN y hy z hz.2 hzN)
  have hu := TopCat.Presheaf.germ_res_apply Φ.directImage.presheaf
    (homOfLE (inf_le_left : V₁ ≤ V)) a₀ hV₁ u
  have hw := TopCat.Presheaf.germ_res_apply Φ.directImage.presheaf
    (homOfLE (inf_le_right : V₁ ≤ W)) a₀ hV₁ w
  rw [← hu, ← hw, ← TopCat.Presheaf.germ_res_apply _ (homOfLE hW₂) a₀ ⟨ha₀W', hV₁⟩,
    ← TopCat.Presheaf.germ_res_apply _ (homOfLE hW₂) a₀ ⟨ha₀W', hV₁⟩]
  exact congrArg _ hres

end General

section Restriction

variable {D : LocalModelData 𝕜 (σ → 𝕜)} {b : ℕ} {c : Fin b → (σ → 𝕜) → 𝕜}
  {hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z} {r : ℕ} {e : Fin r → (Option σ → 𝕜) → 𝕜}
  {he : ∀ j, ∀ x ∈ (D.weierstrassModel c hc).U, AnalyticAt 𝕜 (e j) x}

variable (D c hc e he) in
/-- The direct image of the structure sheaf of `Z(ω, e)` under the projection to `Z(D)`. -/
abbrev weierstrassSubspaceDirectImage : D.toLocallyRingedSpace.Modules :=
  (weierstrassSubspaceProjection D c hc e he).directImage

variable (D c hc e he) in
/-- Restriction of functions from `Z(ω)` to `Z(ω, e)`, as a morphism of direct images
`π_* 𝒪_{Z(ω)} → π_* 𝒪_{Z(ω, e)}`. -/
def weierstrassRestriction :
    D.weierstrassDirectImage c hc ⟶ weierstrassSubspaceDirectImage D c hc e he :=
  ⟨{ app V := ModuleCat.ofHom (R := D.toLocallyRingedSpace.ringCatSheaf.obj.obj V)
        (X := (D.weierstrassDirectImage c hc).val.obj V)
        (Y := (weierstrassSubspaceDirectImage D c hc e he).val.obj V)
        { toFun s := (weierstrassSubspaceInclusion D c hc e he).sectionMap
            ((Opens.map (D.weierstrassProjection c hc).toHom.base).obj V.unop) s
          map_add' s t := map_add _ s t
          map_smul' a s := by
            apply Subtype.ext
            funext y
            change (weierstrassSubspaceInclusion D c hc e he).fiberMap y.1
                ((D.weierstrassProjection c hc).fiberMap _ _ * _) =
              (weierstrassSubspaceProjection D c hc e he).fiberMap y.1 _ * _
            rw [map_mul, weierstrassSubspaceProjection_fiberMap,
              weierstrassSubspaceInclusion_fiberMap]
            rfl }
     naturality _ := rfl }⟩

lemma directImageEval_weierstrassRestriction {V : Opens D.toLocallyRingedSpace}
    (s : (D.weierstrassDirectImage c hc).presheaf.obj (op V))
    (y : (weierstrassSubspace D c hc e he).zeroSet)
    (hy : (weierstrassSubspaceProjection D c hc e he).pointMap y ∈ V) :
    directImageEval ((weierstrassRestriction D c hc e he).val.app (op V) s) y hy =
      addEquationsFiberMap y (directImageEval s (addEquationsPoint y) hy) :=
  weierstrassSubspaceInclusion_fiberMap y _

/-- Points of `Z(ω, e)` over `a` are the `(a, t)`, `t` a root of `ω(a, ·)` with `e(a, t) = 0`. -/
lemma exists_eq_subspaceRootPoint (a : D.zeroSet) (y : (weierstrassSubspace D c hc e he).zeroSet)
    (hy : (weierstrassSubspaceProjection D c hc e he).pointMap y = a) :
    ∃ t, y = subspaceRootPoint (he := he) a t := by
  obtain ⟨t, ht⟩ := exists_eq_rootPoint a (addEquationsPoint y) hy
  have hy0 := (mem_addEquations_zeroSet.mp y.2).2
  have hval : (y : Option σ → 𝕜) = fiberPoint a.1 t := congrArg Subtype.val ht
  refine ⟨⟨t, fun j ↦ hval ▸ hy0 j⟩, Subtype.ext hval⟩

omit [CompleteSpace 𝕜] in
/-- The inclusion `Z(ω, e) → Z(ω)` is a closed map. -/
lemma isClosedMap_addEquationsPoint :
    IsClosedMap (addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he)) := by
  have hcont : Continuous (addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he)) :=
    continuous_subtype_val.subtype_mk _
  have hind : Topology.IsInducing
      (addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he)) :=
    Topology.IsInducing.of_comp hcont continuous_subtype_val Topology.IsInducing.subtypeVal
  have hrange : Set.range (addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he)) =
      ⋂ j, {z : (D.weierstrassModel c hc).zeroSet | e j z = 0} := by
    ext z
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      exact (mem_addEquations_zeroSet.mp y.2).2
    · intro h
      exact ⟨⟨z.1, mem_addEquations_zeroSet.mpr ⟨z.2, h⟩⟩, rfl⟩
  have hclosed : IsClosed (Set.range
      (addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he))) := by
    rw [hrange]
    refine isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    rw [continuous_iff_continuousAt]
    exact fun z ↦ (he j z ((D.weierstrassModel c hc).mem_U z)).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hinj : Function.Injective
      (addEquationsPoint (D := D.weierstrassModel c hc) (e := e) (he := he)) := fun y y' h ↦
    Subtype.ext (congrArg Subtype.val h :)
  exact (Topology.IsClosedEmbedding.mk ⟨hind, hinj⟩ hclosed).isClosedMap

lemma isClosedMap_weierstrassSubspaceProjection [ProperSpace 𝕜] :
    IsClosedMap (weierstrassSubspaceProjection D c hc e he).pointMap :=
  isClosedMap_weierstrassProjection.comp isClosedMap_addEquationsPoint

end Restriction

section Presentation

variable {D : LocalModelData 𝕜 (σ → 𝕜)} {b : ℕ} {c : Fin b → (σ → 𝕜) → 𝕜}
  {hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z} {r : ℕ} {e : Fin r → (Option σ → 𝕜) → 𝕜}
  {he : ∀ j, ∀ x ∈ (D.weierstrassModel c hc).U, AnalyticAt 𝕜 (e j) x}

lemma stalkMap_comp_apply {X : LocallyRingedSpace} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P)
    (x : X) (m : M.presheaf.stalk x) :
    stalkMap (f ≫ g) x m = stalkMap g x (stalkMap f x m) := by
  obtain ⟨V, hx, m, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [Modules.stalkMap_germ, Modules.stalkMap_germ, Modules.stalkMap_germ]
  rfl

variable (D c hc e he) in
/-- The morphism `𝒪_{Z(D)}ᵇ → π_* 𝒪_{Z(ω, e)}` sending the `k`-th basis vector to `tᵏ`. -/
def weierstrassSubspaceBasisHom :
    freeModule D.toLocallyRingedSpace (Fin b) ⟶ weierstrassSubspaceDirectImage D c hc e he :=
  D.weierstrassBasisHom c hc ≫ weierstrassRestriction D c hc e he

variable (D c hc e he) in
/-- The global section `e_j tᵏ` of `π_* 𝒪_{Z(ω)}`. -/
def weierstrassRelationSection (jk : Fin r × Fin b) : (D.weierstrassDirectImage c hc).sections :=
  sectionOfTop (show (D.weierstrassDirectImage c hc).presheaf.obj (op ⊤) from
    (D.weierstrassModel c hc).globalSection (fun x ↦ e jk.1 x * x none ^ (jk.2 : ℕ))
      fun x hx ↦ (he jk.1 x hx).mul (analyticAt_lastCoordinate_pow _ x))

variable (D c hc e he) in
/-- The relations `(𝒪_{Z(D)}ᵇ)ʳ → 𝒪_{Z(D)}ᵇ`: the `(j, k)`-th basis vector goes to the coordinates
of `e_j tᵏ` in the basis `1, t, …, t^{b-1}` of `π_* 𝒪_{Z(ω)}`. -/
def weierstrassRelationHom [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    freeModule D.toLocallyRingedSpace (Fin r × Fin b) ⟶ freeModule D.toLocallyRingedSpace (Fin b) :=
  haveI := isIso_weierstrassBasisHom (D := D) (c := c) (hc := hc)
  (SheafOfModules.freeHomEquiv _).symm (weierstrassRelationSection D c hc e he) ≫
    inv (D.weierstrassBasisHom c hc)

lemma weierstrassRelationHom_comp [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    weierstrassRelationHom D c hc e he ≫ D.weierstrassBasisHom c hc =
      (SheafOfModules.freeHomEquiv _).symm (weierstrassRelationSection D c hc e he) := by
  rw [weierstrassRelationHom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma weierstrassRelationHom_comp_basisHom [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    weierstrassRelationHom D c hc e he ≫ weierstrassSubspaceBasisHom D c hc e he = 0 := by
  rw [weierstrassSubspaceBasisHom, ← Category.assoc, weierstrassRelationHom_comp]
  ext V s
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeBasis V.unop s
  change (weierstrassRestriction D c hc e he).val.app V
    (((SheafOfModules.freeHomEquiv _).symm (weierstrassRelationSection D c hc e he)).val.app V
      (∑ i, a i • freeBasis i V.unop)) = 0
  rw [freeHomEquiv_symm_app_sum_smul_freeBasis, map_sum]
  refine Finset.sum_eq_zero fun jk _ ↦ ?_
  rw [app_smul]
  refine (congrArg (a jk • ·) (directImage_ext fun y hy ↦ ?_)).trans (smul_zero _)
  rw [directImageEval_weierstrassRestriction, directImageEval_zero]
  change addEquationsFiberMap y ((D.weierstrassModel c hc).classOf _ _ _) = 0
  refine (congrArg _ ((D.weierstrassModel c hc).classOf_mul (x := addEquationsPoint y)
    (g := e jk.1) (h := fun x ↦ x none ^ (jk.2 : ℕ)) (he jk.1 _ ((D.weierstrassModel c hc).mem_U _))
      (analyticAt_lastCoordinate_pow _ _))).trans ?_
  rw [map_mul, addEquationsFiberMap_classOf_e, zero_mul]

/-- A germ at `a` of a section of `𝒪_{Z(D)}` with value `q` at `a`. -/
lemma exists_section_eq (a₀ : D.zeroSet) (q : D.Fiber a₀) :
    ∃ (V' : Opens D.toLocallyRingedSpace) (h : a₀ ∈ V')
      (g : D.toLocallyRingedSpace.presheaf.obj (op V')),
        (show D.presheaf.obj (op V') from g).1 ⟨a₀, h⟩ = q := by
  obtain ⟨g, hg⟩ := D.stalkToFiber_surjective a₀ q
  obtain ⟨V', h, g, rfl⟩ := D.presheaf.exists_germ_eq g
  exact ⟨V', h, g, (D.stalkToFiber_germ V' a₀ h g).symm.trans hg⟩

lemma exists_le_forall_le {ι : Type} [Finite ι] (a₀ : D.toLocallyRingedSpace)
    (V : ι → Opens D.toLocallyRingedSpace) (hV : ∀ i, a₀ ∈ V i) :
    ∃ V₁ : Opens D.toLocallyRingedSpace, a₀ ∈ V₁ ∧ ∀ i, V₁ ≤ V i :=
  ⟨⟨⋂ i, SetLike.coe (V i), isOpen_iInter_of_finite fun i ↦ (V i).2⟩, Set.mem_iInter.mpr hV,
    fun i _ hx ↦ Set.mem_iInter.mp hx i⟩

lemma epi_weierstrassSubspaceBasisHom [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    Epi (weierstrassSubspaceBasisHom D c hc e he) := by
  rw [epi_iff_stalkFunctor_map_epi]
  intro a₀
  rw [ModuleCat.epi_iff_surjective]
  change Function.Surjective (stalkMap (weierstrassSubspaceBasisHom D c hc e he) a₀)
  intro n
  obtain ⟨V, ha₀, u, rfl⟩ :=
    (weierstrassSubspaceDirectImage D c hc e he).presheaf.exists_germ_eq n
  obtain ⟨q, hq⟩ := surjective_weierstrassSubspaceFiberMap (he := he) a₀
    fun t ↦ directImageEval u (subspaceRootPoint a₀ t) ha₀
  choose Vk hVk g hg using fun k ↦ exists_section_eq a₀ (q k)
  obtain ⟨V₁, ha₁, hV₁k⟩ := exists_le_forall_le a₀ Vk hVk
  set a : Fin b → D.toLocallyRingedSpace.presheaf.obj (op V₁) :=
    fun k ↦ D.toLocallyRingedSpace.presheaf.map (homOfLE (hV₁k k)).op (g k)
  refine ⟨(freeModule D.toLocallyRingedSpace (Fin b)).presheaf.germ V₁ a₀ ha₁
    (∑ k, a k • freeBasis k V₁), ?_⟩
  rw [Modules.stalkMap_germ]
  refine germ_eq_of_directImageEval_eq isClosedMap_weierstrassSubspaceProjection ha₁ ha₀ _ u
    fun y hy₁ hyV hy ↦ ?_
  obtain ⟨t, rfl⟩ := exists_eq_subspaceRootPoint a₀ y hy
  change directImageEval ((weierstrassRestriction D c hc e he).val.app (op V₁)
    ((D.weierstrassBasisHom c hc).val.app (op V₁) (∑ k, a k • freeBasis k V₁))) _ hy₁ = _
  rw [directImageEval_weierstrassRestriction, directImageEval_weierstrassBasisHom]
  have ha : (fun k ↦ (show D.presheaf.obj (op V₁) from a k).1 ⟨a₀, ha₁⟩) = q :=
    funext fun k ↦ hg k
  exact (congrArg (fun q ↦ weierstrassSubspaceFiberMap (he := he) a₀ q t) ha).trans
    (congrFun hq t)

lemma exact_weierstrassRelation [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    (ShortComplex.mk _ _ (weierstrassRelationHom_comp_basisHom (D := D) (c := c) (hc := hc)
      (e := e) (he := he))).Exact := by
  rw [exact_iff_stalkFunctor_map_exact]
  intro a₀
  rw [ShortComplex.moduleCat_exact_iff]
  intro x₂ hx₂
  change stalkMap (weierstrassSubspaceBasisHom D c hc e he) a₀ x₂ = 0 at hx₂
  obtain ⟨V, ha₀, s, rfl⟩ := (freeModule D.toLocallyRingedSpace (Fin b)).presheaf.exists_germ_eq x₂
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeBasis V s
  rw [Modules.stalkMap_germ] at hx₂
  obtain ⟨W, haW, iV, _, hW⟩ := TopCat.Presheaf.germ_eq _ a₀ ha₀ ha₀ _ 0
    (hx₂.trans (map_zero _).symm)
  have hψ : weierstrassSubspaceFiberMap (he := he) a₀
      (fun k ↦ (show D.presheaf.obj (op V) from a k).1 ⟨a₀, ha₀⟩) = 0 := by
    funext t
    have := congrArg (fun s ↦ directImageEval s (subspaceRootPoint (he := he) a₀ t) haW) hW
    simp only [directImageEval_res, map_zero, directImageEval_zero] at this
    change directImageEval ((weierstrassRestriction D c hc e he).val.app (op V)
      ((D.weierstrassBasisHom c hc).val.app (op V) (∑ k, a k • freeBasis k V))) _ _ = 0 at this
    rw [directImageEval_weierstrassRestriction, directImageEval_weierstrassBasisHom] at this
    exact this
  obtain ⟨s, hs⟩ := exists_eq_sum_of_weierstrassSubspaceFiberMap_eq_zero a₀ hψ
  choose Vk hVk g hg using fun jk : Fin r × Fin b ↦ exists_section_eq a₀ (s jk.1 jk.2)
  obtain ⟨V₁, ha₁, hV₁k⟩ := exists_le_forall_le a₀ Vk hVk
  set g₁ : Fin r × Fin b → D.toLocallyRingedSpace.presheaf.obj (op V₁) :=
    fun jk ↦ D.toLocallyRingedSpace.presheaf.map (homOfLE (hV₁k jk)).op (g jk)
  refine ⟨(freeModule D.toLocallyRingedSpace (Fin r × Fin b)).presheaf.germ V₁ a₀ ha₁
    (∑ jk, g₁ jk • freeBasis jk V₁), ?_⟩
  change stalkMap (weierstrassRelationHom D c hc e he) a₀ _ = _
  have hinj : Function.Injective (stalkMap (D.weierstrassBasisHom c hc) a₀) :=
    (ModuleCat.mono_iff_injective _).mp
      ((mono_iff_stalkFunctor_map_mono _).mp mono_weierstrassBasisHom a₀)
  apply hinj
  rw [← stalkMap_comp_apply, weierstrassRelationHom_comp, Modules.stalkMap_germ,
    Modules.stalkMap_germ, freeHomEquiv_symm_app_sum_smul_freeBasis]
  refine germ_eq_of_directImageEval_eq isClosedMap_weierstrassProjection ha₁ ha₀ _ _
    fun y hy₁ hyV hy ↦ ?_
  obtain ⟨t, rfl⟩ := exists_eq_rootPoint a₀ y hy
  have hL (jk : Fin r × Fin b) : directImageEval (g₁ jk • (D.weierstrassDirectImage c hc).sectionAt
      (weierstrassRelationSection D c hc e he jk) V₁) (rootPoint a₀ t) hy₁ =
        (D.weierstrassProjection c hc).fiberMap (rootPoint a₀ t) (s jk.1 jk.2) *
          ((D.weierstrassModel c hc).classOf (rootPoint a₀ t) (e jk.1)
            (he jk.1 _ ((D.weierstrassModel c hc).mem_U _)) *
          (D.weierstrassModel c hc).classOf (rootPoint a₀ t) (fun x ↦ x none ^ (jk.2 : ℕ))
            (analyticAt_lastCoordinate_pow _ _)) := by
    rw [directImageEval_smul]
    exact congrArg₂ (· * ·) (congrArg _ (hg jk))
      ((D.weierstrassModel c hc).classOf_mul (x := rootPoint a₀ t) (g := e jk.1)
        (h := fun x ↦ x none ^ (jk.2 : ℕ)) _ _)
  rw [directImageEval_sum, Finset.sum_congr rfl fun jk _ ↦ hL jk,
    directImageEval_weierstrassBasisHom]
  change _ = weierstrassFiberMap a₀
    (fun k ↦ (show D.presheaf.obj (op V) from a k).1 ⟨a₀, ha₀⟩) t
  rw [hs t, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weierstrassFiberMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Grauert's finite mapping theorem for closed subspaces of Weierstrass models** (structure
sheaf): for `Y = Z(ω, e₁, …, e_r) ⊆ Z(ω) ⊆ Z(D) × 𝕜`, the direct image of `𝒪_Y` under the
projection to `Z(D)` is of finite presentation: it is the cokernel of the map
`(𝒪_{Z(D)}ᵇ)ʳ → 𝒪_{Z(D)}ᵇ` given by multiplication by the `e_j` on `π_* 𝒪_{Z(ω)} ≅ 𝒪_{Z(D)}ᵇ`
(`exact_weierstrassRelation`, `epi_weierstrassSubspaceBasisHom`). -/
theorem isFinitePresentation_weierstrassSubspaceDirectImage [IsAlgClosed 𝕜] [ProperSpace 𝕜] :
    SheafOfModules.IsFinitePresentation.{0} (weierstrassSubspaceDirectImage D c hc e he) := by
  have hS := exact_weierstrassRelation (D := D) (c := c) (hc := hc) (e := e) (he := he)
  have : Epi (ShortComplex.mk _ _ (weierstrassRelationHom_comp_basisHom (D := D) (c := c)
      (hc := hc) (e := e) (he := he))).g := epi_weierstrassSubspaceBasisHom
  have hfp := isFinitePresentation_cokernel (weierstrassRelationHom D c hc e he)
  exact Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{0, 0, 0}
    ((Limits.cokernelIsCokernel _).coconePointUniqueUpToIso hS.gIsCokernel) hfp

end Presentation

end Sheaf

end LocalModelData

end AnalyticGeometry
