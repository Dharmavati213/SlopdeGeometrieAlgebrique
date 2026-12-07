/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapPresentation
import SGA.Foundations.Analytic.FiniteMapHomExists
import SGA.Foundations.Analytic.WeierstrassMap
import SGA.Foundations.Analytic.LocalModelSections
import SGA.Foundations.Analytic.StructureSheafCoherentStacks

/-!
# Weierstrass projections: coherence, and maps into `Z(ω)`

Let `π : Z(ω) → Z(D)` be the projection of the Weierstrass model of `ω = tᵇ + ∑ c_k tᵏ` over a local
model `Z(D)` (`LocalModelData.weierstrassProjection`), over an algebraically closed, locally compact
field.

* `bijective_weierstrassCombination`: on the fibres, `1, t, …, t^{b-1}` is a basis of
  `π_* 𝒪_{Z(ω)}`; hence `π_* 𝒪_{Z(ω)}` is coherent in the sense of fibres
  (`isDirectImageCoherentAt_weierstrassProjection`).
* `exists_hom_weierstrassModel`: let `p : Y → Z(D)` be a morphism with trivial residue field
  extensions, and `τ` a global section of `𝒪_Y` with `τᵇ + ∑ p^*(c_k) τᵏ = 0`. Then there is a
  morphism `h : Y → Z(ω)` over `Z(D)` with `h^* t = τ`. It is given by the map of algebras
  `π_* 𝒪_{Z(ω)} = 𝒪_{Z(D)}[t]/(ω) → p_* 𝒪_Y`, `t ↦ τ` (`exists_hom_of_pushforward`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped Polynomial

namespace AnalyticGeometry

namespace LocalModelData

open AlgebraicGeometry.LocallyRingedSpace

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {σ : Type} [Fintype σ]
  (D : LocalModelData 𝕜 (σ → 𝕜)) {b : ℕ} (c : Fin b → (σ → 𝕜) → 𝕜)
  (hc : ∀ k, ∀ z ∈ D.U, AnalyticAt 𝕜 (c k) z)

/-- The projection `π : Z(ω) → Z(D)` as a morphism of locally ringed spaces. -/
abbrev weierstrassHom :
    (D.weierstrassModel c hc).toLocallyRingedSpace ⟶ D.toLocallyRingedSpace :=
  (D.weierstrassProjection c hc).toHom

/-- The function `tᵏ` on `Z(ω)`. -/
def weierstrassPower (k : ℕ) :
    (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.obj (op ⊤) :=
  (D.weierstrassModel c hc).globalSection (fun x ↦ x none ^ k)
    fun x _ ↦ analyticAt_lastCoordinate_pow k x

/-- The coefficient `c_k` as a function on `Z(D)`. -/
def weierstrassCoefficient (k : Fin b) : D.toLocallyRingedSpace.presheaf.obj (op ⊤) :=
  D.globalSection (c k) (hc k)

variable {D c hc}

/-- The algebra structure of the fibre over `x`, at the point `(x, t)` of `Z(ω)`, in terms of the
local rings `𝒪_{E,x}/(f)`. -/
lemma stalkIso_fiberHom_rootPoint (x : D.zeroSet)
    (t : residueRoots x.1 (weierstrassGermPolynomial (c := c) (hc := hc) x))
    (r : D.toLocallyRingedSpace.presheaf.stalk x) :
    (D.weierstrassModel c hc).stalkIso (rootPoint x t)
      (LocallyRingedSpace.fiberHom (D.weierstrassHom c hc) x r ⟨rootPoint x t, rfl⟩) =
      (D.weierstrassProjection c hc).fiberMap (rootPoint x t) (D.stalkIso x r) := by
  obtain ⟨W, hW, a, rfl⟩ := D.toLocallyRingedSpace.presheaf.exists_germ_eq r
  have h₁ := congrFun (fiberHom_germ (D.weierstrassHom c hc) hW a) ⟨rootPoint x t, rfl⟩
  refine (congrArg ((D.weierstrassModel c hc).stalkIso (rootPoint x t)) h₁).trans ?_
  refine ((D.weierstrassModel c hc).stalkToFiber_germ _ _ _ _).trans ?_
  have h₂ : D.stalkIso x (D.toLocallyRingedSpace.presheaf.germ W x hW a) = a.1 ⟨x, hW⟩ :=
    D.stalkToFiber_germ W x hW a
  refine ((D.weierstrassProjection c hc).toHom_c_app_apply W a (rootPoint x t) hW).trans ?_
  exact congrArg ((D.weierstrassProjection c hc).fiberMap (rootPoint x t)) h₂.symm

lemma stalkIso_fiberGerm_rootPoint (x : D.zeroSet)
    (t : residueRoots x.1 (weierstrassGermPolynomial (c := c) (hc := hc) x)) (k : ℕ) :
    (D.weierstrassModel c hc).stalkIso (rootPoint x t)
      (fiberGerm (D.weierstrassHom c hc) (W := ⊤) (x := x) trivial
        (D.weierstrassPower c hc k) ⟨rootPoint x t, rfl⟩) =
      (D.weierstrassModel c hc).classOf (rootPoint x t) (fun y ↦ y none ^ k)
        (analyticAt_lastCoordinate_pow _ _) :=
  (D.weierstrassModel c hc).stalkToFiber_germ _ _ _ _

variable (D c hc) in
/-- The combination `∑ r_k tᵏ` on the fibre over `x`. -/
def weierstrassCombination (x : D.zeroSet)
    (r : Fin b → D.toLocallyRingedSpace.presheaf.stalk x) :
    ∀ y : (D.weierstrassHom c hc).base ⁻¹' {x},
      (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.stalk y.1 :=
  ∑ k : Fin b, LocallyRingedSpace.fiberHom (D.weierstrassHom c hc) x (r k) *
    fiberGerm (D.weierstrassHom c hc) (W := ⊤) (x := x) trivial (D.weierstrassPower c hc k)

lemma stalkIso_weierstrassCombination (x : D.zeroSet)
    (r : Fin b → D.toLocallyRingedSpace.presheaf.stalk x)
    (t : residueRoots x.1 (weierstrassGermPolynomial (c := c) (hc := hc) x)) :
    (D.weierstrassModel c hc).stalkIso (rootPoint x t)
      (D.weierstrassCombination c hc x r ⟨rootPoint x t, rfl⟩) =
      weierstrassFiberMap x (fun k ↦ D.stalkIso x (r k)) t := by
  rw [weierstrassCombination, Finset.sum_apply]
  refine (map_sum ((D.weierstrassModel c hc).stalkIso (rootPoint x t)) _ _).trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine (map_mul ((D.weierstrassModel c hc).stalkIso (rootPoint x t)) _ _).trans ?_
  exact congrArg₂ (· * ·) (stalkIso_fiberHom_rootPoint x t (r k))
    (stalkIso_fiberGerm_rootPoint x t k)

/-- On the fibre over `x`, `1, t, …, t^{b-1}` is a basis of `π_* 𝒪_{Z(ω)}`. -/
theorem bijective_weierstrassCombination [IsAlgClosed 𝕜] (x : D.zeroSet) :
    Function.Bijective (D.weierstrassCombination c hc x) := by
  have hbij := bijective_weierstrassFiberMap (D := D) (c := c) (hc := hc) x
  constructor
  · intro r r' h
    have h' : (fun k ↦ D.stalkIso x (r k)) = fun k ↦ D.stalkIso x (r' k) := by
      apply hbij.1
      funext t
      rw [← stalkIso_weierstrassCombination, ← stalkIso_weierstrassCombination, h]
    funext k
    exact (D.stalkIso x).injective (congrFun h' k)
  · intro g
    obtain ⟨r, hr⟩ := hbij.2 fun t ↦
      (D.weierstrassModel c hc).stalkIso (rootPoint x t) (g ⟨rootPoint x t, rfl⟩)
    refine ⟨fun k ↦ (D.stalkIso x).symm (r k), funext fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨t, rfl⟩ := exists_eq_rootPoint x y hy
    apply ((D.weierstrassModel c hc).stalkIso (rootPoint x t)).injective
    refine (stalkIso_weierstrassCombination x _ t).trans ?_
    have h₁ : (fun k ↦ D.stalkIso x ((D.stalkIso x).symm (r k))) = r :=
      funext fun k ↦ RingEquiv.apply_symm_apply _ _
    rw [h₁, hr]

instance t2Space_toLocallyRingedSpace {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (D : LocalModelData 𝕜 E) : T2Space D.toLocallyRingedSpace.toPresheafedSpace :=
  inferInstanceAs (T2Space D.zeroSet)

variable [IsAlgClosed 𝕜] [ProperSpace 𝕜]

/-- **Weierstrass projections have coherent direct images**, in the sense of fibres. -/
theorem isDirectImageCoherentAt_weierstrassProjection (x : D.zeroSet) :
    IsDirectImageCoherentAt (D.weierstrassHom c hc) x := by
  refine isDirectImageCoherentAt_of_presentation D.hasLocallyFiniteRelations
    isClosedMap_weierstrassProjection (W := ⊤) (x₀ := x) trivial
    (ι₀ := Fin b) (lam := Empty) (fun k ↦ D.weierstrassPower c hc k) (fun m ↦ m.elim)
    (fun x' _ g ↦ ?_) fun x' _ r ↦ ?_
  · obtain ⟨r, rfl⟩ := (bijective_weierstrassCombination x').2 g
    exact ⟨r, rfl⟩
  · have h0 : D.weierstrassCombination c hc x' 0 = 0 := by
      rw [weierstrassCombination]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.zero_apply, map_zero, zero_mul]
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
    constructor
    · intro h
      exact (bijective_weierstrassCombination x').1 (Eq.trans h h0.symm)
    · rintro rfl
      exact h0

/-! ### Maps into `Z(ω)` -/

section Hom

variable (D c hc) in
/-- The polynomial `ω` with coefficients the sections of `𝒪_{Z(D)}` over `W`. -/
def weierstrassSectionPolynomial (W : Opens D.toLocallyRingedSpace) :
    (D.toLocallyRingedSpace.presheaf.obj (op W))[X] :=
  Polynomial.X ^ b + ∑ k : Fin b, Polynomial.C (D.toLocallyRingedSpace.presheaf.map
    (homOfLE (le_top : W ≤ ⊤)).op (D.weierstrassCoefficient c hc k)) * Polynomial.X ^ (k : ℕ)

omit [IsAlgClosed 𝕜] [ProperSpace 𝕜] in
lemma monic_weierstrassSectionPolynomial (W : Opens D.toLocallyRingedSpace) :
    (D.weierstrassSectionPolynomial c hc W).Monic :=
  Polynomial.monic_X_pow_add (degree_sum_fin_C_mul_X_pow_lt _)

/-- Evaluation of polynomials with coefficients in `Γ(W, 𝒪_X)` at a global section `τ` of `𝒪_Y`. -/
def sectionEval {X Y : LocallyRingedSpace.{0}} (p : Y ⟶ X) (τ : Y.presheaf.obj (op ⊤))
    (W : Opens X) : (X.presheaf.obj (op W))[X] →+*
      Y.presheaf.obj (op ((Opens.map p.base).obj W)) :=
  Polynomial.eval₂RingHom (p.c.app (op W)).hom
    (Y.presheaf.map (homOfLE (le_top : (Opens.map p.base).obj W ≤ ⊤)).op τ)

omit [IsAlgClosed 𝕜] [ProperSpace 𝕜] [CompleteSpace 𝕜] [Fintype σ] in
lemma sectionEval_C {X Y : LocallyRingedSpace.{0}} (p : Y ⟶ X) (τ : Y.presheaf.obj (op ⊤))
    (W : Opens X) (a : X.presheaf.obj (op W)) :
    sectionEval p τ W (Polynomial.C a) = p.c.app (op W) a :=
  Polynomial.eval₂_C _ _

lemma sectionEval_X {X Y : LocallyRingedSpace.{0}} (p : Y ⟶ X) (τ : Y.presheaf.obj (op ⊤))
    (W : Opens X) : sectionEval p τ W Polynomial.X =
      Y.presheaf.map (homOfLE (le_top : (Opens.map p.base).obj W ≤ ⊤)).op τ :=
  Polynomial.eval₂_X _ _

/-- Evaluation is compatible with restriction. -/
lemma sectionEval_map {X Y : LocallyRingedSpace.{0}} (p : Y ⟶ X) (τ : Y.presheaf.obj (op ⊤))
    {W W' : Opens X} (j : W' ⟶ W) (P : (X.presheaf.obj (op W))[X]) :
    sectionEval p τ W' (P.map (X.presheaf.map j.op).hom) =
      Y.presheaf.map ((Opens.map p.base).map j).op (sectionEval p τ W P) := by
  have h : (sectionEval p τ W').comp (Polynomial.mapRingHom (X.presheaf.map j.op).hom) =
      (Y.presheaf.map ((Opens.map p.base).map j).op).hom.comp (sectionEval p τ W) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        sectionEval_C, sectionEval_C]
      exact congrArg (fun k ↦ k.hom a) (p.c.naturality j.op)
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        sectionEval_X, sectionEval_X]
      change _ = (Y.presheaf.map _ ≫ Y.presheaf.map _).hom τ
      rw [← Functor.map_comp]
      rfl
  exact congrArg (fun k ↦ k P) h

omit [IsAlgClosed 𝕜] [ProperSpace 𝕜] in
/-- The germs of the value of a polynomial of degree `< b` at `t`, on the fibre over `x`. -/
lemma fiberGerm_sectionEval_sum (W : Opens D.toLocallyRingedSpace) {x : D.zeroSet} (hx : x ∈ W)
    (a : Fin b → D.toLocallyRingedSpace.presheaf.obj (op W)) :
    fiberGerm (D.weierstrassHom c hc) hx (sectionEval (D.weierstrassHom c hc)
      (D.weierstrassPower c hc 1) W (∑ k : Fin b, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ))) =
      D.weierstrassCombination c hc x
        fun k ↦ D.toLocallyRingedSpace.presheaf.germ W x hx (a k) := by
  rw [map_sum, map_sum, weierstrassCombination]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, sectionEval_C, fiberHom_germ, map_pow, sectionEval_X]
  congr 1
  funext y
  change (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.germ _ y.1 _
    ((D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.map _
      (D.weierstrassPower c hc 1) ^ (k : ℕ)) =
    (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.germ _ y.1 _ _
  rw [map_pow, TopCat.Presheaf.germ_res_apply, ← map_pow]
  congr 1
  refine Subtype.ext (funext fun z ↦ ?_)
  change (D.weierstrassModel c hc).classOf z.1 (fun x ↦ x none ^ 1)
      (analyticAt_lastCoordinate_pow 1 _) ^ (k : ℕ) =
    (D.weierstrassModel c hc).classOf z.1 (fun x ↦ x none ^ (k : ℕ))
      (analyticAt_lastCoordinate_pow _ _)
  rw [classOf, classOf, germOf_lastCoordinate_pow, germOf_lastCoordinate_pow, ← map_pow, pow_one]

/-- Every section of `π_* 𝒪_{Z(ω)}` is a polynomial in `t`. -/
theorem surjective_sectionEval (W : Opens D.toLocallyRingedSpace) :
    Function.Surjective (sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W) := by
  intro s
  -- the coefficients of the germs
  have hcoef (x : W) := (bijective_weierstrassCombination (c := c) (hc := hc) x.1).2
    (fiberGerm (D.weierstrassHom c hc) x.2 s)
  choose r hr using hcoef
  have hloc (x : W) : ∃ (W' : Opens D.toLocallyRingedSpace) (h : W' ≤ W) (_ : x.1 ∈ W')
      (a : Fin b → D.toLocallyRingedSpace.presheaf.obj (op W')),
      ∀ (z : W) (hz : z.1 ∈ W') (k : Fin b),
        D.toLocallyRingedSpace.presheaf.germ W' z.1 hz (a k) = r z k := by
    let v (k : Fin b) := (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.map
      ((Opens.map (D.weierstrassHom c hc).base).map (homOfLE (le_top : W ≤ ⊤))).op
      (D.weierstrassPower c hc k)
    have hv {z : D.zeroSet} (hz : z ∈ W) (k : Fin b) : fiberGerm (D.weierstrassHom c hc) hz (v k) =
        fiberGerm (D.weierstrassHom c hc) (W := ⊤) (x := z) trivial (D.weierstrassPower c hc k) :=
      fiberGerm_map (D.weierstrassHom c hc) le_top hz _
    obtain ⟨W', h, hx, a, ha⟩ := exists_map_eq_sum_of_fiberGerm_eq (p := D.weierstrassHom c hc)
      isClosedMap_weierstrassProjection x.2 v s (r x) (by
        rw [← hr x, weierstrassCombination]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hv x.2 k])
    refine ⟨W', h, hx, a, fun z hz k ↦ ?_⟩
    have h₁ : D.weierstrassCombination c hc z.1
        (fun k ↦ D.toLocallyRingedSpace.presheaf.germ W' z.1 hz (a k)) =
        D.weierstrassCombination c hc z.1 (r z) := by
      rw [hr z]
      refine Eq.trans ?_ (ha z.1 hz).symm
      rw [weierstrassCombination]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hv z.2 k]
    exact congrFun ((bijective_weierstrassCombination (c := c) (hc := hc) z.1).1 h₁) k
  -- glue the coefficients
  have hglue (k : Fin b) := exists_section_of_locally_germ (X := D.toLocallyRingedSpace) W
    (fun x ↦ r x k) (fun x ↦ by
      obtain ⟨W', h, hx, a, ha⟩ := hloc x
      exact ⟨W', hx, a k, fun z hz ↦ ha z hz k⟩)
  choose a ha using hglue
  refine ⟨∑ k : Fin b, Polynomial.C (a k) * Polynomial.X ^ (k : ℕ), ?_⟩
  refine TopCat.Presheaf.section_ext (D.weierstrassModel c hc).toLocallyRingedSpace.sheaf _ _ _
    fun y hy ↦ ?_
  let x : W := ⟨(D.weierstrassHom c hc).base y, hy⟩
  have h₁ := fiberGerm_sectionEval_sum (c := c) (hc := hc) W x.2 a
  have h₂ : (fun k ↦ D.toLocallyRingedSpace.presheaf.germ W x.1 x.2 (a k)) = r x :=
    funext fun k ↦ ha k x
  rw [h₂, hr x] at h₁
  exact congrFun h₁ ⟨y, rfl⟩

omit [IsAlgClosed 𝕜] [ProperSpace 𝕜] in
/-- `ω(t) = 0` on `Z(ω)`. -/
theorem sectionEval_weierstrassSectionPolynomial (W : Opens D.toLocallyRingedSpace) :
    sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W
      (D.weierstrassSectionPolynomial c hc W) = 0 := by
  have h1 : D.weierstrassSectionPolynomial c hc W =
      (D.weierstrassSectionPolynomial c hc ⊤).map
        (D.toLocallyRingedSpace.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom := by
    simp only [weierstrassSectionPolynomial, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    congr 1
  have h0 : sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) ⊤
      (D.weierstrassSectionPolynomial c hc ⊤) = 0 := by
    refine ext_sectionFiber fun y hy ↦ ?_
    obtain ⟨x, hx⟩ : ∃ x, (D.weierstrassProjection c hc).pointMap y = x := ⟨_, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq_rootPoint x y hx
    let S := D.weierstrassModel c hc
    -- the value of a section at the point `(x, t)`
    let ev := S.sectionFiber ⊤ (rootPoint x t) trivial
    let mk := Ideal.Quotient.mk (S.ideal (rootPoint x t) (S.mem_U (rootPoint x t)))
    have hω : mk (fiberEval x.1 t.1 (weierstrassGermPolynomial (c := c) (hc := hc) x)) = 0 := by
      rw [fiberEval_germPolynomial]
      exact S.classOf_f (rootPoint x t) ⟨0, Nat.succ_pos _⟩
    have hT : ev (D.weierstrassPower c hc 1) = mk (lastCoordinateGerm (fiberPoint x.1 t.1)) := by
      change mk (germOf (fun y : Option σ → 𝕜 ↦ y none ^ 1) (analyticAt_lastCoordinate_pow 1 _)) = _
      rw [germOf_lastCoordinate_pow, pow_one]
    have hC (k : Fin b) :
        ev ((D.weierstrassHom c hc).c.app (op ⊤) (D.weierstrassCoefficient c hc k)) =
        mk (fiberPullback x.1 t.1 (germOf (c k) (hc k x.1 (D.mem_U x)))) := by
      refine ((D.weierstrassProjection c hc).fiberMap_classOf (rootPoint x t) (c k)
        (hc k x.1 (D.mem_U x))).trans ?_
      rw [fiberPullback_germOf]
      rfl
    let ψ : (D.toLocallyRingedSpace.presheaf.obj (op ⊤))[X] →+* S.Fiber (rootPoint x t) :=
      RingHom.comp ev (sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) ⊤)
    have hψX : ψ Polynomial.X = mk (lastCoordinateGerm (fiberPoint x.1 t.1)) := by
      refine Eq.trans ?_ hT
      exact congrArg ev (sectionEval_X (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) ⊤)
    have hψC (k : Fin b) : ψ (Polynomial.C (D.toLocallyRingedSpace.presheaf.map
        (homOfLE (le_top : (⊤ : Opens D.toLocallyRingedSpace) ≤ ⊤)).op
          (D.weierstrassCoefficient c hc k))) =
        mk (fiberPullback x.1 t.1 (germOf (c k) (hc k x.1 (D.mem_U x)))) := by
      refine Eq.trans ?_ (hC k)
      refine (congrArg ev (sectionEval_C (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) ⊤
        _)).trans ?_
      exact congrArg (fun a ↦ ev ((D.weierstrassHom c hc).c.app (op ⊤) a))
        (congrArg (fun f ↦ f.hom (D.weierstrassCoefficient c hc k))
          (D.toLocallyRingedSpace.presheaf.map_id (op ⊤)))
    have hψ : ψ (D.weierstrassSectionPolynomial c hc ⊤) = 0 := by
      rw [← hω, weierstrassSectionPolynomial]
      change _ = mk (fiberEval x.1 t.1 (Polynomial.X ^ b + ∑ k : Fin b,
        Polynomial.C (germOf (c k) (hc k x.1 (D.mem_U x))) * Polynomial.X ^ (k : ℕ)))
      rw [map_add, map_add, map_add, map_pow, map_pow, map_pow, hψX, fiberEval_X, map_sum, map_sum,
        map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hψX, hψC, fiberEval_X, fiberEval_C]
    exact hψ.trans (map_zero ev).symm
  rw [h1, sectionEval_map, h0, map_zero]

omit [ProperSpace 𝕜] in
/-- A polynomial which vanishes at `t` on `Z(ω)` is a multiple of `ω`. -/
theorem weierstrassSectionPolynomial_dvd (W : Opens D.toLocallyRingedSpace)
    {P : (D.toLocallyRingedSpace.presheaf.obj (op W))[X]}
    (hP : sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W P = 0) :
    D.weierstrassSectionPolynomial c hc W ∣ P := by
  let ω := D.weierstrassSectionPolynomial c hc W
  have hω : ω.Monic := monic_weierstrassSectionPolynomial W
  rcases subsingleton_or_nontrivial (D.toLocallyRingedSpace.presheaf.obj (op W)) with hs | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  have hdeg : ω.degree = b := by
    change (Polynomial.X ^ b + _ : (D.toLocallyRingedSpace.presheaf.obj (op W))[X]).degree = _
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact degree_sum_fin_C_mul_X_pow_lt _
  let R := P %ₘ ω
  have hR : R.degree < b := hdeg ▸ Polynomial.degree_modByMonic_lt P hω
  have hRsum : ∑ k : Fin b, Polynomial.C (R.coeff k) * Polynomial.X ^ (k : ℕ) = R :=
    sum_fin_C_mul_X_pow_coeff hR
  have hRev : sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W R = 0 := by
    have h := congrArg (sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W)
      (Polynomial.modByMonic_add_div P ω)
    rw [map_add, map_mul, sectionEval_weierstrassSectionPolynomial, zero_mul, add_zero, hP] at h
    exact h
  have hcoeff (k : Fin b) : R.coeff k = 0 := by
    refine TopCat.Presheaf.section_ext D.toLocallyRingedSpace.sheaf W _ _ fun x hx ↦ ?_
    have h₁ := fiberGerm_sectionEval_sum (c := c) (hc := hc) W hx fun k : Fin b ↦ R.coeff k
    rw [hRsum, hRev, map_zero] at h₁
    have h₀ : D.weierstrassCombination c hc x 0 = 0 := by
      rw [weierstrassCombination]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Pi.zero_apply, map_zero, zero_mul]
    have h₂ := congrFun ((bijective_weierstrassCombination (c := c) (hc := hc) x).1
      (h₀.trans h₁)) k
    exact h₂.symm.trans (map_zero _).symm
  have hR0 : R = 0 := by
    rw [← hRsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hcoeff, map_zero, zero_mul]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hω).mp hR0

/-- **Maps into `Z(ω)`**: let `p : Y → Z(D)` have trivial residue field extensions, and let `τ` be a
global section of `𝒪_Y` with `ω(τ) = 0`. There is a morphism `h : Y → Z(ω)` over `Z(D)` with
`h^* t = τ` (on germs). -/
theorem exists_hom_weierstrassModel {Y : LocallyRingedSpace.{0}} {p : Y ⟶ D.toLocallyRingedSpace}
    (hres : HasTrivialResidueExtensions p) (τ : Y.presheaf.obj (op ⊤))
    (hτ : ∀ W, sectionEval p τ W (D.weierstrassSectionPolynomial c hc W) = 0) :
    ∃ h : Y ⟶ (D.weierstrassModel c hc).toLocallyRingedSpace, h ≫ D.weierstrassHom c hc = p ∧
      ∀ y : Y, (h.stalkMap y).hom ((D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.germ
        ⊤ (h.base y) trivial (D.weierstrassPower c hc 1)) = Y.presheaf.germ ⊤ y trivial τ := by
  let evS (W) := sectionEval (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W
  let evY (W) := sectionEval p τ W
  have hker (W) : RingHom.ker (evS W) ≤ RingHom.ker (evY W) := by
    intro P hP
    obtain ⟨Q, rfl⟩ := weierstrassSectionPolynomial_dvd W (RingHom.mem_ker.mp hP)
    rw [RingHom.mem_ker, map_mul]
    rw [hτ W, zero_mul]
  let ρ (W) := (evS W).liftOfSurjective (surjective_sectionEval W) ⟨evY W, hker W⟩
  have hρ (W) (P) : ρ W (evS W P) = evY W P :=
    RingHom.liftOfRightInverse_comp_apply (evS W) _ _ ⟨evY W, hker W⟩ P
  obtain ⟨h, hh, hs⟩ := exists_hom_of_pushforward (q₁ := p) (q₂ := D.weierstrassHom c hc) ρ
    (fun W W' j s ↦ by
      obtain ⟨P, rfl⟩ := surjective_sectionEval (c := c) (hc := hc) W s
      have h₁ := sectionEval_map (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) j P
      have h₂ := sectionEval_map p τ j P
      refine (congrArg (ρ W') h₁.symm).trans ((hρ W' _).trans (h₂.trans ?_))
      exact congrArg _ (hρ W P).symm)
    isClosedMap_weierstrassProjection finite_weierstrassProjection_fiber hres (fun W a ↦ by
      have h₁ := sectionEval_C (D.weierstrassHom c hc) (D.weierstrassPower c hc 1) W a
      exact (congrArg (ρ W) h₁.symm).trans ((hρ W _).trans (sectionEval_C p τ W a)))
  refine ⟨h, hh, fun y ↦ ?_⟩
  have h₁ := hs ⊤ (evS ⊤ Polynomial.X) y trivial trivial
  rw [hρ] at h₁
  have h₂ : evY ⊤ Polynomial.X = Y.presheaf.map (homOfLE (le_top :
      (Opens.map p.base).obj ⊤ ≤ ⊤)).op τ := sectionEval_X p τ ⊤
  have h₃ : evS ⊤ Polynomial.X = (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf.map
      (homOfLE (le_top : (Opens.map (D.weierstrassHom c hc).base).obj ⊤ ≤ ⊤)).op
        (D.weierstrassPower c hc 1) := sectionEval_X _ _ ⊤
  rw [h₂, h₃] at h₁
  refine Eq.trans ?_ (h₁.symm.trans ?_)
  · have hy : h.base y ∈ (Opens.map (D.weierstrassHom c hc).base).obj ⊤ := trivial
    exact congrArg (h.stalkMap y).hom (TopCat.Presheaf.germ_res_apply
      (D.weierstrassModel c hc).toLocallyRingedSpace.presheaf (homOfLE le_top) (h.base y) hy
      (D.weierstrassPower c hc 1)).symm
  · have hy : y ∈ (Opens.map p.base).obj ⊤ := trivial
    exact TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE le_top) y hy τ

end Hom

end LocalModelData

end AnalyticGeometry
