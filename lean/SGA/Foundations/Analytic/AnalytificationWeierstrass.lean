/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassFiberAlgebra
import SGA.Foundations.Analytic.WeierstrassTower
import SGA.Foundations.Analytic.LocalModelCoordinates
import SGA.Foundations.Analytic.FiberPushout
import SGA.Foundations.Analytic.Presentation

/-!
# The analytification of `A[t]/(ω, h)` with `ω` monic

Let `A = 𝕜[x₁, …, xₙ]/(g)` and `B = A[t]/(ω, h₁, …, h_r)` with `ω = tᵇ + ∑ a_i tⁱ` monic, presented
as `𝕜[t, x₁, …, xₙ]/(ω, g, h)` (`WeierstrassPresentation.equations`; the variable `t` is `X 0`).
The analytification of `Spec B → Spec A` is the projection of the closed subspace `Z(ω, h)` of
the Weierstrass model `Z(ω)` over `Z(g)` (`WeierstrassPresentation.analytificationMap_eq`, through
the change of coordinates `𝕜^{Fin (n+1)} ≅ 𝕜^{Option (Fin n)}`, `WeierstrassPresentation.iso`).
Hence, for every `x ∈ Spec(A)^an`, the fibre over `x` is finite and
`𝒪_{A^an,x} ⊗_A B ≅ ∏_{y ↦ x} 𝒪_{B^an,y}`
(`WeierstrassPresentation.isFiberPushout`, `𝕜` algebraically closed): this is
`LocalModelData.surjective_subspaceFiberEval` and
`LocalModelData.mem_span_of_subspaceFiberEval_eq_zero`, since
`𝒪_{A^an,x} ⊗_A B = 𝒪_{A^an,x}[t]/(ω, h)`.

This is the one-generator case of the comparison `(f_* 𝒪_{X'})^an ≅ f^an_* 𝒪_{X'^an}` for finite
`f : X' → X` (SGA 1 XII.4, used in XII.4.6).
-/

noncomputable section

open CategoryTheory Opposite Polynomial AlgebraicGeometry TensorProduct

namespace AnalyticGeometry

namespace WeierstrassPresentation

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n k : ℕ}
  (g : Fin k → MvPolynomial (Fin n) 𝕜) {b : ℕ} (a : Fin b → MvPolynomial (Fin n) 𝕜) {r : ℕ}
  (h : Fin r → MvPolynomial (Fin (n + 1)) 𝕜)

/-! ### The presentation -/

/-- The monic polynomial `ω = tᵇ + ∑_{i<b} a_i tⁱ` in `𝕜[t, x₁, …, xₙ]` (`t = X 0`,
`xᵢ = X i.succ`). -/
def omega : MvPolynomial (Fin (n + 1)) 𝕜 :=
  MvPolynomial.X 0 ^ b + ∑ i, MvPolynomial.rename Fin.succ (a i) * MvPolynomial.X 0 ^ (i : ℕ)

/-- The equations `ω, g₁, …, g_k, h₁, …, h_r` of `B = A[t]/(ω, h)`, `A = 𝕜[x]/(g)`. -/
def equations : Fin (k + 1 + r) → MvPolynomial (Fin (n + 1)) 𝕜 :=
  Fin.append (Fin.cons (omega a) fun i ↦ MvPolynomial.rename Fin.succ (g i)) h

omit [CompleteSpace 𝕜] in
lemma span_le_comap :
    Ideal.span (Set.range g) ≤ (Ideal.span (Set.range (equations g a h))).comap
      (MvPolynomial.rename Fin.succ) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨Fin.castAdd r i.succ, by simp [equations]⟩

/-- The algebra homomorphism `A = 𝕜[x]/(g) → B = 𝕜[t, x]/(ω, g, h)`. -/
def algHom : PresentedAlgebra g →ₐ[𝕜] PresentedAlgebra (equations g a h) :=
  Ideal.quotientMapₐ _ (MvPolynomial.rename Fin.succ) (span_le_comap g a h)

omit [CompleteSpace 𝕜] in
@[simp] lemma algHom_mk (p : MvPolynomial (Fin n) 𝕜) :
    algHom g a h (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.rename Fin.succ p) :=
  rfl

/-! ### The Weierstrass model -/

/-- The coordinates `𝕜^{Fin (n+1)} ≅ 𝕜^{Option (Fin n)}`: `t = X 0` is the last coordinate. -/
abbrev ε (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) := _root_.finSuccEquiv n

/-- The coefficients of `ω` as functions on `𝕜ⁿ`. -/
def coeffFun (i : Fin b) : (Fin n → 𝕜) → 𝕜 := fun z ↦ MvPolynomial.eval z (a i)

omit [CompleteSpace 𝕜] in
lemma analyticAt_coeffFun (i : Fin b) : ∀ z ∈ (polynomialModel g).U,
    AnalyticAt 𝕜 (coeffFun a i) z :=
  fun z _ ↦ analyticAt_eval_mvPolynomial _ z

/-- The extra equations as functions on `𝕜^{Option (Fin n)}`. -/
def extraFun (j : Fin r) : (Option (Fin n) → 𝕜) → 𝕜 := fun y ↦ MvPolynomial.eval (y ∘ ε n) (h j)

omit [CompleteSpace 𝕜] in
lemma analyticAt_extraFun (j : Fin r) (y : Option (Fin n) → 𝕜) :
    AnalyticAt 𝕜 (extraFun h j) y :=
  AnalyticAt.comp (g := fun z : Fin (n + 1) → 𝕜 ↦ MvPolynomial.eval z (h j))
    (f := fun y : Option (Fin n) → 𝕜 ↦ (y ∘ ε n : Fin (n + 1) → 𝕜))
    (analyticAt_eval_mvPolynomial (h j) _) (LocalModelData.analyticAt_reindexCoordinates (ε n) y)

/-- The closed subspace `Z(ω, h)` of the Weierstrass model `Z(ω)` over `Z(g)`. -/
abbrev model : LocalModelData 𝕜 (Option (Fin n) → 𝕜) :=
  LocalModelData.weierstrassSubspace (polynomialModel g) (coeffFun a) (analyticAt_coeffFun g a)
    (extraFun h) fun j y _ ↦ analyticAt_extraFun h j y

/-- The projection `Z(ω, h) → Z(g)`. -/
abbrev projection : LocalModelData.AnalyticMap (model g a h) (polynomialModel g) :=
  LocalModelData.weierstrassSubspaceProjection _ _ _ _ _

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] in
lemma baseCoordinates_comp (z : Fin (n + 1) → 𝕜) :
    baseCoordinates (z ∘ (ε n).symm) = fun i ↦ z i.succ :=
  funext fun i ↦ congrArg z (finSuccEquiv_symm_some i)

omit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] in
lemma comp_symm_none (z : Fin (n + 1) → 𝕜) : (z ∘ (ε n).symm) none = z 0 :=
  congrArg z finSuccEquiv_symm_none

omit [CompleteSpace 𝕜] in
lemma eval_omega (z : Fin (n + 1) → 𝕜) :
    MvPolynomial.eval z (omega a) = weierstrassFun (coeffFun a) (z ∘ (ε n).symm) := by
  rw [weierstrassFun, baseCoordinates_comp, comp_symm_none]
  simp [omega, coeffFun, MvPolynomial.eval_rename, Function.comp_def]

omit [CompleteSpace 𝕜] in
lemma model_f (i : Fin (k + 1 + r)) (z : Fin (n + 1) → 𝕜) :
    (model g a h).f i (z ∘ (ε n).symm) = MvPolynomial.eval z (equations g a h i) := by
  change Fin.append (m := k + 1) (n := r) (α := (Option (Fin n) → 𝕜) → 𝕜)
    (Fin.cons (n := k) (α := fun _ ↦ (Option (Fin n) → 𝕜) → 𝕜) (weierstrassFun (coeffFun a))
      fun i y ↦ MvPolynomial.eval (baseCoordinates y) (g i)) (extraFun h) i (z ∘ (ε n).symm) = _
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, equations, Fin.append_left]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Fin.cons_zero, Fin.cons_zero, eval_omega]
    · rw [Fin.cons_succ, Fin.cons_succ, baseCoordinates_comp, MvPolynomial.eval_rename]
      rfl
  · rw [Fin.append_right, equations, Fin.append_right, extraFun,
      show (z ∘ (ε n).symm) ∘ ε n = z from funext fun i ↦ by simp]

/-- The change of coordinates `Z(ω, g, h) ⊆ 𝕜^{Fin (n+1)} → Z(ω, h) ⊆ 𝕜^{Option (Fin n)}`. -/
def toModel : LocalModelData.AnalyticMap (polynomialModel (equations g a h)) (model g a h) :=
  LocalModelData.AnalyticMap.ofEquations (fun z ↦ z ∘ (ε n).symm)
    (fun y _ ↦ LocalModelData.analyticAt_reindexCoordinates (ε n).symm y) (fun _ _ ↦ trivial)
    _root_.id fun i z ↦ model_f g a h i z

/-- The change of coordinates `Z(ω, h) → Z(ω, g, h)`. -/
def ofModel : LocalModelData.AnalyticMap (model g a h) (polynomialModel (equations g a h)) :=
  LocalModelData.AnalyticMap.ofEquations (fun y ↦ y ∘ ε n)
    (fun y _ ↦ LocalModelData.analyticAt_reindexCoordinates (ε n) y) (fun _ _ ↦ trivial)
    _root_.id fun i y ↦ by
      have := model_f g a h i (y ∘ ε n)
      rw [show (y ∘ ε n) ∘ (ε n).symm = y from funext fun o ↦ by simp] at this
      exact this.symm

/-- `Spec(B)^an ≅ Z(ω, h)`. -/
def iso : analytification (equations g a h) ≅ (model g a h).toLocallyRingedSpace :=
  LocalModelData.isoOfInverse (toModel g a h) (ofModel g a h)
    (fun y ↦ funext fun o ↦ by simp [toModel, ofModel, LocalModelData.AnalyticMap.ofEquations])
    fun z ↦ funext fun i ↦ by simp [toModel, ofModel, LocalModelData.AnalyticMap.ofEquations]

/-- The analytification of `A → B` is the projection `Z(ω, h) → Z(g)`, in the coordinates of
`iso`. -/
theorem analytificationMap_eq :
    analytificationMap g (equations g a h) (algHom g a h) =
      (iso g a h).hom ≫ (projection g a h).toHom := by
  have hPg (i : Fin k) : MvPolynomial.aeval (fun j : Fin n ↦ (MvPolynomial.X j.succ :
      MvPolynomial (Fin (n + 1)) 𝕜)) (g i) ∈ Ideal.span (Set.range (equations g a h)) := by
    have : MvPolynomial.aeval (fun j : Fin n ↦ (MvPolynomial.X j.succ :
        MvPolynomial (Fin (n + 1)) 𝕜)) (g i) = MvPolynomial.rename Fin.succ (g i) :=
      congrArg (fun φ : MvPolynomial (Fin n) 𝕜 →ₐ[𝕜] MvPolynomial (Fin (n + 1)) 𝕜 ↦ φ (g i))
        (MvPolynomial.algHom_ext fun j ↦ by simp)
    rw [this]
    exact span_le_comap g a h (Ideal.subset_span ⟨i, rfl⟩)
  rw [← polyAnalyticMap_toHom_eq (algHom g a h) _ (fun i ↦ by simp) hPg, iso,
    LocalModelData.isoOfInverse_hom, ← LocalModelData.AnalyticMap.toHom_comp]
  congr 1
  refine LocalModelData.AnalyticMap.ext_toFun (funext fun z ↦ funext fun i ↦ ?_)
  simp [polyAnalyticMap, toModel, LocalModelData.AnalyticMap.comp, projection,
    LocalModelData.weierstrassSubspaceProjection, baseCoordinates,
    LocalModelData.AnalyticMap.ofEquations]

/-! ### Germs of polynomials at the points over `x` -/

omit [CompleteSpace 𝕜] in
lemma analyticAt_evalComp (p : MvPolynomial (Fin (n + 1)) 𝕜) (y : Option (Fin n) → 𝕜) :
    AnalyticAt 𝕜 (fun w : Option (Fin n) → 𝕜 ↦ MvPolynomial.eval (w ∘ ε n) p) y :=
  AnalyticAt.comp (g := fun z : Fin (n + 1) → 𝕜 ↦ MvPolynomial.eval z p)
    (f := fun y : Option (Fin n) → 𝕜 ↦ (y ∘ ε n : Fin (n + 1) → 𝕜))
    (analyticAt_eval_mvPolynomial p _) (LocalModelData.analyticAt_reindexCoordinates (ε n) y)

lemma classOf_eq_of_eq {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {D' : LocalModelData 𝕜 E} {y : D'.zeroSet} {f f' : E → 𝕜} (e : f = f')
    (hf : AnalyticAt 𝕜 f y) (hf' : AnalyticAt 𝕜 f' y) :
    D'.classOf y f hf = D'.classOf y f' hf' := by
  subst e
  rfl

variable (x : (polynomialModel g).zeroSet)

/-- `A → 𝒪_{Z(g),x}`, `p ↦ [p]_x`. -/
def fiberAlgebraMap : PresentedAlgebra g →+* (polynomialModel g).Fiber x :=
  ((polynomialModel g).evalAt x ⟨⊤, trivial⟩).hom.comp (algebraToSections g)

lemma fiberAlgebraMap_mk (p : MvPolynomial (Fin n) 𝕜) :
    fiberAlgebraMap g x (Ideal.Quotient.mk _ p) = (polynomialModel g).classOf x
      (fun z ↦ MvPolynomial.eval z p) (analyticAt_eval_mvPolynomial p _) :=
  rfl

/-- Polynomials in `t` over `𝒪_{Z(g),x}` from polynomials in `t, x₁, …, xₙ`. -/
def polyMap : MvPolynomial (Fin (n + 1)) 𝕜 →+* ((polynomialModel g).Fiber x)[X] :=
  MvPolynomial.eval₂Hom (C.comp ((fiberAlgebraMap g x).comp
      ((Ideal.Quotient.mk _).comp MvPolynomial.C)))
    (Fin.cons X fun i ↦ C (fiberAlgebraMap g x (Ideal.Quotient.mk _ (MvPolynomial.X i))))

lemma polyMap_rename (p : MvPolynomial (Fin n) 𝕜) :
    polyMap g x (MvPolynomial.rename Fin.succ p) =
      C (fiberAlgebraMap g x (Ideal.Quotient.mk _ p)) := by
  have : (polyMap g x).comp (MvPolynomial.rename Fin.succ).toRingHom =
      C.comp ((fiberAlgebraMap g x).comp (Ideal.Quotient.mk _)) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp [polyMap]
    · simp [polyMap]
  exact congr($this p)

lemma polyMap_X_zero : polyMap g x (MvPolynomial.X 0) = X := by
  simp [polyMap]

lemma polyMap_omega :
    polyMap g x (omega a) = LocalModelData.fiberWeierstrassPolynomial (coeffFun a)
      (analyticAt_coeffFun g a) x := by
  simp only [omega, map_add, map_pow, map_sum, map_mul, polyMap_rename, polyMap_X_zero,
    LocalModelData.fiberWeierstrassPolynomial, germPolynomial, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C]
  rfl

/-- The germ at a point of the Weierstrass model of a polynomial in `t, x₁, …, xₙ`. -/
lemma modelFiberEval_polyMap (t) (p : MvPolynomial (Fin (n + 1)) 𝕜) :
    LocalModelData.modelFiberEval (c := coeffFun a) (hc := analyticAt_coeffFun g a) x t
      (polyMap g x p) =
    ((polynomialModel g).weierstrassModel (coeffFun a) (analyticAt_coeffFun g a)).classOf
      (LocalModelData.rootPoint x t) (fun w ↦ MvPolynomial.eval (w ∘ ε n) p)
      (analyticAt_evalComp p _) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [polyMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      LocalModelData.modelFiberEval_C, fiberAlgebraMap_mk]
    exact (LocalModelData.AnalyticMap.fiberMap_classOf _ _ _ _).trans
      (classOf_eq_of_eq (funext fun w ↦ by simp) _ _)
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← LocalModelData.classOf_add]
    exact classOf_eq_of_eq (funext fun w ↦ by simp) _ _
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    have hXi : LocalModelData.modelFiberEval (c := coeffFun a) (hc := analyticAt_coeffFun g a)
        x t (polyMap g x (MvPolynomial.X i)) =
        ((polynomialModel g).weierstrassModel (coeffFun a) (analyticAt_coeffFun g a)).classOf
          (LocalModelData.rootPoint x t) (fun w ↦ MvPolynomial.eval (w ∘ ε n) (MvPolynomial.X i))
          (analyticAt_evalComp _ _) := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [polyMap_X_zero, LocalModelData.modelFiberEval_X]
        exact classOf_eq_of_eq (funext fun w ↦ by simp) _ _
      · simp only [polyMap, MvPolynomial.eval₂Hom_X', Fin.cons_succ,
          LocalModelData.modelFiberEval_C, fiberAlgebraMap_mk]
        exact (LocalModelData.AnalyticMap.fiberMap_classOf _ _ _ _).trans
          (classOf_eq_of_eq (funext fun w ↦ by
            simp [LocalModelData.weierstrassProjection, baseCoordinates]) _ _)
    rw [hXi, ← LocalModelData.classOf_mul]
    exact classOf_eq_of_eq (funext fun w ↦ by simp) _ _

/-! ### The fibre over `x` -/

/-- `B → Γ(Z(ω, h), 𝒪)`: polynomials in `t, x₁, …, xₙ` as sections of `Z(ω, h)`. -/
def sectionsHom : CommRingCat.of (PresentedAlgebra (equations g a h)) ⟶
    (model g a h).toLocallyRingedSpace.presheaf.obj (op ⊤) :=
  CommRingCat.ofHom (algebraToSections (equations g a h)) ≫ (iso g a h).inv.c.app (op ⊤)

lemma sectionsHom_apply (p : MvPolynomial (Fin (n + 1)) 𝕜) (y : (model g a h).zeroSet) :
    (sectionsHom g a h (Ideal.Quotient.mk _ p)).1 ⟨y, trivial⟩ =
      (model g a h).classOf y (fun w ↦ MvPolynomial.eval (w ∘ ε n) p) (analyticAt_evalComp p _) :=
  LocalModelData.AnalyticMap.fiberMap_classOf _ _ _ _

/-- The points of `Z(ω, h)` over `x`. -/
abbrev Roots : Type := LocalModelData.subspaceRoots (coeffFun a) (analyticAt_coeffFun g a)
  (extraFun h) x

/-- The point `(x, t)` of `Z(ω, h)`. -/
abbrev rootPt (t : Roots g a h x) : (model g a h).zeroSet :=
  LocalModelData.subspaceRootPoint x t

/-- `B → ∏_{(x,t)} 𝒪_{Z(ω,h),(x,t)}`. -/
def fiberRight : PresentedAlgebra (equations g a h) →+*
    ∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t) :=
  RingHom.pi fun t ↦ ((model g a h).evalAt (rootPt g a h x t) ⟨⊤, trivial⟩).hom.comp
    (sectionsHom g a h).hom

/-- `𝒪_{Z(g),x} → ∏_{(x,t)} 𝒪_{Z(ω,h),(x,t)}`. -/
def fiberBottom : (polynomialModel g).Fiber x →+*
    ∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t) :=
  RingHom.pi fun t ↦ (projection g a h).fiberMap (rootPt g a h x t)

lemma fiberRight_mk (p : MvPolynomial (Fin (n + 1)) 𝕜) (t : Roots g a h x) :
    fiberRight g a h x (Ideal.Quotient.mk _ p) t =
      (model g a h).classOf (rootPt g a h x t) (fun w ↦ MvPolynomial.eval (w ∘ ε n) p)
        (analyticAt_evalComp p _) :=
  sectionsHom_apply g a h p _

lemma fiberBottom_comp_fiberAlgebraMap :
    (fiberBottom g a h x).comp (fiberAlgebraMap g x) =
      (fiberRight g a h x).comp (algHom g a h).toRingHom := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun p ↦ funext fun t ↦ ?_)
  change (projection g a h).fiberMap (rootPt g a h x t)
      (fiberAlgebraMap g x (Ideal.Quotient.mk _ p)) =
    fiberRight g a h x (algHom g a h (Ideal.Quotient.mk _ p)) t
  rw [algHom_mk, fiberRight_mk, fiberAlgebraMap_mk]
  refine (LocalModelData.AnalyticMap.fiberMap_classOf _ _ _ _).trans
    (classOf_eq_of_eq (funext fun w ↦ ?_) _ _)
  simp [LocalModelData.weierstrassSubspaceProjection, MvPolynomial.eval_rename,
    Function.comp_def]
  rfl

/-- The evaluation map `𝒪_{Z(g),x}[t] → ∏_{(x,t)} 𝒪_{Z(ω,h),(x,t)}`. -/
abbrev fiberEvalMap : ((polynomialModel g).Fiber x)[X] →+*
    ∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t) :=
  RingHom.pi fun t ↦ LocalModelData.subspaceFiberEval x t

omit [CompleteSpace 𝕜] in
lemma mk_omega : (Ideal.Quotient.mk (Ideal.span (Set.range (equations g a h))) (omega a)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.castAdd r 0, by simp [equations]⟩)

omit [CompleteSpace 𝕜] in
lemma mk_h (j : Fin r) : (Ideal.Quotient.mk (Ideal.span (Set.range (equations g a h))) (h j)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.natAdd (k + 1) j, by simp [equations]⟩)

/-- **The fibre over `x`**: `𝒪_{Z(g),x} ⊗_A B ≅ ∏_{(x,t) ∈ Z(ω,h)} 𝒪_{Z(ω,h),(x,t)}`. -/
theorem isPushout_fiber [IsAlgClosed 𝕜] :
    IsPushout (CommRingCat.ofHom (algHom g a h).toRingHom)
      (CommRingCat.ofHom (fiberAlgebraMap g x)) (CommRingCat.ofHom (fiberRight g a h x))
      (CommRingCat.ofHom (fiberBottom g a h x)) := by
  let : Algebra (PresentedAlgebra g) (PresentedAlgebra (equations g a h)) :=
    (algHom g a h).toRingHom.toAlgebra
  let : Algebra (PresentedAlgebra g) ((polynomialModel g).Fiber x) :=
    (fiberAlgebraMap g x).toAlgebra
  let : Algebra ((polynomialModel g).Fiber x)
      (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)) :=
    (fiberBottom g a h x).toAlgebra
  let : Algebra (PresentedAlgebra (equations g a h))
      (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)) :=
    (fiberRight g a h x).toAlgebra
  let : Algebra (PresentedAlgebra g)
      (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)) :=
    ((fiberBottom g a h x).comp (fiberAlgebraMap g x)).toAlgebra
  have : IsScalarTower (PresentedAlgebra g) ((polynomialModel g).Fiber x)
      (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (PresentedAlgebra g) (PresentedAlgebra (equations g a h))
      (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)) :=
    .of_algebraMap_eq fun p ↦ congr($(fiberBottom_comp_fiberAlgebraMap g a h x) p)
  refine CommRingCat.isPushout_of_bijective_lift ?_
  set Ψ := Algebra.TensorProduct.lift (Algebra.ofId ((polynomialModel g).Fiber x)
    (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)))
    (IsScalarTower.toAlgHom (PresentedAlgebra g) (PresentedAlgebra (equations g a h))
      (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t))) fun _ _ ↦ .all _ _
  let ρ : ((polynomialModel g).Fiber x)[X] →ₐ[(polynomialModel g).Fiber x]
      (polynomialModel g).Fiber x ⊗[PresentedAlgebra g] PresentedAlgebra (equations g a h) :=
    Polynomial.aeval (1 ⊗ₜ Ideal.Quotient.mk _ (MvPolynomial.X 0))
  have hAB (p : PresentedAlgebra g) :
      (fiberAlgebraMap g x p) ⊗ₜ[PresentedAlgebra g] (1 : PresentedAlgebra (equations g a h)) =
        1 ⊗ₜ algHom g a h p := by
    change algebraMap _ ((polynomialModel g).Fiber x) p ⊗ₜ[PresentedAlgebra g]
      (1 : PresentedAlgebra (equations g a h)) =
        1 ⊗ₜ algebraMap _ (PresentedAlgebra (equations g a h)) p
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  have hρC (u : (polynomialModel g).Fiber x) : ρ (C u) = u ⊗ₜ 1 := by
    simp [ρ]
  have hρX : ρ X = 1 ⊗ₜ Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
    simp [ρ]
  have hρθ (p : MvPolynomial (Fin (n + 1)) 𝕜) :
      ρ (polyMap g x p) = 1 ⊗ₜ Ideal.Quotient.mk _ p := by
    have : (ρ.toRingHom.comp (polyMap g x)) =
        (Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk _)) := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
      · simp only [polyMap, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        rw [hρC, hAB, algHom_mk, MvPolynomial.rename_C]
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [polyMap, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.cons_zero,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
          exact hρX
        · simp only [polyMap, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.cons_succ,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
          rw [hρC, hAB, algHom_mk, MvPolynomial.rename_X]
    exact congr($this p)
  have hρs : Function.Surjective ρ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul u v =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
      refine ⟨C u * polyMap g x p, ?_⟩
      rw [map_mul, hρθ, hρC, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨Q₁, rfl⟩ := h₁
      obtain ⟨Q₂, rfl⟩ := h₂
      exact ⟨Q₁ + Q₂, map_add _ _ _⟩
  have hΨρ (Q : ((polynomialModel g).Fiber x)[X]) : Ψ (ρ Q) = fiberEvalMap g a h x Q := by
    have : (Ψ.toRingHom.comp ρ.toRingHom) = fiberEvalMap g a h x := by
      refine Polynomial.ringHom_ext (fun u ↦ funext fun t ↦ ?_) (funext fun t ↦ ?_)
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, hρC, Ψ,
          Algebra.TensorProduct.lift_tmul, map_one, mul_one, RingHom.pi_apply,
          LocalModelData.subspaceFiberEval_C]
        rfl
      · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, hρX, Ψ,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul, RingHom.pi_apply,
          LocalModelData.subspaceFiberEval_X]
        change fiberRight g a h x (Ideal.Quotient.mk _ (MvPolynomial.X 0)) t = _
        rw [fiberRight_mk]
        exact classOf_eq_of_eq (funext fun w ↦ by simp) _ _
    exact congr($this Q)
  have hker (Q : ((polynomialModel g).Fiber x)[X]) (hQ : fiberEvalMap g a h x Q = 0) :
      ρ Q = 0 := by
    have hmem := LocalModelData.mem_span_of_subspaceFiberEval_eq_zero x
      (fun j ↦ polyMap g x (h j)) (fun j t ↦ (modelFiberEval_polyMap g a x t (h j)).trans rfl)
      fun t ↦ congrFun hQ t
    have hle : Ideal.span {LocalModelData.fiberWeierstrassPolynomial (coeffFun a)
        (analyticAt_coeffFun g a) x} ⊔ Ideal.span (Set.range fun j ↦ polyMap g x (h j)) ≤
        RingHom.ker ρ.toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
          ← polyMap_omega]
        change ρ (polyMap g x (omega a)) = 0
        rw [hρθ, mk_omega, TensorProduct.tmul_zero]
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change ρ (polyMap g x (h j)) = 0
        rw [hρθ, mk_h, TensorProduct.tmul_zero]
    exact hle hmem
  refine ⟨(injective_iff_map_eq_zero Ψ).mpr fun z hz ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨Q, rfl⟩ := hρs z
    exact hker Q ((hΨρ Q).symm.trans hz)
  · obtain ⟨Q, hQ⟩ := LocalModelData.surjective_subspaceFiberEval x v
    exact ⟨ρ Q, (hΨρ Q).trans hQ⟩

/-! ### From the classes `𝒪_{E,x}/(f)` to the stalks -/

/-- The points of `Z(ω, h)` over `x` are the `(x, t)`. -/
def rootsEquiv : Roots g a h x ≃ (projection g a h).toHom.base ⁻¹' {x} :=
  Equiv.ofBijective (fun t ↦ ⟨rootPt g a h x t, rfl⟩) ⟨fun t t' e ↦ by
    have : t.1.1 = t'.1.1 := congrArg (fun y : (projection g a h).toHom.base ⁻¹' {x} ↦
      (y.1 : Option (Fin n) → 𝕜) none) e
    exact Subtype.ext (Subtype.ext this), fun y ↦ by
    obtain ⟨t, ht⟩ := LocalModelData.exists_eq_subspaceRootPoint x y.1 y.2
    exact ⟨t, Subtype.ext ht.symm⟩⟩

lemma rootsEquiv_apply (t : Roots g a h x) : (rootsEquiv g a h x t).1 = rootPt g a h x t :=
  rfl

/-- `∏_{(x,t)} 𝒪_{E,(x,t)}/(f) ≅ ∏_{y ↦ x} 𝒪_{Z(ω,h),y}`. -/
def stalkPiEquiv : (∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t)) ≃+*
    ∀ y : (projection g a h).toHom.base ⁻¹' {x},
      (model g a h).toLocallyRingedSpace.presheaf.stalk y.1 :=
  (RingEquiv.piCongrRight fun t ↦ ((model g a h).stalkIso (rootPt g a h x t)).symm).trans
    (RingEquiv.piCongrLeft (fun y : (projection g a h).toHom.base ⁻¹' {x} ↦
      (model g a h).toLocallyRingedSpace.presheaf.stalk y.1) (rootsEquiv g a h x))

lemma stalkPiEquiv_apply (v : ∀ t : Roots g a h x, (model g a h).Fiber (rootPt g a h x t))
    (t : Roots g a h x) :
    stalkPiEquiv g a h x v (rootsEquiv g a h x t) =
      ((model g a h).stalkIso (rootPt g a h x t)).symm (v t) :=
  Equiv.piCongrLeft_apply_apply (fun y : (projection g a h).toHom.base ⁻¹' {x} ↦
      (model g a h).toLocallyRingedSpace.presheaf.stalk y.1) (rootsEquiv g a h x)
    (fun t ↦ ((model g a h).stalkIso (rootPt g a h x t)).symm (v t)) t

/-- The stalk form of `isPushout_fiber` for the projection `Z(ω, h) → Z(g)`. -/
theorem isFiberPushout_projection [IsAlgClosed 𝕜] :
    LocallyRingedSpace.IsFiberPushout (projection g a h).toHom
      (CommRingCat.ofHom (algHom g a h).toRingHom) (CommRingCat.ofHom (algebraToSections g))
      (sectionsHom g a h) x := by
  refine ⟨LocalModelData.finite_weierstrassSubspaceProjection_fiber x, ?_⟩
  refine (isPushout_fiber g a h x).of_iso (Iso.refl _) (Iso.refl _)
    ((polynomialModel g).stalkIso x).symm.toCommRingCatIso
    (stalkPiEquiv g a h x).toCommRingCatIso (by simp) ?_ ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ((polynomialModel g).stalkIso x).injective ?_)
    change (polynomialModel g).stalkIso x (((polynomialModel g).stalkIso x).symm
      (fiberAlgebraMap g x p)) = (polynomialModel g).stalkToFiber x
        ((polynomialModel g).presheaf.germ ⊤ x trivial (algebraToSections g p))
    rw [RingEquiv.apply_symm_apply]
    exact (LocalModelData.stalkToFiber_germ (polynomialModel g) ⊤ x trivial
      (algebraToSections g p)).symm
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ funext fun y ↦ ?_)
    obtain ⟨t, rfl⟩ := (rootsEquiv g a h x).surjective y
    change stalkPiEquiv g a h x (fiberRight g a h x p) (rootsEquiv g a h x t) =
      (model g a h).presheaf.germ ⊤ (rootPt g a h x t) trivial (sectionsHom g a h p)
    rw [stalkPiEquiv_apply]
    refine ((model g a h).stalkIso (rootPt g a h x t)).injective ?_
    rw [RingEquiv.apply_symm_apply]
    exact (LocalModelData.stalkToFiber_germ (model g a h) ⊤ (rootPt g a h x t) trivial
      (sectionsHom g a h p)).symm
  · refine CommRingCat.hom_ext (RingHom.ext fun u ↦ funext fun y ↦ ?_)
    obtain ⟨t, rfl⟩ := (rootsEquiv g a h x).surjective y
    obtain ⟨W, hx, s, hs⟩ := (polynomialModel g).presheaf.exists_germ_eq
      (((polynomialModel g).stalkIso x).symm u)
    have hu : u = s.1 ⟨x, hx⟩ := by
      rw [← RingEquiv.apply_symm_apply ((polynomialModel g).stalkIso x) u, ← hs]
      exact LocalModelData.stalkToFiber_germ _ _ _ _ _
    change stalkPiEquiv g a h x (fiberBottom g a h x u) (rootsEquiv g a h x t) =
      LocallyRingedSpace.fiberStalkMap (projection g a h).toHom x
        (((polynomialModel g).stalkIso x).symm u) (rootsEquiv g a h x t)
    rw [stalkPiEquiv_apply, ← hs, LocallyRingedSpace.fiberStalkMap_germ]
    refine ((model g a h).stalkIso (rootPt g a h x t)).injective ?_
    rw [RingEquiv.apply_symm_apply]
    refine Eq.trans ?_ (LocalModelData.stalkToFiber_germ _ _ _ _ _).symm
    rw [hu]
    rfl

/-- **The fibres of `Spec(B)^an → Spec(A)^an`** for `A = 𝕜[x]/(g)`, `B = A[t]/(ω, h)`, `ω` monic,
`𝕜` algebraically closed: for every `x ∈ Spec(A)^an` the fibre is finite and
`𝒪_{A^an,x} ⊗_A B ≅ ∏_{y ↦ x} 𝒪_{B^an,y}`. -/
theorem isFiberPushout [IsAlgClosed 𝕜] (x : analytification g) :
    LocallyRingedSpace.IsFiberPushout (analytificationMap g (equations g a h) (algHom g a h))
      (CommRingCat.ofHom (algHom g a h).toRingHom) (CommRingCat.ofHom (algebraToSections g))
      (CommRingCat.ofHom (algebraToSections (equations g a h))) x := by
  rw [analytificationMap_eq]
  have hΓ : (iso g a h).inv.c.app (op ⊤) ≫ (iso g a h).hom.c.app (op ⊤) = 𝟙 _ := by
    change LocallyRingedSpace.Γ.map (iso g a h).inv.op ≫
      LocallyRingedSpace.Γ.map (iso g a h).hom.op = 𝟙 _
    rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id]
    exact LocallyRingedSpace.Γ.map_id _
  have h₂ (y : (projection g a h).toHom.base ⁻¹' {x}) :
      LocallyRingedSpace.IsFiberPushout (iso g a h).hom (𝟙 _) (sectionsHom g a h)
        (CommRingCat.ofHom (algebraToSections (equations g a h))) y.1 :=
    LocallyRingedSpace.isFiberPushout_of_iso (iso g a h) (𝟙 _) _ _
      ((Category.id_comp _).trans
        (((congrArg (CommRingCat.ofHom (algebraToSections (equations g a h)) ≫ ·) hΓ).trans
          (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm)) _
  have := (isFiberPushout_projection g a h x).comp h₂
  rwa [Category.comp_id] at this

end WeierstrassPresentation

end AnalyticGeometry
