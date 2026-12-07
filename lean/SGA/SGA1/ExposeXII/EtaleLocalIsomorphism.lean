/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.LocalIsomorphism
import SGA.Foundations.Analytic.LocalModelSections
import SGA.Foundations.CommAlg.StandardEtaleHensel
import SGA.SGA1.ExposeXII.HenselianQuotient
import SGA.SGA1.ExposeXII.MorphismComparisonGlobal
import SGA.SGA1.ExposeXII.MorphismComparisonPoints

/-!
# SGA 1, Exposé XII, 3.1 (iii): `f` étale ⇒ `f^an` is a local isomorphism

For an étale homomorphism `e : A → B` of finitely presented `ℂ`-algebras, the morphism
`e^an : Spec(B)^an → Spec(A)^an` induces isomorphisms on all stalks
(`isIso_stalkMap_affineAnalytificationMap_of_etale`); for an étale morphism `f : X → Y` of
separated `ℂ`-schemes locally of finite type, `f^an : X^an → Y^an` is a local isomorphism
(`AnalyticGluing.isLocalIsomorphism_analyticMap_of_etale`), and conversely
(`AnalyticGluing.etale_iff_isLocalIsomorphism_analyticMap`). This is XII.3.1 (iii) with "`f^an`
étale" in SGA's sense of analytic spaces (a local isomorphism).

The proof is an analytic inverse function theorem, through Hensel's lemma for the local rings of
analytic spaces. Let `x ∈ Spec(B)^an` lie over `y ∈ Spec(A)^an`. Near `x`, `B` is standard étale
over `A`: `B_h ≅ A[t, g(t)⁻¹]/(p(t))` (`Algebra.IsEtaleAt.exists_isStandardEtale`). The local ring
`𝒪_y` of `Spec(A)^an` is henselian, so `p` has a root `τ ∈ 𝒪_y` with value `t(x)`; `τ` is the class
of an analytic function `G`, and on a small open `W = Z ∩ U'` around `y` (itself a local model,
`LocalModelData.restrictU`) the relations `p(G) = 0`, `g(G)` invertible hold. This gives
`φ : B → Γ(W, 𝒪)` over `A`, hence, by the universal property of `Spec(B)^an`
(`existsUnique_comp_affineToSpec`), a section `σ : W → Spec(B)^an` of `e^an` over `W`
(uniqueness for `Spec(A)^an`) with `σ(y) = x`. On stalks, `σ^♯ ∘ (e^an)^♯ = id`; since `e^an` is
unramified (XII.3.1 (ii), `etale_iff_forall`) and `𝒪_x` is noetherian, Nakayama shows that
`(e^an)^♯` is bijective (`RingHom.bijective_of_bijective_comp_of_map_maximalIdeal`). Together with
XII.3.3 a) (`f^an` is a local homeomorphism) this gives the local isomorphism
(`AnalyticGeometry.isLocalIsomorphism_of_isLocalHomeomorph`).
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AnalyticGeometry TopologicalSpace Topology
  IsLocalRing Polynomial

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

open LocalModelData


/-! ### The canonical sections and points -/

section Canonical

variable {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.FinitePresentation ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra.FinitePresentation ℂ B]

variable (A) in
/-- The canonical homomorphism `A → Γ(Spec(A)^an, 𝒪)`, sending `a` to the analytic function it
defines. -/
def canonicalSections :
    A →+* LocallyRingedSpace.Γ.obj (op (affineAnalytification ℂ A)) :=
  (algebraToSections (presentationPolys ℂ A)).comp
    (presentationEquiv ℂ A).symm.toRingEquiv.toRingHom

variable (A) in
lemma affineToSpec_eq_toΓSpec_comp : affineToSpec ℂ A =
    (affineAnalytification ℂ A).toΓSpec ≫
      Spec.locallyRingedSpaceMap (CommRingCat.ofHom (canonicalSections A)) := by
  rw [affineToSpec, toSpec, Category.assoc]
  exact congrArg _ (Spec.locallyRingedSpaceMap_comp _ _).symm

/-- The class at `z` of the section defined by `a ∈ A` is the class of any polynomial
representing `a`. -/
lemma canonicalSections_apply_fiber (a : A) (z : (polynomialModel (presentationPolys ℂ A)).zeroSet)
    {p : MvPolynomial (Fin (presentationVars ℂ A)) ℂ}
    (hp : Ideal.Quotient.mk _ p = (presentationEquiv ℂ A).symm a) :
    (canonicalSections A a).1 ⟨z, trivial⟩ =
      (polynomialModel (presentationPolys ℂ A)).polyClassHom z p := by
  change (algebraToSections _ ((presentationEquiv ℂ A).symm a)).1 ⟨z, trivial⟩ = _
  rw [← hp, algebraToSections_mk]
  exact (polyClassHom_apply z p).symm

/-- The value at `z` of the section defined by `a ∈ A` is `a(z)`. -/
lemma evalFiber_canonicalSections (a : A)
    (z : (polynomialModel (presentationPolys ℂ A)).zeroSet) :
    (polynomialModel (presentationPolys ℂ A)).evalFiber z ((canonicalSections A a).1 ⟨z, trivial⟩) =
      evalPoint z ((presentationEquiv ℂ A).symm a) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((presentationEquiv ℂ A).symm a)
  rw [canonicalSections_apply_fiber a z hp, polyClassHom_apply, evalFiber_classOf, ← hp,
    evalPoint_mk]

/-- On points, `e^an` is `e` on `ℂ`-points: `a(e^an(x)) = e(a)(x)`. -/
lemma evalPoint_base_affineAnalytificationMap (e : A →ₐ[ℂ] B)
    (x : (polynomialModel (presentationPolys ℂ B)).zeroSet) (a : A) :
    evalPoint ((affineAnalytificationMap e).base x) ((presentationEquiv ℂ A).symm a) =
      evalPoint x ((presentationEquiv ℂ B).symm (e a)) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((presentationEquiv ℂ A).symm a)
  have h₁ : (presentationEquiv ℂ B).symm (e a) = presentedHom e (Ideal.Quotient.mk _ p) := by
    rw [hp]
    simp [presentedHom]
  rw [h₁, ← mk_aeval_liftPoly, ← hp, evalPoint_mk, evalPoint_mk, eval_aeval_mvPolynomial]
  rfl

end Canonical

/-! ### Local sections of `e^an` for `e` étale -/

section Section

variable {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.FinitePresentation ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra.FinitePresentation ℂ B]

/-- **Local sections of `e^an` for `e` étale** (the analytic inverse function theorem behind
XII.3.1 (iii)): for an étale `e : A → B` and `x ∈ Spec(B)^an`, there are a local model `W`, a
point `w ∈ W`, a morphism `ι : W → Spec(A)^an` inducing an isomorphism on stalks at `w` (the
inclusion of a neighbourhood of `e^an(x)`) and `σ : W → Spec(B)^an` with `σ ≫ e^an = ι` and
`σ(w) = x`. -/
theorem exists_section_of_etale (e : A →ₐ[ℂ] B) (he : e.toRingHom.Etale)
    (x : affineAnalytification ℂ B) :
    ∃ (k : ℕ) (D' : LocalModelData ℂ (Fin k → ℂ)) (w : D'.zeroSet)
      (ι : D'.toLocallyRingedSpace ⟶ affineAnalytification ℂ A)
      (σ : D'.toLocallyRingedSpace ⟶ affineAnalytification ℂ B),
      IsIso (ι.stalkMap w) ∧ σ ≫ affineAnalytificationMap e = ι ∧ σ.base w = x := by
  classical
  set DA := polynomialModel (presentationPolys ℂ A)
  set pA := presentationEquiv ℂ A
  set pB := presentationEquiv ℂ B
  set π := affineAnalytificationMap e
  let x' : (polynomialModel (presentationPolys ℂ B)).zeroSet := x
  let y : DA.zeroSet := π.base x
  -- the `ℂ`-point `χ` of `B` defined by `x`
  let χ : B →+* ℂ := (evalPoint x').comp pB.symm.toRingEquiv.toRingHom
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have : Algebra.Etale A B := he
  have hχe (a : A) : χ (algebraMap A B a) = evalPoint y (pA.symm a) :=
    (evalPoint_base_affineAnalytificationMap e x' a).symm
  -- `B` is standard étale over `A` near `x`
  let Q := RingHom.ker χ
  have : Q.IsPrime := RingHom.ker_isPrime χ
  have : Algebra.IsEtaleAt A Q := by
    have h := (Algebra.etaleLocus_eq_univ_iff (R := A) (A := B)).mpr inferInstance
    have : (⟨Q, ‹_›⟩ : PrimeSpectrum B) ∈ Algebra.etaleLocus A B := h ▸ Set.mem_univ _
    exact this
  obtain ⟨h, hhQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  let Bh := Localization.Away h
  let P : StandardEtalePresentation A Bh := hstd.nonempty_standardEtalePresentation.some
  have hχh : IsUnit (χ h) := isUnit_iff_ne_zero.mpr fun h0 ↦ hhQ (RingHom.mem_ker.mpr h0)
  let χh : Bh →+* ℂ := IsLocalization.Away.lift h hχh
  have hχh_alg (b : B) : χh (algebraMap B Bh b) = χ b := IsLocalization.Away.lift_eq h hχh b
  -- Hensel's lemma in `𝒪_y`
  have : HenselianLocalRing (DA.Fiber y) :=
    henselianLocalRing_of_surjective (DA.stalkIso y).toRingHom (DA.stalkIso y).surjective
  let cy : A →+* DA.Fiber y := (DA.sectionFiber ⊤ y trivial).comp (canonicalSections A)
  have hev : RingHom.ker (DA.evalFiber y) = maximalIdeal (DA.Fiber y) := by
    ext t
    rw [RingHom.mem_ker, mem_maximalIdeal_fiber_iff]
  have hcomp : χh.comp (algebraMap A Bh) = (DA.evalFiber y).comp cy := by
    ext a
    simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply A B Bh, hχh_alg, hχe]
    exact (evalFiber_canonicalSections a y).symm
  obtain ⟨τ, hτ, hτx, hτg⟩ := P.exists_root cy (DA.evalFiber y) hev χh hcomp
    (a₀ := DA.constFiber y (χh P.x)) (by rw [constFiber_apply, evalFiber_classOf])
  obtain ⟨G, hG, hGτ⟩ := DA.classOf_surjective y τ
  -- level 1: the open subspace `D₁` of `Spec(A)^an` where `G` is analytic, and the section `G`
  let U₁ : Set (Fin (presentationVars ℂ A) → ℂ) := {w | AnalyticAt ℂ G w}
  have hU₁ : IsOpen U₁ := isOpen_analyticAt ℂ G
  let D₁ := DA.restrictU U₁ hU₁
  let ι₁ := (inclusionMap DA U₁ hU₁).toHom
  let y₁ : D₁.zeroSet := ⟨y, mem_zeroSet_restrictU.mpr ⟨y.2, hG⟩⟩
  let ρ₁ : A →+* D₁.presheaf.obj (op ⊤) :=
    (LocallyRingedSpace.Γ.map ι₁.op).hom.comp (canonicalSections A)
  have hρ₁ (a : A) (z : D₁.zeroSet) : (ρ₁ a).1 ⟨z, trivial⟩ =
      (canonicalSections A a).1 ⟨(inclusionMap DA U₁ hU₁).pointMap z, trivial⟩ :=
    inclusionMap_c_app_apply DA hU₁ ⊤ _ z trivial
  let s₁ : D₁.presheaf.obj (op ⊤) := D₁.globalSection G fun w hw ↦ hw.2
  let F₁ := P.f.eval₂ ρ₁ s₁
  let G₁ := P.g.eval₂ ρ₁ s₁
  have hfib (p : A[X]) : D₁.sectionFiber ⊤ y₁ trivial (p.eval₂ ρ₁ s₁) = (p.map cy).eval τ := by
    rw [hom_eval₂, eval_map]
    have h₁ : (D₁.sectionFiber ⊤ y₁ trivial).comp ρ₁ = cy := by
      ext a
      exact hρ₁ a y₁
    have h₂ : D₁.sectionFiber ⊤ y₁ trivial s₁ = τ := hGτ
    rw [h₁, h₂]
    rfl
  have hF₁ : F₁.1 ⟨y₁, trivial⟩ = 0 := (hfib P.f).trans hτ
  have hG₁ : D₁.evalFiber y₁ (G₁.1 ⟨y₁, trivial⟩) ≠ 0 := by
    have : G₁.1 ⟨y₁, trivial⟩ = (P.g.map cy).eval τ := hfib P.g
    rw [this]
    exact (DA.isUnit_fiber_iff _).mp hτg
  -- level 2: the open subspace `D'` of `D₁` where `F₁ = 0` and `G₁` is invertible
  obtain ⟨V₁, hyV₁, hV₁⟩ := D₁.exists_forall_sectionFiber_eq_zero F₁ y₁ hF₁
  obtain ⟨V₂, hyV₂, hV₂⟩ := D₁.exists_forall_evalFiber_ne_zero G₁ y₁ hG₁
  obtain ⟨U₂, hU₂, hU₂V⟩ := D₁.exists_isOpen_preimage_eq (V₁ ⊓ V₂)
  let D' := D₁.restrictU U₂ hU₂
  let ι₂ := (inclusionMap D₁ U₂ hU₂).toHom
  let w : D'.zeroSet := ⟨y₁, mem_zeroSet_restrictU.mpr ⟨y₁.2, (hU₂V y₁).mp ⟨hyV₁, hyV₂⟩⟩⟩
  have hD' (z : D'.zeroSet) : (inclusionMap D₁ U₂ hU₂).pointMap z ∈ V₁ ⊓ V₂ :=
    (hU₂V _).mpr (mem_zeroSet_restrictU.mp z.2).2
  let ρ : A →+* D'.presheaf.obj (op ⊤) := (LocallyRingedSpace.Γ.map ι₂.op).hom.comp ρ₁
  let s : D'.presheaf.obj (op ⊤) := (LocallyRingedSpace.Γ.map ι₂.op).hom s₁
  let _ : Algebra A (D'.presheaf.obj (op ⊤)) := ρ.toAlgebra
  have heval (p : A[X]) : aeval s p = (LocallyRingedSpace.Γ.map ι₂.op).hom (p.eval₂ ρ₁ s₁) :=
    (aeval_def s p).trans (hom_eval₂ p ρ₁ (LocallyRingedSpace.Γ.map ι₂.op).hom s₁).symm
  have hs : P.HasMap s := by
    refine ⟨?_, ?_⟩
    · rw [heval]
      refine ext_sectionFiber fun z hz ↦ ?_
      exact (inclusionMap_c_app_apply D₁ hU₂ ⊤ F₁ z trivial).trans
        ((hV₁ _ (hD' z).1).trans (map_zero (D'.sectionFiber ⊤ z hz)).symm)
    · rw [heval]
      refine isUnit_of_evalFiber_ne_zero _ fun z _ h0 ↦ hV₂ _ (hD' z).2 ?_
      have h := congrArg (D₁.evalFiber ((inclusionMap D₁ U₂ hU₂).pointMap z))
        (inclusionMap_c_app_apply D₁ hU₂ ⊤ G₁ z trivial)
      exact h.symm.trans h0
  -- the homomorphism `φ : B → Γ(D', 𝒪)` over `A`
  let φh : P.Ring →ₐ[A] D'.presheaf.obj (op ⊤) := P.lift s hs
  let φB : B →+* D'.presheaf.obj (op ⊤) :=
    (φh.toRingHom.comp P.equivRing.toRingEquiv.toRingHom).comp (algebraMap B Bh)
  have hφB (a : A) : φB (e a) = ρ a := by
    change φh (P.equivRing (algebraMap B Bh (algebraMap A B a))) = ρ a
    rw [← IsScalarTower.algebraMap_apply A B Bh, AlgEquiv.commutes, AlgHom.commutes]
    rfl
  let ι : D'.toLocallyRingedSpace ⟶ affineAnalytification ℂ A := ι₂ ≫ ι₁
  have hρ (a : A) (z : D'.zeroSet) : (ρ a).1 ⟨z, trivial⟩ = (canonicalSections A a).1
      ⟨(inclusionMap DA U₁ hU₁).pointMap ((inclusionMap D₁ U₂ hU₂).pointMap z), trivial⟩ :=
    (inclusionMap_c_app_apply D₁ hU₂ ⊤ (ρ₁ a) z trivial).trans (hρ₁ a _)
  have hρC : ρ.comp (algebraMap ℂ A) = D'.constSectionHom ⊤ := by
    ext c : 1
    refine ext_sectionFiber fun z _ ↦ ?_
    have hp : Ideal.Quotient.mk (Ideal.span (Set.range (presentationPolys ℂ A)))
        (MvPolynomial.C c) = pA.symm (algebraMap ℂ A c) := by
      rw [AlgEquiv.commutes]
      rfl
    refine (hρ _ z).trans ((canonicalSections_apply_fiber _ _ hp).trans ?_)
    rw [polyClassHom_apply]
    exact DA.classOf_congr _ (Filter.Eventually.of_forall fun _ ↦ MvPolynomial.eval_C _)
  have hφBC : φB.comp (algebraMap ℂ B) = D'.constSectionHom ⊤ := by
    ext c : 1
    rw [RingHom.comp_apply, ← e.commutes c]
    exact (hφB _).trans (congrArg (· c) hρC)
  -- the section `σ`, and `σ ≫ e^an = ι` by the uniqueness in the universal property of
  -- `Spec(A)^an`
  obtain ⟨σ, ⟨hσK, hσ⟩, -⟩ := existsUnique_comp_affineToSpec ℂ B D' φB hφBC
  obtain ⟨f₀, -, huniq⟩ := existsUnique_comp_affineToSpec ℂ A D' ρ hρC
  have hιK : IsKLinear ι :=
    isKLinear_comp (AnalyticMap.isKLinear_toHom _) (AnalyticMap.isKLinear_toHom _)
  have hι : ι ≫ affineToSpec ℂ A = D'.toLocallyRingedSpace.toΓSpec ≫
      Spec.locallyRingedSpaceMap (CommRingCat.ofHom ρ) := by
    have nat : ι ≫ (affineAnalytification ℂ A).toΓSpec =
        D'.toLocallyRingedSpace.toΓSpec ≫
          Spec.locallyRingedSpaceMap (LocallyRingedSpace.Γ.map ι.op) :=
      identityToΓSpec.naturality ι
    have hρι : CommRingCat.ofHom ρ =
        CommRingCat.ofHom (canonicalSections A) ≫ LocallyRingedSpace.Γ.map ι.op := by
      rw [op_comp, Functor.map_comp]
      rfl
    rw [affineToSpec_eq_toΓSpec_comp, ← Category.assoc, nat, Category.assoc]
    exact congrArg _ ((Spec.locallyRingedSpaceMap_comp _ _).symm.trans (congrArg _ hρι.symm))
  have hσπK : IsKLinear (σ ≫ affineAnalytificationMap e) :=
    isKLinear_comp hσK (AnalyticMap.isKLinear_toHom _)
  have hσπ' : (σ ≫ affineAnalytificationMap e) ≫ affineToSpec ℂ A =
      D'.toLocallyRingedSpace.toΓSpec ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom ρ) := by
    have hρe : CommRingCat.ofHom ρ =
        CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom φB := by
      ext a
      exact (hφB a).symm
    rw [Category.assoc, affineAnalytificationMap_comp_affineToSpec, ← Category.assoc, hσ,
      Category.assoc]
    exact congrArg _ ((Spec.locallyRingedSpaceMap_comp _ _).symm.trans (congrArg _ hρe.symm))
  have hσπ : σ ≫ affineAnalytificationMap e = ι :=
    (huniq _ ⟨hσπK, hσπ'⟩).trans (huniq _ ⟨hιK, hι⟩).symm
  -- `σ(w) = x`: both have the `ℂ`-point `χ`
  let pt : DA.zeroSet := (inclusionMap DA U₁ hU₁).pointMap ((inclusionMap D₁ U₂ hU₂).pointMap w)
  have hA (a : A) : D'.evalFiber w (D'.sectionFiber ⊤ w trivial (ρ a)) = χ (algebraMap A B a) := by
    have e₁ : DA.evalFiber pt ((ρ a).1 ⟨w, trivial⟩) =
        DA.evalFiber pt ((canonicalSections A a).1 ⟨pt, trivial⟩) :=
      congrArg (DA.evalFiber pt) (hρ a w)
    exact e₁.trans ((evalFiber_canonicalSections a pt).trans (hχe a).symm)
  have hX : D'.evalFiber w (D'.sectionFiber ⊤ w trivial s) = χh P.x := by
    have e₁ : D₁.evalFiber ((inclusionMap D₁ U₂ hU₂).pointMap w) (s.1 ⟨w, trivial⟩) =
        D₁.evalFiber ((inclusionMap D₁ U₂ hU₂).pointMap w)
          (s₁.1 ⟨(inclusionMap D₁ U₂ hU₂).pointMap w, trivial⟩) :=
      congrArg _ (inclusionMap_c_app_apply D₁ hU₂ ⊤ s₁ w trivial)
    have e₂ : χh P.x = G y := by rw [← hτx, ← hGτ, evalFiber_classOf]
    exact e₁.trans ((D₁.evalFiber_classOf _ G _).trans e₂.symm)
  have hχ' (b : B) : D'.evalFiber w ((φB b).1 ⟨w, trivial⟩) = χ b := by
    have h₁ : (D'.evalFiber w).comp ((D'.sectionFiber ⊤ w trivial).comp
        (φh.toRingHom.comp P.equivRing.toRingEquiv.toRingHom)) = χh := by
      refine P.ringHom_ext (RingHom.ext fun a ↦ ?_) ?_
      · have h₂ : φh (P.equivRing (algebraMap A Bh a)) = ρ a := by
          rw [AlgEquiv.commutes, AlgHom.commutes]
          rfl
        change D'.evalFiber w (D'.sectionFiber ⊤ w trivial (φh (P.equivRing (algebraMap A Bh a)))) =
          χh (algebraMap A Bh a)
        rw [h₂, IsScalarTower.algebraMap_apply A B Bh, hχh_alg]
        exact hA a
      · change D'.evalFiber w (D'.sectionFiber ⊤ w trivial (φh (P.equivRing P.x))) = χh P.x
        rw [P.equivRing_x, StandardEtalePair.lift_X]
        exact hX
    exact (congrArg (· (algebraMap B Bh b)) h₁).trans (hχh_alg b)
  have hσx : σ.base w = x := by
    apply AnalyticGluing.injective_affineToSpec_base ℂ B
    have h₁ : (affineToSpec ℂ B).base (σ.base w) =
        (D'.toLocallyRingedSpace.toΓSpec ≫
          Spec.locallyRingedSpaceMap (CommRingCat.ofHom φB)).base w :=
      AnalyticGluing.base_apply_eq_of_eq hσ w
    rw [h₁]
    refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
    rw [affineToSpec_base_asIdeal, toSpec_base_asIdeal, Ideal.mem_comap,
      RingHom.mem_ker]
    change φB b ∈ (D'.toLocallyRingedSpace.toΓSpecFun w).asIdeal ↔ _
    rw [← not_iff_not]
    refine (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk D'.toLocallyRingedSpace (φB b)
      w).trans ?_
    refine (isUnit_Γgerm_iff (φB b) w).trans ?_
    rw [hχ' b]
    rfl
  refine ⟨_, D', w, ι, σ, ?_, hσπ, hσx⟩
  rw [LocallyRingedSpace.stalkMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalkMap_inclusion DA U₁ hU₁ _)
    (isIso_stalkMap_inclusion D₁ U₂ hU₂ w)

/-- XII.3.1 (iii), stalks, affine case: for an étale homomorphism `e : A → B` of finitely
presented `ℂ`-algebras, `e^an : Spec(B)^an → Spec(A)^an` induces isomorphisms on all stalks. -/
theorem isIso_stalkMap_affineAnalytificationMap_of_etale (e : A →ₐ[ℂ] B)
    (he : e.toRingHom.Etale) (x : affineAnalytification ℂ B) :
    IsIso ((affineAnalytificationMap e).stalkMap x) := by
  obtain ⟨k, D', w, ι, σ, hι, hσπ, hσx⟩ := exists_section_of_etale e he x
  subst hσx
  have h₁ : IsIso ((σ ≫ affineAnalytificationMap e).stalkMap w) := by
    rw [hσπ]
    exact hι
  rw [LocallyRingedSpace.stalkMap_comp] at h₁
  replace h₁ := (ConcreteCategory.isIso_iff_bijective _).mp h₁
  rw [ConcreteCategory.isIso_iff_bijective]
  have : IsNoetherianRing ((affineAnalytification ℂ B).presheaf.stalk (σ.base w)) :=
    isNoetherianRing_stalk (presentationPolys ℂ B) (σ.base w)
  have := LocallyRingedSpace.isLocalHomStalkMap σ w
  exact RingHom.bijective_of_bijective_comp_of_map_maximalIdeal _ (σ.stalkMap w).hom h₁
    ((etale_iff_forall e).mp he (σ.base w)).2

end Section

end AffineAnalytification

namespace AnalyticGluing

open AffineAnalytification SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

omit [IsSeparated (Y ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [f.IsOver (Spec (.of ℂ))] in
/-- Every point of `X^an` lies in the chart `U^an` of an affine open `U` mapped by `f` into an
affine open `V` of `Y`. -/
lemma exists_chart_mem_range (x : analyticSpace X) :
    ∃ (U : X.affineOpens) (V : Y.affineOpens) (_ : (U : X.Opens) ≤ f ⁻¹ᵁ V),
      x ∈ Set.range (ι U).base := by
  set p := (toScheme X).base x with hp
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f p)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hpU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show p ∈ f ⁻¹ᵁ V from hyV) (f ⁻¹ᵁ V).2
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, hUV, ?_⟩
  have hp' : p ∈ closedPoints X ∩ (U : Set X) := by
    refine ⟨?_, hpU⟩
    rw [← range_toScheme_base]
    exact ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := closedPoints_inter_subset_range_chartToScheme_base ⟨U, hU⟩ hp'
  refine ⟨z, injective_toScheme_base ?_⟩
  have h₁ : (toScheme X).base ((ι ⟨U, hU⟩).base z) = (chartToScheme ⟨U, hU⟩).base z := by
    rw [← ι_toScheme]
    rfl
  rw [h₁, hz, hp]

/-- XII.3.1 (iii), stalks: for `f` étale, `f^an` induces isomorphisms on all stalks. -/
theorem isIso_stalkMap_analyticMap_of_etale [Etale f] (x : analyticSpace X) :
    IsIso ((analyticMap f).stalkMap x) := by
  obtain ⟨U, V, e, ⟨y, rfl⟩⟩ := exists_chart_mem_range f x
  have he : (appLEAlgHom (K := ℂ) f e).toRingHom.Etale :=
    HasRingHomProperty.appLE @Etale f ‹_› V U e
  have h₂ : IsIso ((chartHom f e).stalkMap y) :=
    isIso_stalkMap_affineAnalytificationMap_of_etale _ he y
  have h₁ : IsIso ((ι U ≫ analyticMap f).stalkMap y) := by
    rw [ι_analyticMap f e, LocallyRingedSpace.stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _
      (LocallyRingedSpace.IsOpenImmersion.stalk_iso (ι V) _) h₂
  rw [LocallyRingedSpace.stalkMap_comp] at h₁
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
    (LocallyRingedSpace.IsOpenImmersion.stalk_iso (ι U) y) h₁

/-- XII.3.3 a): for `f` étale, the underlying map of `f^an` is a local homeomorphism. -/
theorem isLocalHomeomorph_analyticMap_base [Etale f] : IsLocalHomeomorph (analyticMap f).base := by
  rw [analyticMap_base_eq]
  exact (pointsHomeomorph Y).symm.isLocalHomeomorph.comp
    ((isLocalHomeomorph_map_of_etale (K := ℂ) f).comp (pointsHomeomorph X).isLocalHomeomorph)

/-- XII.3.1 (iii), direct implication, in SGA's form: if `f` is étale, then `f^an : X^an → Y^an`
is a local isomorphism of analytic spaces (every point of `X^an` has an open neighbourhood on
which `f^an` is an open immersion). -/
theorem isLocalIsomorphism_analyticMap_of_etale [Etale f] :
    IsLocalIsomorphism (analyticMap f) :=
  have := isIso_stalkMap_analyticMap_of_etale f
  isLocalIsomorphism_of_isLocalHomeomorph _ (isLocalHomeomorph_analyticMap_base f)

/-- XII.3.1 (iii), in SGA's form: a morphism `f : X → Y` of separated `ℂ`-schemes locally of
finite type is étale iff `f^an : X^an → Y^an` is a local isomorphism of analytic spaces.
(Separatedness is assumed because `X^an` is built here for separated `X` only.) -/
theorem etale_iff_isLocalIsomorphism_analyticMap :
    Etale f ↔ IsLocalIsomorphism (analyticMap f) := by
  refine ⟨fun _ ↦ isLocalIsomorphism_analyticMap_of_etale f, fun h ↦ ?_⟩
  rw [etale_iff_forall_analyticMap]
  intro x
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism h x
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp this
  exact ⟨RingHom.Flat.of_bijective hb, map_maximalIdeal_of_surjective _ hb.2⟩
end AnalyticGluing


end SGA.SGA1.ExposeXII
