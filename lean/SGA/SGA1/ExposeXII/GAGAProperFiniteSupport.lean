/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperBoxCover
import SGA.Foundations.Analytic.ModulesCutOff

/-!
# SGA 1, Exposé XII, 4.4: coherent analytic sheaves supported inside boxes

Let `X` be proper over `ℂ` and `𝓒` a coherent analytic sheaf on `X^an`. Suppose that `X^an` is
covered
by finitely many boxes (`Box`), and that `𝓒` is zero at all points of their boundaries. Then `𝓒` is
zero
outside a finite set (`finite_support`), and at each point of this set it is killed by powers of the
functions of a box minus their values (`exists_pow_smul_eq_zero_of_box`).

Proof: multiplication by a function of a box, inside the box, and zero outside is an endomorphism of
`𝓒`. The endomorphisms of `𝓒` form a finite-dimensional space (Cartan–Serre), so this endomorphism
is a
root of a polynomial. The function takes only roots of this polynomial as values on the support.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  (𝓒 : (analyticSpace X).Modules)

/-- The constants in `𝒪_{X^an, x}`. -/
def cstGermHom (x : analyticSpace X) : ℂ →+* (analyticSpace X).presheaf.stalk x :=
  ((analyticSpace X).presheaf.germ ⊤ x trivial).hom.comp (anConstHom X)

lemma cstGermHom_apply (x : analyticSpace X) (c : ℂ) : cstGermHom x c = cstGerm c x := rfl

/-- `𝓒` is zero on the boundary of the box. -/
def Box.ZeroOnBoundary (B : Box X) : Prop :=
  ∀ x ∈ B.closed, x ∉ B.disc → Subsingleton (𝓒.presheaf.stalk x)

variable {𝓒}

/-- Multiplication by a function of the box, inside the box, as an endomorphism of `𝓒`. -/
lemma exists_endomorphism [𝓒.IsFinitePresentation] (B : Box X) (hB : B.Generates)
    (h : B.ZeroOnBoundary 𝓒) (k : Fin B.m) : ∃ F : 𝓒 ⟶ 𝓒, ∀ (x : analyticSpace X) (_ : x ∈ B.disc)
      (hx : (toScheme X).base x ∈ (B.V : X.Opens)) (t : 𝓒.presheaf.stalk x),
        stalkMap F x t = anGerm (B.s k) x hx • t := by
  have := isFiniteType_of_isFinitePresentation 𝓒
  have hcl : IsClosed B.closed := (isCompact_closedBox' B.V B.s hB B.r).isClosed
  have hop := isOpen_setOf_subsingleton_stalk 𝓒
  let O₂ : Opens (analyticSpace X) :=
    ⟨B.closedᶜ ∪ {x | Subsingleton (𝓒.presheaf.stalk x)}, hcl.isOpen_compl.union hop⟩
  have hdV : B.disc ≤ (Opens.map (toScheme X).base).obj (B.V : X.Opens) := fun x hx ↦
    ((mem_discBox B.V B.s B.r x).mp hx).1
  obtain ⟨F, hF⟩ := exists_cutOff 𝓒 B.disc O₂ (fun x ↦ by
    by_cases hx : x ∈ B.closed
    · by_cases hx' : x ∈ B.disc
      · exact Or.inl hx'
      · exact Or.inr (Or.inr (h x hx hx'))
    · exact Or.inr (Or.inl hx)) (fun x hx hx₂ ↦ by
    rcases hx₂ with hx₂ | hx₂
    · exact absurd (discBox_subset_closedBox B.V B.s B.r hx) hx₂
    · exact hx₂) ((analyticSpace X).presheaf.map (homOfLE hdV).op
        ((toScheme X).c.app (op (B.V : X.Opens)) (B.s k)))
  refine ⟨F, fun x hx hxV t ↦ ?_⟩
  rw [hF x hx t, TopCat.Presheaf.germ_res_apply]
  exact congrArg (fun a : (analyticSpace X).presheaf.stalk x ↦ a • t)
    (LocallyRingedSpace.stalkMap_germ_apply (toScheme X) (B.V : X.Opens) x hxV (B.s k)).symm

/-- **Cayley–Hamilton by finiteness**: an endomorphism of a coherent analytic sheaf is a root of a
polynomial. Here for an endomorphism which is multiplication by `σ` at a point `x`. -/
theorem exists_polynomial [𝓒.IsFinitePresentation] (F : 𝓒 ⟶ 𝓒) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ (x : analyticSpace X) (σ : (analyticSpace X).presheaf.stalk x),
      (∀ t, stalkMap F x t = σ • t) → ∀ t : 𝓒.presheaf.stalk x,
        P.eval₂ (cstGermHom x) σ • t = 0 := by
  let K := sheafHom 𝓒 𝓒
  have hK : K.IsFinitePresentation := isFinitePresentation_sheafHom 𝓒 𝓒
  have hfin := AnalyticGeometry.module_finite_sections_top
    (isAnalyticSpaceOver_analyticSpace (X := X)) K
  let i₁ : Module ℂ (K.presheaf.obj (op ⊤)) := sectionsComplexModule (structureMorphism X) K ⊤
  have hfin' : Module.Finite ℂ (K.presheaf.obj (op ⊤)) := hfin
  let pow : ℕ → (𝓒 ⟶ 𝓒) := fun n ↦ Nat.rec (𝟙 𝓒) (fun _ G ↦ G ≫ F) n
  let v : ℕ → K.presheaf.obj (op ⊤) := fun n ↦ homSection (pow n)
  have hdep : ¬ LinearIndependent ℂ v := fun hv ↦ by
    have h := hv.lt_aleph0_of_finiteDimensional
    rw [Cardinal.mk_nat] at h
    exact lt_irrefl _ h
  rw [linearIndependent_iff'] at hdep
  push Not at hdep
  obtain ⟨s, g, hg, n₀, hn₀, hne⟩ := hdep
  refine ⟨∑ n ∈ s, Polynomial.monomial n (g n), fun h0 ↦ hne ?_, fun x σ hσ t ↦ ?_⟩
  · have h := congrArg (fun P : Polynomial ℂ ↦ P.coeff n₀) h0
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn₀] using h
  -- evaluation of a section of the sheaf Hom at the germ `t`
  let ev : K.presheaf.obj (op ⊤) →+ 𝓒.presheaf.stalk x :=
    { toFun := fun f ↦ homStalkMap 𝓒 𝓒 x (K.presheaf.germ ⊤ x trivial f) t
      map_zero' := by rw [map_zero, map_zero, LinearMap.zero_apply]
      map_add' := fun a b ↦ by rw [map_add, map_add, LinearMap.add_apply] }
  have hev : ∀ G : 𝓒 ⟶ 𝓒, ev (homSection G) = stalkMap G x t := by
    intro G
    change homStalkMap 𝓒 𝓒 x (K.presheaf.germ ⊤ x trivial (homSection G)) t = _
    refine (congrArg (fun l ↦ l t) (homStalkMap_germ 𝓒 𝓒 x ⊤ trivial _)).trans ?_
    obtain ⟨W, hW, hxW, m, rfl⟩ := 𝓒.presheaf.exists_le_germ_eq t
      (show x ∈ (⊤ : Opens (analyticSpace X)) from trivial)
    rw [HomOn.stalkMap_germ _ _ _ hW, Modules.stalkMap_germ]
    rfl
  have hevs : ∀ (c : ℂ) (f : K.presheaf.obj (op ⊤)), ev (c • f) = cstGerm c x • ev f := by
    intro c f
    have h₁ : K.presheaf.germ ⊤ x trivial (c • f) =
        cstGerm c x • K.presheaf.germ ⊤ x trivial f := by
      refine (Modules.germ_smul K x ⊤ trivial ((analyticSpace X).presheaf.map
        (homOfLE (le_top : (⊤ : Opens (analyticSpace X)) ≤ ⊤)).op (anConstHom X c)) f).trans ?_
      rw [TopCat.Presheaf.germ_res_apply]
      rfl
    change homStalkMap 𝓒 𝓒 x (K.presheaf.germ ⊤ x trivial (c • f)) t = _
    rw [h₁, _root_.map_smul]
    rfl
  have hpow : ∀ n, stalkMap (pow n) x t = σ ^ n • t := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_smul]
      exact congrArg (fun k ↦ k.hom t) ((stalkFunctor x).map_id _)
    | succ n ih =>
      have h : stalkMap (pow (n + 1)) x t = stalkMap F x (stalkMap (pow n) x t) :=
        stalkMap_comp_apply (pow n) F x t
      rw [h, ih, hσ, smul_smul, ← pow_succ']
  have h := congrArg ev hg
  rw [map_sum, map_zero] at h
  rw [Polynomial.eval₂_finsetSum, Finset.sum_smul, ← h]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hevs, hev, hpow, Polynomial.eval₂_monomial, mul_smul, cstGermHom_apply]

/-- If `P(σ)` kills a module over the local ring at `x`, and `σ - v` is not invertible, then a
power of
`σ - v` kills it; and it is zero if `P(v) ≠ 0`. -/
lemma exists_pow_smul_of_polynomial {x : analyticSpace X} {P : Polynomial ℂ} (hP : P ≠ 0)
    {σ : (analyticSpace X).presheaf.stalk x} {v : ℂ}
    (hσ : σ - cstGerm v x ∈ IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x))
    (h : ∀ t : 𝓒.presheaf.stalk x, P.eval₂ (cstGermHom x) σ • t = 0) :
    (∃ e : ℕ, ∀ t : 𝓒.presheaf.stalk x, (σ - cstGerm v x) ^ e • t = 0) ∧
      (¬ Subsingleton (𝓒.presheaf.stalk x) → P.IsRoot v) := by
  have key : ∀ Q : Polynomial ℂ, Q.eval v ≠ 0 → IsUnit (Q.eval₂ (cstGermHom x) σ) := by
    intro Q hQ
    have h₁ : Q.eval₂ (cstGermHom x) σ - cstGermHom x (Q.eval v) ∈
        IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) := by
      have hd := Polynomial.sub_dvd_eval_sub σ (cstGermHom x v) (Q.map (cstGermHom x))
      rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hd
      exact Ideal.mem_of_dvd _ hd hσ
    by_contra hu
    have h₂ : Q.eval₂ (cstGermHom x) σ ∈
        IsLocalRing.maximalIdeal ((analyticSpace X).presheaf.stalk x) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hu
    have h₃ := Ideal.sub_mem _ h₂ h₁
    rw [sub_sub_cancel] at h₃
    exact (IsLocalRing.mem_maximalIdeal _).mp h₃ ((IsUnit.mk0 _ hQ).map (cstGermHom x))
  constructor
  · obtain ⟨Q, hQ, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP v
    have hQv : Q.eval v ≠ 0 := fun h0 ↦ hdvd (Polynomial.dvd_iff_isRoot.mpr h0)
    refine ⟨P.rootMultiplicity v, fun t ↦ ?_⟩
    have h₁ := h t
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, mul_comm, mul_smul, cstGermHom_apply] at h₁
    exact (key Q hQv).smul_eq_zero.mp h₁
  · intro hns
    by_contra hroot
    refine hns ⟨fun a b ↦ ?_⟩
    rw [(key P hroot).smul_eq_zero.mp (h a), (key P hroot).smul_eq_zero.mp (h b)]

/-- At a point of a box, powers of the functions of the box minus their values kill `𝓒`. -/
theorem exists_pow_smul_eq_zero_of_box [𝓒.IsFinitePresentation] (B : Box X) (hB : B.Generates)
    (h : B.ZeroOnBoundary 𝓒) (k : Fin B.m) : ∃ P : Polynomial ℂ, P ≠ 0 ∧
      ∀ (x : analyticSpace X) (_ : x ∈ B.disc) (hx : (toScheme X).base x ∈ (B.V : X.Opens)),
        (∃ e : ℕ, ∀ t : 𝓒.presheaf.stalk x,
          (anGerm (B.s k) x hx - cstGerm (val (B.s k) x hx) x) ^ e • t = 0) ∧
        (¬ Subsingleton (𝓒.presheaf.stalk x) → P.IsRoot (val (B.s k) x hx)) := by
  obtain ⟨F, hF⟩ := exists_endomorphism B hB h k
  obtain ⟨P, hP, hPF⟩ := exists_polynomial F
  exact ⟨P, hP, fun x hxd hx ↦ exists_pow_smul_of_polynomial hP
    (anGerm_sub_mem (isAffineOpen B.V) (B.s k) x hx) (hPF x _ (hF x hxd hx))⟩

/-- A point of an affine open is determined by the values of generators. -/
lemma eq_of_val_eq (B : Box X) (hB : B.Generates) {x x' : analyticSpace X}
    (hx : (toScheme X).base x ∈ (B.V : X.Opens)) (hx' : (toScheme X).base x' ∈ (B.V : X.Opens))
    (h : ∀ k, val (B.s k) x hx = val (B.s k) x' hx') : x = x' := by
  obtain ⟨χ, hχ, hv⟩ := exists_val_eq (isAffineOpen B.V) x hx
  obtain ⟨χ', hχ', hv'⟩ := exists_val_eq (isAffineOpen B.V) x' hx'
  have e : χ = χ' := by
    refine AlgHom.ext fun a ↦ ?_
    obtain ⟨p, rfl⟩ := hB a
    have hp : χ.comp (MvPolynomial.aeval B.s) = χ'.comp (MvPolynomial.aeval B.s) :=
      MvPolynomial.algHom_ext fun k ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, ← hv, ← hv', h k]
    exact congrArg (fun q ↦ q p) hp
  apply (pointsHomeomorph X).injective
  rw [hχ, hχ', e]

/-- **Finite support**: a coherent analytic sheaf which is zero on the boundaries of finitely many
boxes
covering `X^an` is zero outside a finite set. -/
theorem finite_support [𝓒.IsFinitePresentation] {n : ℕ} (B : Fin n → Box X)
    (hB : ∀ i, (B i).Generates) (hcov : ∀ x, ∃ i, x ∈ (B i).disc)
    (h : ∀ i, (B i).ZeroOnBoundary 𝓒) :
    {x | ¬ Subsingleton (𝓒.presheaf.stalk x)}.Finite := by
  choose P hP hPx using fun i k ↦ exists_pow_smul_eq_zero_of_box (B i) (hB i) (h i) k
  have hfin : ∀ i, {x | x ∈ (B i).disc ∧ ¬ Subsingleton (𝓒.presheaf.stalk x)}.Finite := by
    intro i
    have hV : ∀ x ∈ (B i).disc, (toScheme X).base x ∈ ((B i).V : X.Opens) := fun x hx ↦
      ((mem_discBox (B i).V (B i).s (B i).r x).mp hx).1
    have hr : (Set.univ.pi fun k ↦ {z : ℂ | (P i k).IsRoot z}).Finite :=
      Set.Finite.pi fun k ↦ Polynomial.finite_setOfPred_isRoot (hP i k)
    let c : analyticSpace X → Fin (B i).m → ℂ := fun x k ↦
      @dite _ ((toScheme X).base x ∈ ((B i).V : X.Opens)) (Classical.propDecidable _)
        (fun hx ↦ val ((B i).s k) x hx) fun _ ↦ 0
    have hc : ∀ x (hx : (toScheme X).base x ∈ ((B i).V : X.Opens)) k,
        c x k = val ((B i).s k) x hx := fun x hx k ↦ dite_eq_left_of_eq_true (eq_true hx)
    refine Set.Finite.of_finite_image (f := c) (hr.subset ?_) ?_
    · rintro _ ⟨x, ⟨hx, hns⟩, rfl⟩ k -
      rw [Set.mem_ofPred_eq, hc x (hV x hx) k]
      exact (hPx i k x hx (hV x hx)).2 hns
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ he
      refine eq_of_val_eq (B i) (hB i) (hV x hx) (hV x' hx') fun k ↦ ?_
      rw [← hc x (hV x hx) k, ← hc x' (hV x' hx') k, he]
  refine (Set.finite_iUnion hfin).subset fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := hcov x
  exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩

end AnalyticGluing

end SGA.SGA1.ExposeXII
