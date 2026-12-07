/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.IntegralFractionsProduct
import SGA.SGA1.ExposeXII.GermLift
import SGA.SGA1.ExposeXII.NormalLocusOpen
import SGA.SGA1.ExposeXII.SquarefreeFamily

/-!
# The normalization of the zeros of a monic polynomial, near a point of the base

Let `P_v` be a monic polynomial of degree `m` whose coefficients are holomorphic functions of `v` near `v₀ ∈ ℂᵈ`, and suppose that `P_v` is
squarefree for some `v` arbitrarily close to `v₀`. Then there is a finite map from a normal local model to a small ball around `v₀`, and a function
`Θ` on this model, such that off the zeros of a holomorphic function `δ ≠ 0` the map is a local isomorphism, and `Θ` gives a bijection from each
fibre to the roots of `P_v` (`exists_normalization`).

The model is the set of zeros of polynomials with holomorphic coefficients (`FiniteModel`). The equations are the relations between generators of
the integral closure of the germs at `v₀` in `K[T]/(P)`, where `K` is the field of fractions of the germs.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData Polynomial
  LocallyRingedSpace GrauertRemmertCriterion

namespace SGA.SGA1.ExposeXII.FiniteModel

open FiniteMapSheets GermLift SquarefreeFamily

section Data

variable {d : ℕ} {v₀ : Fin d → ℂ}

instance : IsDomain (Germs v₀) := inferInstance

instance : CharZero (Germs v₀) :=
  charZero_of_injective_ringHom (f := (convergentStalkEquiv v₀ : MvPowerSeries.convergent (Fin d) ℂ →+* Germs v₀).comp
    (algebraMap ℂ (MvPowerSeries.convergent (Fin d) ℂ))) (RingHom.injective _)

/-- The relations between generators of the integral closure, as functions on a small ball. -/
structure Relations (p : (Germs v₀)[X]) where
  /-- The number of generators, minus one. -/
  N : ℕ
  /-- The generators. -/
  β : Fin (N + 1) → SeparableClosure.Total (Germs v₀) p
  /-- The denominator. -/
  D : Germs v₀
  β_zero : β 0 = AdjoinRoot.root _
  D_ne_zero : D ≠ 0
  integral : ∀ j, IsIntegral (Germs v₀) (β j)
  mem_adjoin : ∀ x, IsIntegral (Germs v₀) x → x ∈ Algebra.adjoin (Germs v₀) (Set.range β)
  denominator : ∀ x, IsIntegral (Germs v₀) x → ∃ s : (Germs v₀)[X], D • x = aeval (AdjoinRoot.root (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))) s
  /-- The radius of a ball. -/
  ρ₀ : ℝ
  ρ₀_pos : 0 < ρ₀
  /-- The number of equations. -/
  r : ℕ
  /-- The equations. -/
  g : Fin r → MvPolynomial (Fin (N + 1)) (analyticSections ℂ (ballOpens v₀ ρ₀))
  /-- The polynomial, over the functions on the ball. -/
  P : (analyticSections ℂ (ballOpens v₀ ρ₀))[X]
  P_monic : P.Monic
  P_map : P.map (gam ρ₀_pos) = p
  P_natDegree : P.natDegree = p.natDegree
  /-- The denominator, as a function on the ball. -/
  Δ : analyticSections ℂ (ballOpens v₀ ρ₀)
  Δ_map : gam ρ₀_pos Δ = D
  /-- The numerators. -/
  s : Fin (N + 1) → (analyticSections ℂ (ballOpens v₀ ρ₀))[X]
  s_map : ∀ j, D • β j = aeval (AdjoinRoot.root (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))) ((s j).map (gam ρ₀_pos))
  monic : ∀ j, ∃ ω : (analyticSections ℂ (ballOpens v₀ ρ₀))[X], ω.Monic ∧
    aeval (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) (analyticSections ℂ (ballOpens v₀ ρ₀))) ω ∈ Ideal.span (Set.range g)
  root : aeval (MvPolynomial.X 0 : MvPolynomial (Fin (N + 1)) (analyticSections ℂ (ballOpens v₀ ρ₀))) P ∈ Ideal.span (Set.range g)
  relation : ∀ l, ((g l).map (gam ρ₀_pos)).eval₂ (algebraMap (Germs v₀) (SeparableClosure.Total (Germs v₀) p)) β = 0
  generate : ∀ h : MvPolynomial (Fin (N + 1)) (Germs v₀), h.eval₂ (algebraMap (Germs v₀) (SeparableClosure.Total (Germs v₀) p)) β = 0 →
    h ∈ Ideal.span (Set.range fun l ↦ (g l).map (gam ρ₀_pos))

/-- **The relations between generators of the integral closure come from functions on a small ball.** -/
theorem nonempty_relations {p : (Germs v₀)[X]} (hp : p.Monic) (hs : (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀)))).Separable) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) : ∃ R : Relations p, R.ρ₀ ≤ ρ₁ := by
  classical
  let A := Germs v₀
  let L := SeparableClosure.Total A p
  obtain ⟨N, β, D, hβ0, hD, hint, hadj, hden⟩ := SeparableClosure.exists_generators hp hs
  choose s₀ hs₀ using fun j ↦ hden (β j) (hint j)
  have hint' := hint
  choose ω₀ hω₀m hω₀ using hint
  let κ : MvPolynomial (Fin (N + 1)) A →+* L := MvPolynomial.eval₂Hom (algebraMap A L) β
  obtain ⟨r₀, g₀, hg₀⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (RingHom.ker κ))
  -- a common ball
  obtain ⟨r₁, hr₁, hl₁⟩ := exists_radius_polynomial (v₀ := v₀) (ι := Unit ⊕ Fin (N + 1) ⊕ Fin (N + 1))
    (Sum.elim (fun _ ↦ p) (Sum.elim s₀ ω₀))
  obtain ⟨r₂, hr₂, hl₂⟩ := exists_radius_mvPolynomial (v₀ := v₀) g₀
  obtain ⟨r₃, hr₃, hl₃⟩ := exists_radius_single (v₀ := v₀) D
  let ρ₀ := min (min r₁ r₂) (min r₃ ρ₁)
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hρ₁)
  let R := analyticSections ℂ (ballOpens v₀ ρ₀)
  let γ : R →+* A := gam hρ₀
  have hγ : Function.Injective γ := gam_injective hρ₀
  have h1 := hl₁ ρ₀ hρ₀ ((min_le_left _ _).trans (min_le_left _ _))
  have hlift (f : A[X]) (hf : f ∈ (mapRingHom γ).range) : f ∈ lifts γ := by
    rw [lifts_iff_ringHom_rangeS]
    exact hf
  obtain ⟨P, hPm, hPd, hPmon⟩ := lifts_and_natDegree_eq_and_monic (hlift p (h1 (Sum.inl ()))) hp
  choose s hsm using fun j : Fin (N + 1) ↦ h1 (Sum.inr (Sum.inl j))
  choose ω hωm hωd hωmon using fun j : Fin (N + 1) ↦ lifts_and_natDegree_eq_and_monic (hlift (ω₀ j) (h1 (Sum.inr (Sum.inr j)))) (hω₀m j)
  choose g₁ hg₁ using hl₂ ρ₀ hρ₀ ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨Δ, hΔ⟩ := hl₃ ρ₀ hρ₀ ((min_le_right _ _).trans (min_le_left _ _))
  let G : Fin r₀ ⊕ (Fin (N + 1) ⊕ Unit) → MvPolynomial (Fin (N + 1)) R :=
    Sum.elim g₁ (Sum.elim (fun j ↦ aeval (MvPolynomial.X j) (ω j)) fun _ ↦ aeval (MvPolynomial.X 0) P)
  let ν := Fintype.equivFin (Fin r₀ ⊕ (Fin (N + 1) ⊕ Unit))
  have hG (q) : G q ∈ Ideal.span (Set.range fun l ↦ G (ν.symm l)) := Ideal.subset_span ⟨ν q, by simp⟩
  have hκmap (f : R[X]) (j : Fin (N + 1)) : κ ((aeval (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) R) f).map γ) = aeval (β j) (f.map γ) := by
    have h2 := hom_eval₂ f (algebraMap R (MvPolynomial (Fin (N + 1)) R)) (κ.comp (MvPolynomial.map γ)) (MvPolynomial.X j)
    rw [← aeval_def] at h2
    refine h2.trans ?_
    rw [aeval_def, eval₂_map]
    congr 1
    · refine RingHom.ext fun t ↦ ?_
      change κ ((MvPolynomial.C t).map γ) = algebraMap A L (γ t)
      rw [MvPolynomial.map_C]
      exact MvPolynomial.eval₂_C _ _ _
    · change κ ((MvPolynomial.X j).map γ) = β j
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂_X _ _ _
  have hκG (q) : κ ((G q).map γ) = 0 := by
    rcases q with l | j | u
    · change κ ((g₁ l).map γ) = 0
      rw [show (g₁ l).map γ = g₀ l from hg₁ l]
      have h2 : g₀ l ∈ RingHom.ker κ := by
        rw [← hg₀]
        exact Submodule.subset_span ⟨l, rfl⟩
      exact h2
    · change κ ((aeval (MvPolynomial.X j) (ω j)).map γ) = 0
      rw [hκmap, show (ω j).map γ = ω₀ j from hωm j]
      exact hω₀ j
    · change κ ((aeval (MvPolynomial.X 0) P).map γ) = 0
      rw [hκmap, hPm, hβ0]
      have h2 : eval₂ (algebraMap (FractionRing A) L) (AdjoinRoot.root _) (p.map (algebraMap A (FractionRing A))) = 0 := AdjoinRoot.eval₂_root _
      rw [eval₂_map] at h2
      exact h2
  refine ⟨⟨N, β, D, hβ0, hD, hint', hadj, hden, ρ₀, hρ₀, _, fun l ↦ G (ν.symm l), P, hPmon, hPm, hPd, Δ, hΔ, s, fun j ↦ ?_,
    fun j ↦ ⟨ω j, hωmon j, hG (Sum.inr (Sum.inl j))⟩, hG (Sum.inr (Sum.inr ())), fun l ↦ hκG _, fun h hh ↦ ?_⟩,
    (min_le_right _ _).trans (min_le_right _ _)⟩
  · rw [hs₀ j]
    congr 1
    exact (hsm j).symm
  · have h2 : h ∈ RingHom.ker κ := hh
    rw [← hg₀] at h2
    refine (Submodule.span_le.mpr ?_ : Submodule.span _ (Set.range g₀) ≤ _) h2
    rintro _ ⟨l, rfl⟩
    refine Ideal.subset_span ⟨ν (Sum.inl l), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hg₁ l

end Data

/-- The class of a polynomial expression in functions. -/
lemma classOf_sum_pow {n : ℕ} (D : LocalModelData ℂ (Fin n → ℂ)) (x : D.zeroSet) {m : ℕ} (c : Fin m → (Fin n → ℂ) → ℂ)
    (hc : ∀ k, AnalyticAt ℂ (c k) x) (t : (Fin n → ℂ) → ℂ) (ht : AnalyticAt ℂ t x) :
    D.classOf x (fun w ↦ ∑ k, c k w * t w ^ (k : ℕ)) (Finset.univ.analyticAt_fun_sum fun k _ ↦ (hc k).mul (ht.pow _)) =
      ∑ k, D.classOf x (c k) (hc k) * D.classOf x t ht ^ (k : ℕ) := by
  classical
  have hpow (k : ℕ) : D.classOf x (fun w ↦ t w ^ k) (ht.pow k) = D.classOf x t ht ^ k := by
    induction k with
    | zero =>
      rw [pow_zero, ← D.classOf_one x]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_zero _)
    | succ k ih =>
      rw [pow_succ, ← ih, ← D.classOf_mul]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ pow_succ _ _)
  have hfs (S : Finset (Fin m)) : D.classOf x (fun w ↦ ∑ k ∈ S, c k w * t w ^ (k : ℕ))
      (S.analyticAt_fun_sum fun k _ ↦ (hc k).mul (ht.pow _)) = ∑ k ∈ S, D.classOf x (c k) (hc k) * D.classOf x t ht ^ (k : ℕ) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, ← D.classOf_zero x]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ Finset.sum_empty)
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, ← ih, ← hpow, ← D.classOf_mul, ← D.classOf_add]
      exact D.classOf_congr _ (Eventually.of_forall fun w ↦ Finset.sum_insert hk)
  exact hfs Finset.univ

/-- A polynomial of degree less than `m` that vanishes at all roots of a separable monic polynomial of degree `m` is zero. -/
lemma eq_zero_of_forall_isRoot {P q : ℂ[X]} (hP : P.Monic) (hs : P.Separable) (hq : q.degree < P.natDegree) (h : ∀ τ, P.IsRoot τ → q.IsRoot τ) :
    q = 0 := by
  by_contra h0
  have h1 : P.roots ≤ q.roots := by
    refine (Multiset.le_iff_subset (nodup_roots hs)).mpr fun τ hτ ↦ ?_
    exact (mem_roots h0).mpr (h τ (isRoot_of_mem_roots hτ))
  have h2 := Multiset.card_le_card h1
  have h3 : Multiset.card P.roots = P.natDegree := (splits_iff_card_roots.mp (IsAlgClosed.splits P))
  have h4 := card_roots' q
  have h5 := natDegree_lt_natDegree h0 (by rw [degree_eq_natDegree hP.ne_zero]; exact hq)
  omega

section Fibre

variable {d : ℕ} {v₀ : Fin d → ℂ} {p : (Germs v₀)[X]} (R : Relations p)

/-- The centre, as a point of the base. -/
abbrev centre : (openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).zeroSet := ⟨v₀, ⟨trivial, Metric.mem_ball_self R.ρ₀_pos⟩, fun i ↦ i.elim0⟩

/-- The map from germs at the centre to the local ring of the base. -/
def germHom : Germs v₀ →+* (openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).toLocallyRingedSpace.presheaf.stalk (centre R) :=
  ((openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).stalkIso (centre R)).symm.toRingHom.comp
    (Ideal.Quotient.mk ((openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).ideal (centre R).1
      ((openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).mem_U (centre R))))

lemma bijective_germHom : Function.Bijective (germHom R) := by
  let D := openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2
  refine ⟨(injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_, (D.stalkIso (centre R)).symm.surjective.comp Ideal.Quotient.mk_surjective⟩
  have h1 : (D.stalkIso (centre R)).symm (Ideal.Quotient.mk (D.ideal (centre R) (D.mem_U (centre R))) t) = 0 := ht
  have h2 : (Ideal.Quotient.mk (D.ideal (centre R) (D.mem_U (centre R))) t : D.Fiber (centre R)) = 0 :=
    (D.stalkIso (centre R)).symm.injective (h1.trans (map_zero _).symm)
  have h3 : t ∈ D.ideal (centre R) (D.mem_U (centre R)) := Ideal.Quotient.eq_zero_iff_mem.mp h2
  have h4 : D.ideal (centre R) (D.mem_U (centre R)) = ⊥ := by
    refine Ideal.span_eq_bot.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact i.elim0
  rw [h4] at h3
  exact (Submodule.mem_bot _).mp h3

/-- The germs at the centre are the local ring of the base. -/
def germEquiv : Germs v₀ ≃+* (openModel (ballOpens v₀ R.ρ₀).1 (ballOpens v₀ R.ρ₀).2).toLocallyRingedSpace.presheaf.stalk (centre R) :=
  RingEquiv.ofBijective (germHom R) (bijective_germHom R)

lemma germEquiv_gam (t : analyticSections ℂ (ballOpens v₀ R.ρ₀)) : germEquiv R (gam R.ρ₀_pos t) = germAt (centre R) t := rfl

lemma isFiniteMap : IsFiniteMap (proj R.g).toHom := isFiniteMap_proj R.g R.monic

/-- Polynomials over the germs at the centre, as functions on the fibre. -/
def fibreMap : MvPolynomial (Fin (R.N + 1)) (Germs v₀) →+*
    ∀ y : (proj R.g).toHom.base ⁻¹' {centre R}, (model R.g).toLocallyRingedSpace.presheaf.stalk y.1 :=
  (theta R.g (centre R)).comp (MvPolynomial.map (germEquiv R).toRingHom)

lemma surjective_fibreMap : Function.Surjective (fibreMap R) :=
  (surjective_theta R.g (centre R) (isFiniteMap R)).comp (MvPolynomial.map_surjective _ (germEquiv R).surjective)

lemma fibreMap_C (c : Germs v₀) : fibreMap R (MvPolynomial.C c) = LocallyRingedSpace.fiberHom (proj R.g).toHom (centre R) (germEquiv R c) := by
  change theta R.g (centre R) ((MvPolynomial.C c).map _) = _
  rw [MvPolynomial.map_C]
  exact MvPolynomial.eval₂_C _ _ _

lemma fibreMap_X (j : Fin (R.N + 1)) : fibreMap R (MvPolynomial.X j) =
    fun y : (proj R.g).toHom.base ⁻¹' {centre R} ↦ coordGerm (D' := model R.g) y.1 (Fin.natAdd d j) := by
  change theta R.g (centre R) ((MvPolynomial.X j).map _) = _
  rw [MvPolynomial.map_X]
  exact MvPolynomial.eval₂_X _ _ _

/-- The generators of the integral closure. -/
abbrev gens : MvPolynomial (Fin (R.N + 1)) (Germs v₀) →ₐ[Germs v₀] SeparableClosure.Total (Germs v₀) p := MvPolynomial.aeval R.β

lemma fibreMap_eq_zero {h : MvPolynomial (Fin (R.N + 1)) (Germs v₀)} (hh : gens R h = 0) : fibreMap R h = 0 := by
  have h1 := R.generate h hh
  refine theta_eq_zero R.g (centre R) ?_
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (germEquiv R).toRingHom) h1
  rw [Ideal.map_span, ← Set.range_comp] at h2
  convert h2 using 3
  funext l
  change _ = ((R.g l).map _).map _
  rw [MvPolynomial.map_map]
  rfl

lemma fibreMap_aeval (f : (Germs v₀)[X]) : fibreMap R (aeval (MvPolynomial.X 0) f) =
    f.eval₂ ((LocallyRingedSpace.fiberHom (proj R.g).toHom (centre R)).comp (germEquiv R).toRingHom) (fibreMap R (MvPolynomial.X 0)) := by
  rw [aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext fun c ↦ fibreMap_C R c

lemma mem_range_gens_iff (x : SeparableClosure.Total (Germs v₀) p) : x ∈ (gens R).range ↔ IsIntegral (Germs v₀) x := by
  rw [← Algebra.adjoin_range_eq_range_aeval]
  refine ⟨fun hx ↦ ?_, R.mem_adjoin x⟩
  have h1 : Algebra.adjoin (Germs v₀) (Set.range R.β) ≤ integralClosure (Germs v₀) (SeparableClosure.Total (Germs v₀) p) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩
    exact R.integral j
  exact h1 hx

/-- The denominator moves every element into the powers of the first coordinate. -/
lemma exists_denominator (hp : p.Monic) (hp1 : p ≠ 1) (h : MvPolynomial (Fin (R.N + 1)) (Germs v₀)) : ∃ f : (Germs v₀)[X],
    f.natDegree < p.natDegree ∧ R.D • gens R h = aeval (AdjoinRoot.root (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))) f ∧
      fibreMap R (MvPolynomial.C R.D * h) = fibreMap R (aeval (MvPolynomial.X 0) f) := by
  obtain ⟨s, hs⟩ := R.denominator (gens R h) ((mem_range_gens_iff R _).mp ⟨h, rfl⟩)
  let ρ := AdjoinRoot.root (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀))))
  have hρ : aeval ρ p = 0 := by
    have h2 : eval₂ (algebraMap (FractionRing (Germs v₀)) (SeparableClosure.Total (Germs v₀) p)) ρ (p.map (algebraMap (Germs v₀) (FractionRing (Germs v₀)))) = 0 :=
      AdjoinRoot.eval₂_root _
    rw [eval₂_map] at h2
    exact h2
  have h1 : aeval ρ (s %ₘ p) = aeval ρ s := aeval_modByMonic_eq_self_of_root hρ
  refine ⟨s %ₘ p, natDegree_modByMonic_lt s hp hp1, by rw [h1, hs], ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  refine fibreMap_eq_zero R ?_
  rw [map_sub, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def, hs, ← h1, sub_eq_zero]
  have h3 : gens R (aeval (MvPolynomial.X 0) (s %ₘ p)) = aeval (gens R (MvPolynomial.X 0)) (s %ₘ p) := (aeval_algHom_apply (gens R) _ _).symm
  rw [h3, MvPolynomial.aeval_X, R.β_zero]

end Fibre

end SGA.SGA1.ExposeXII.FiniteModel
