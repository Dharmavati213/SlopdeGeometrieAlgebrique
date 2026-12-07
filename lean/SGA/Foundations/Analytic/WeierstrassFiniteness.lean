/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.OkaStalkPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The finiteness theorem for analytic algebras (quasi-finite implies finite)

Let `𝒪_a` be the ring of germs at `a ∈ 𝕜^τ` of analytic functions, and `φ : 𝒪_a → B` a ring map
which is the substitution of analytic functions `Ψ : 𝕜ⁿ → 𝕜^τ` followed by a quotient map from germs
on `𝕜ⁿ` to `B`. If the coordinates of `𝕜ⁿ` (minus their values) are nilpotent in `B / 𝔪_a B`, then
`B` is a finite `𝒪_a`-module (`AnalyticGeometry.finite_comp_stalkPullback`). This is the Weierstrass
finiteness theorem ([Grauert–Remmert, *Analytische Stellenalgebren*, II §2]; [Stacks, 0ALZ] for
the formal version): `B` is quasi-finite over `𝒪_a`, hence finite.

Proof. Remove one variable `y` at a time. If `B` is finite over `𝕜{z, y}` and `y^N ∈ 𝔪_z B`, the
Cayley–Hamilton theorem gives `P ∈ 𝕜{z, y}` with `P B = 0` and `P(0, y) = y^b`. Then `𝕜{z, y}/(P)`
is finite over `𝕜{z}` by Weierstrass division (`MvPowerSeries.module_finite_quotient`), hence so is
`B` (`MvPowerSeries.finite_comp_algebraMap_option`).
-/

noncomputable section

open Filter Topology TopologicalSpace IsLocalRing
open scoped Polynomial

namespace MvPowerSeries

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {τ : Type} [Finite τ]

/-- **One variable.** If `B` is finite over `𝕜{z, y}` and a power of `y` lies in `𝔪_z B`, then `B`
is finite over `𝕜{z}`. -/
theorem finite_comp_algebraMap_option {B : Type} [CommRing B]
    (φ : convergent (Option τ) 𝕜 →+* B) (hφ : φ.Finite) (N : ℕ)
    (hN : φ (⟨X none, X_mem_convergent none⟩ : convergent (Option τ) 𝕜) ^ N ∈
      (maximalIdeal (convergent τ 𝕜)).map
        (φ.comp (algebraMap (convergent τ 𝕜) (convergent (Option τ) 𝕜)))) :
    (φ.comp (algebraMap (convergent τ 𝕜) (convergent (Option τ) 𝕜))).Finite := by
  classical
  have := Fintype.ofFinite τ
  let R := convergent (Option τ) 𝕜
  let A := convergent τ 𝕜
  let y : R := ⟨X none, X_mem_convergent none⟩
  let I : Ideal R := (maximalIdeal A).map (algebraMap A R)
  let _ : Algebra R B := φ.toAlgebra
  have hfin : Module.Finite R B := hφ
  let f : Module.End R B := LinearMap.mulLeft R (φ y ^ N)
  have hf : LinearMap.range f ≤ I • (⊤ : Submodule R B) := by
    rintro _ ⟨b, rfl⟩
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    rw [← Ideal.map_map] at hN
    exact Ideal.mul_mem_right _ _ hN
  obtain ⟨p, hpm, -, hpc, hp⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero _ f I hf
  let P : R := p.eval (y ^ N)
  have hP : φ P = 0 := by
    have h := congrArg (fun g : Module.End R B ↦ g 1) hp
    have h' : Polynomial.aeval f p 1 = φ P := by
      have hmap : ∀ q : R[X], Polynomial.aeval f q 1 = φ (q.eval (y ^ N)) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q q' hq hq' =>
          rw [map_add, LinearMap.add_apply, hq, hq', Polynomial.eval_add, map_add]
        | monomial k a =>
          rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, map_pow]
          have hk : ∀ k : ℕ, (f ^ k) 1 = (φ y ^ N) ^ k := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, ← pow_succ']
          change φ a * (f ^ k) 1 = _
          rw [hk]
      exact hmap p
    exact h'.symm.trans h
  -- modulo `z`, `P` is a power of `y`
  let ev : R →+* MvPowerSeries Unit 𝕜 :=
    (restrictY (τ := τ) (R := 𝕜)).toRingHom.comp (convergent (Option τ) 𝕜).val.toRingHom
  have hevI : ∀ a ∈ I, ev a = 0 := by
    have hle : I ≤ RingHom.ker ev := by
      refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change restrictY (rename someEmb a.1) = 0
      have ha0 : constantCoeff a.1 = 0 := mem_maximalIdeal_convergent_iff.mp ha
      refine MvPowerSeries.ext fun j ↦ ?_
      rw [eq_single_unit j, coeff_restrictY, coeff_rename_some, coeff_zero]
      split_ifs with hj
      · rw [Finsupp.single_eq_same] at hj
        rw [hj, Finsupp.single_zero, Finsupp.some_zero]
        exact ha0
      · rfl
    exact fun a ha ↦ RingHom.mem_ker.mp (hle ha)
  have hevP : ev P = (X () : MvPowerSeries Unit 𝕜) ^ (N * p.natDegree) := by
    have hy : ev y = X () := by
      change restrictY (X none) = _
      refine MvPowerSeries.ext fun j ↦ ?_
      rw [eq_single_unit j, coeff_restrictY, coeff_X, coeff_X]
      simp [(Finsupp.single_injective (none : Option τ)).eq_iff]
    have h1 : ev P = (p.map ev).eval (ev y ^ N) := by
      rw [← map_pow, Polynomial.eval_map_apply]
    have h2 : p.map ev = Polynomial.X ^ p.natDegree := by
      refine Polynomial.ext fun k ↦ ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
      split_ifs with hk
      · rw [hk, hpm.coeff_natDegree, map_one]
      · rcases lt_or_gt_of_ne hk with h | h
        · have hmem := hpc k
          exact hevI _ (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt h) hmem)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero]
    rw [h1, h2, Polynomial.eval_pow, Polynomial.eval_X, hy, pow_mul]
  have hreg : IsRegularOfOrder (N * p.natDegree) P.1 := by
    have hc (j : ℕ) : coeff (Finsupp.single none j) P.1 =
        if j = N * p.natDegree then 1 else 0 := by
      rw [← coeff_restrictY]
      change coeff (Finsupp.single () j) (ev P) = _
      rw [hevP, coeff_X_pow]
      simp
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [hc, ite_eq_right hj.ne]
    · rw [hc, ite_eq_left rfl]
      exact one_ne_zero
  have hquot := module_finite_quotient P hreg
  -- `φ` factors through `𝕜{z, y}/(P)`
  let φ' : R ⧸ Ideal.span {P} →+* B := Ideal.Quotient.lift _ φ fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hP, mul_zero]
  have hφ' : φ'.Finite := by
    refine RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (Ideal.span {P})) ?_
    rwa [Ideal.Quotient.lift_comp_mk]
  have h := hφ'.comp (show (algebraMap A (R ⧸ Ideal.span {P})).Finite from
    (RingHom.finite_algebraMap).mpr hquot)
  exact h

end MvPowerSeries

namespace AnalyticGeometry

open MvPowerSeries

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {z : E} {B : Type} [CommRing B]
  (q : (analyticPresheaf 𝕜 E).stalk z →+* B)

omit [CompleteSpace 𝕜] in
/-- The germ at `z` of `F ∘ (Ψ, ζ)`. -/
private lemma analyticAt_comp_prodMk {τ : Type} [Fintype τ] {k : ℕ} {Ψ : E → τ → 𝕜}
    (hΨ : AnalyticAt 𝕜 Ψ z) {ζ : Fin k → E → 𝕜} (hζ : ∀ i, AnalyticAt 𝕜 (ζ i) z)
    {F : (τ → 𝕜) × (Fin k → 𝕜) → 𝕜} (hF : AnalyticAt 𝕜 F (Ψ z, fun i ↦ ζ i z)) :
    AnalyticAt 𝕜 (fun w ↦ F (Ψ w, fun i ↦ ζ i w)) z :=
  AnalyticAt.comp (f := fun w ↦ (Ψ w, fun i ↦ ζ i w)) hF (hΨ.prod (AnalyticAt.pi hζ))

omit [CompleteSpace 𝕜] in
/-- The variables of `Ψ'` without the last one. -/
private lemma analyticAt_base_comp {τ : Type} [Fintype τ] {Ψ' : E → Option τ → 𝕜}
    (hΨ' : AnalyticAt 𝕜 Ψ' z) : AnalyticAt 𝕜 (baseCoordinates ∘ Ψ') z :=
  (analyticAt_baseCoordinates (Ψ' z)).comp hΨ'

private lemma comp_stalkPullback_base {τ : Type} [Fintype τ] {Ψ' : E → Option τ → 𝕜}
    (hΨ' : AnalyticAt 𝕜 Ψ' z) (t : (analyticPresheaf 𝕜 (τ → 𝕜)).stalk (baseCoordinates (Ψ' z))) :
    stalkPullback Ψ' hΨ' (baseStalkPullback (Ψ' z) t) =
      stalkPullback (baseCoordinates ∘ Ψ') (analyticAt_base_comp hΨ') t :=
  stalkPullback_comp baseCoordinates Ψ' hΨ' (analyticAt_baseCoordinates (Ψ' z)) t

private lemma map_maximalIdeal_base_le {τ : Type} [Fintype τ] {Ψ' : E → Option τ → 𝕜}
    (hΨ' : AnalyticAt 𝕜 Ψ' z) :
    (maximalIdeal ((analyticPresheaf 𝕜 (τ → 𝕜)).stalk (baseCoordinates (Ψ' z)))).map
        (q.comp (stalkPullback (baseCoordinates ∘ Ψ') (analyticAt_base_comp hΨ'))) ≤
      (maximalIdeal ((analyticPresheaf 𝕜 (Option τ → 𝕜)).stalk (Ψ' z))).map
        (q.comp (stalkPullback Ψ' hΨ')) := by
  refine Ideal.map_le_iff_le_comap.mpr fun t ht ↦ ?_
  have h : baseStalkPullback (Ψ' z) t ∈
      maximalIdeal ((analyticPresheaf 𝕜 (Option τ → 𝕜)).stalk (Ψ' z)) := by
    rw [mem_maximalIdeal_stalk_iff]
    exact (evalStalk_stalkPullback baseCoordinates (analyticAt_baseCoordinates (Ψ' z)) t).trans
      ((mem_maximalIdeal_stalk_iff t).mp ht)
  have h' := Ideal.mem_map_of_mem (q.comp (stalkPullback Ψ' hΨ')) h
  rw [RingHom.comp_apply, comp_stalkPullback_base] at h'
  exact h'

/-- Removing one variable, for germs. -/
private theorem finite_base_comp {τ : Type} [Fintype τ] {Ψ' : E → Option τ → 𝕜}
    (hΨ' : AnalyticAt 𝕜 Ψ' z) (hfin : (q.comp (stalkPullback Ψ' hΨ')).Finite) {ζ : E → 𝕜}
    (hζ : AnalyticAt 𝕜 ζ z) (hζΨ : ∀ w, Ψ' w none = ζ w) (N : ℕ)
    (hN : q (germOf (fun w ↦ ζ w - ζ z) (hζ.sub analyticAt_const)) ^ N ∈
      (maximalIdeal ((analyticPresheaf 𝕜 (τ → 𝕜)).stalk (baseCoordinates (Ψ' z)))).map
        (q.comp (stalkPullback (baseCoordinates ∘ Ψ') (analyticAt_base_comp hΨ')))) :
    (q.comp (stalkPullback (baseCoordinates ∘ Ψ') (analyticAt_base_comp hΨ'))).Finite := by
  let e' := convergentStalkEquiv (𝕜 := 𝕜) (Ψ' z)
  let e := convergentStalkEquiv (𝕜 := 𝕜) (baseCoordinates (Ψ' z))
  let φ₀ := q.comp (stalkPullback (baseCoordinates ∘ Ψ') (analyticAt_base_comp hΨ'))
  let φ : convergent (Option τ) 𝕜 →+* B := (q.comp (stalkPullback Ψ' hΨ')).comp e'.toRingHom
  have hφ : φ.Finite := hfin.comp (RingHom.Finite.of_surjective _ e'.surjective)
  have hφe : φ.comp (algebraMap (convergent τ 𝕜) (convergent (Option τ) 𝕜)) =
      φ₀.comp e.toRingHom := by
    refine RingHom.ext fun f ↦ ?_
    change q (stalkPullback Ψ' hΨ' (convergentStalkEquiv (Ψ' z) (renameSomeHom f))) =
      q (stalkPullback (baseCoordinates ∘ Ψ') (analyticAt_base_comp hΨ')
        (convergentStalkEquiv (baseCoordinates (Ψ' z)) f))
    rw [← baseStalkPullback_convergentStalkEquiv, comp_stalkPullback_base]
  have hm : maximalIdeal ((analyticPresheaf 𝕜 (τ → 𝕜)).stalk (baseCoordinates (Ψ' z))) ≤
      (maximalIdeal (convergent τ 𝕜)).map e.toRingHom := by
    intro t ht
    obtain ⟨f, rfl⟩ := e.surjective t
    exact Ideal.mem_map_of_mem e.toRingHom
      ((convergentStalkEquiv_mem_maximalIdeal_iff (baseCoordinates (Ψ' z)) f).mp ht)
  have hy : φ ⟨X none, X_mem_convergent none⟩ =
      q (germOf (fun w ↦ ζ w - ζ z) (hζ.sub analyticAt_const)) := by
    change q (stalkPullback Ψ' hΨ' (convergentToStalk (Ψ' z) _)) = _
    rw [convergentToStalk_apply, stalkPullback_germOf]
    refine congrArg q (germOf_congr _ (Eventually.of_forall fun w ↦ ?_))
    simp [tsumEval_X, hζΨ]
  have hstep := finite_comp_algebraMap_option φ hφ N (by
    rw [hy, hφe, ← Ideal.map_map]
    exact Ideal.map_mono hm hN)
  rw [hφe] at hstep
  have hback := hstep.comp (RingHom.Finite.of_surjective e.symm.toRingHom e.symm.surjective)
  have heq : (φ₀.comp e.toRingHom).comp e.symm.toRingHom = φ₀ := RingHom.ext fun t ↦ by
    change φ₀ (e (e.symm t)) = _
    rw [RingEquiv.apply_symm_apply]
  rwa [heq] at hback

/-- The finiteness theorem, by induction on the number of variables to remove. `Ψ` gives the
variables that are kept, and `ζ` those to remove. Every element of `B` is an analytic function of
all of them, and the variables `ζ` minus their values are nilpotent modulo the maximal ideal of the
variables `Ψ`. -/
private theorem finite_comp_stalkPullback_aux (k : ℕ) : ∀ (τ : Type) [Fintype τ] (Ψ : E → τ → 𝕜)
    (hΨ : AnalyticAt 𝕜 Ψ z) (ζ : Fin k → E → 𝕜) (hζ : ∀ i, AnalyticAt 𝕜 (ζ i) z)
    (_ : ∀ b : B, ∃ (F : (τ → 𝕜) × (Fin k → 𝕜) → 𝕜)
      (hF : AnalyticAt 𝕜 F (Ψ z, fun i ↦ ζ i z)),
      q (germOf _ (analyticAt_comp_prodMk hΨ hζ hF)) = b)
    (_ : ∀ i, ∃ N : ℕ, q (germOf (fun w ↦ ζ i w - ζ i z) ((hζ i).sub analyticAt_const)) ^ N ∈
      (maximalIdeal ((analyticPresheaf 𝕜 (τ → 𝕜)).stalk (Ψ z))).map
        (q.comp (stalkPullback Ψ hΨ))),
    (q.comp (stalkPullback Ψ hΨ)).Finite := by
  induction k with
  | zero =>
    intro τ _ Ψ hΨ ζ hζ hsurj _
    refine RingHom.Finite.of_surjective _ fun b ↦ ?_
    obtain ⟨F, hF, rfl⟩ := hsurj b
    let G : (τ → 𝕜) → 𝕜 := fun v ↦ F (v, fun i ↦ ζ i z)
    have hG : AnalyticAt 𝕜 G (Ψ z) :=
      AnalyticAt.comp (f := fun v : τ → 𝕜 ↦ (v, fun i ↦ ζ i z)) hF
        (analyticAt_id.prod analyticAt_const)
    refine ⟨germOf G hG, ?_⟩
    rw [RingHom.comp_apply, stalkPullback_germOf]
    refine congrArg q (germOf_congr _ (Eventually.of_forall fun w ↦ ?_))
    change F _ = F _
    congr 2
    exact funext fun i ↦ i.elim0
  | succ k ih =>
    intro τ _ Ψ hΨ ζ hζ hsurj hnil
    obtain ⟨Ψ', hΨ'0, rfl⟩ : ∃ Ψ' : E → Option τ → 𝕜,
        (∀ w, Ψ' w none = ζ 0 w) ∧ baseCoordinates ∘ Ψ' = Ψ :=
      ⟨fun w o ↦ o.elim (ζ 0 w) (Ψ w), fun w ↦ rfl, rfl⟩
    have hΨ' : AnalyticAt 𝕜 Ψ' z := AnalyticAt.pi fun o ↦ by
      rcases o with _ | t
      · exact (hζ 0).congr (Eventually.of_forall fun w ↦ (hΨ'0 w).symm)
      · exact analyticAt_pi_iff.mp hΨ t
    have hfin' : (q.comp (stalkPullback Ψ' hΨ')).Finite := by
      refine ih (Option τ) Ψ' hΨ' (fun i ↦ ζ i.succ) (fun i ↦ hζ i.succ) (fun b ↦ ?_) fun i ↦ ?_
      · obtain ⟨F, hF, rfl⟩ := hsurj b
        let L : (Option τ → 𝕜) × (Fin k → 𝕜) → (τ → 𝕜) × (Fin (k + 1) → 𝕜) :=
          fun p ↦ (fun t ↦ p.1 (some t), Fin.cons (p.1 none) p.2)
        have hL : AnalyticAt 𝕜 L (Ψ' z, fun i ↦ ζ i.succ z) := by
          refine AnalyticAt.prod (AnalyticAt.pi fun t ↦ ?_) (AnalyticAt.pi fun i ↦ ?_)
          · exact analyticAt_pi_iff.mp analyticAt_fst (some t)
          · refine Fin.cases ?_ (fun j ↦ ?_) i
            · exact analyticAt_pi_iff.mp analyticAt_fst none
            · exact analyticAt_pi_iff.mp analyticAt_snd j
        have hLw (w : E) : L (Ψ' w, fun i ↦ ζ i.succ w) =
            ((baseCoordinates ∘ Ψ') w, fun i ↦ ζ i w) := by
          refine Prod.ext rfl (funext fun i ↦ ?_)
          refine Fin.cases (hΨ'0 w) (fun j ↦ rfl) i
        refine ⟨F ∘ L, AnalyticAt.comp (by rw [hLw]; exact hF) hL, ?_⟩
        refine congrArg q (germOf_congr _ (Eventually.of_forall fun w ↦ ?_))
        change F (L _) = F _
        rw [hLw]
      · obtain ⟨N, hN⟩ := hnil i.succ
        exact ⟨N, map_maximalIdeal_base_le q hΨ' hN⟩
    obtain ⟨N, hN⟩ := hnil 0
    exact finite_base_comp q hΨ' hfin' (hζ 0) hΨ'0 N hN

/-- **The finiteness theorem for analytic algebras** (quasi-finite implies finite): let `B` be a
quotient of the ring of germs at `z ∈ 𝕜ⁿ`, and `Ψ : 𝕜ⁿ → 𝕜^τ` analytic at `z`. If the coordinates of
`𝕜ⁿ` minus their values at `z` are nilpotent in `B / 𝔪 B`, where `𝔪` is the maximal ideal of the
germs at `Ψ(z)`, then `B` is a finite module over the germs at `Ψ(z)`. -/
theorem finite_comp_stalkPullback {n : ℕ} {z : Fin n → 𝕜}
    (q : (analyticPresheaf 𝕜 (Fin n → 𝕜)).stalk z →+* B) (hq : Function.Surjective q)
    {τ : Type} [Fintype τ] (Ψ : (Fin n → 𝕜) → τ → 𝕜) (hΨ : AnalyticAt 𝕜 Ψ z)
    (hnil : ∀ i, ∃ N : ℕ, q (germOf (fun w ↦ w i - z i)
        ((MvPowerSeries.analyticAt_apply i z).sub analyticAt_const)) ^ N ∈
      (maximalIdeal ((analyticPresheaf 𝕜 (τ → 𝕜)).stalk (Ψ z))).map
        (q.comp (stalkPullback Ψ hΨ))) :
    (q.comp (stalkPullback Ψ hΨ)).Finite := by
  refine finite_comp_stalkPullback_aux q n τ Ψ hΨ (fun i w ↦ w i)
    (fun i ↦ MvPowerSeries.analyticAt_apply i z) (fun b ↦ ?_) hnil
  obtain ⟨t, rfl⟩ := hq b
  obtain ⟨F, hF, rfl⟩ := exists_germOf_eq t
  exact ⟨fun p ↦ F p.2, AnalyticAt.comp (f := fun p : (τ → 𝕜) × (Fin n → 𝕜) ↦ p.2) hF
    analyticAt_snd, rfl⟩

end AnalyticGeometry
