/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.RemovableSingularities
import SGA.SGA1.ExposeXII.SheetPolynomial
import SGA.SGA1.ExposeXII.SimpleRoot

/-!
# Closed sets that are the zeros of a monic polynomial

Let `S` be a closed set of points `(z, w)` with `z ∈ Δ ⊆ ℂᵉ` and `|w| < ε`. Near each `z₀ ∈ Δ`, assume that the points of `S` are roots of a monic
polynomial in `w`, whose coefficients are holomorphic functions of `z`. Assume that `S` is *rigid* (`RigidIn`):

* if `S` lies near a point in the graph of a holomorphic function `w = φ(z)`, then it is the graph near the point;
* if `S` lies near a point over the zeros of a holomorphic function `D(z) ≠ 0`, then it contains the vertical line near the point.

Then `S` is the set of roots of one monic polynomial whose coefficients are holomorphic on `Δ` (`exists_polynomial_of_rigid`). This is used for the set where
a finite covering of an open subset of `ℂᵈ` ramifies.
-/

noncomputable section

open Topology Polynomial Set Filter AnalyticGeometry

namespace SGA.SGA1.ExposeXII.RootSets

open SquarefreeFamily SheetSeparation

variable {e n : ℕ}

/-- The two ways in which a set is rigid (see the module docstring), at the points of `O`. -/
structure RigidIn (S O : Set ((Fin e → ℂ) × ℂ)) : Prop where
  graph : ∀ (z₀ : Fin e → ℂ) (φ : (Fin e → ℂ) → ℂ), AnalyticAt ℂ φ z₀ → (z₀, φ z₀) ∈ O → (z₀, φ z₀) ∈ S →
    (∀ᶠ x in 𝓝 (z₀, φ z₀), x ∈ S → x.2 = φ x.1) → ∀ᶠ z in 𝓝 z₀, (z, φ z) ∈ S
  vertical : ∀ (z₀ : Fin e → ℂ) (w₀ : ℂ) (D : (Fin e → ℂ) → ℂ), AnalyticAt ℂ D z₀ → (∃ᶠ z in 𝓝 z₀, D z ≠ 0) → (z₀, w₀) ∈ O →
    (∀ᶠ x in 𝓝 (z₀, w₀), x ∈ S → D x.1 = 0) → (∃ᶠ w in 𝓝 w₀, (z₀, w) ∉ S) → (z₀, w₀) ∉ S

lemma differentiable_coeff_poly (k : ℕ) : Differentiable ℂ fun c : Fin n → ℂ ↦ (poly c).coeff k := by
  simp only [coeff_poly]
  split_ifs with h1 h2
  · exact differentiable_apply _
  · exact differentiable_const _
  · exact differentiable_const _

/-- A function that is differentiable at all points near a given point is analytic there. -/
lemma analyticAt_of_eventually_differentiableAt {f : (Fin e → ℂ) → ℂ} {z₁ : Fin e → ℂ} (h : ∀ᶠ z in 𝓝 z₁, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ f z₁ := by
  obtain ⟨U, hU, hUo, hz⟩ := mem_nhds_iff.mp h
  exact analyticAt_of_differentiableOn hUo (fun z hz ↦ (hU hz).differentiableWithinAt) hz

/-- Near a point where a monic polynomial is squarefree, its roots are holomorphic functions. -/
lemma exists_local_roots {c : (Fin e → ℂ) → Fin n → ℂ} {z₁ : Fin e → ℂ} (hc : AnalyticAt ℂ c z₁) (hs : (poly (c z₁)).Separable) :
    ∃ r : ℂ → (Fin e → ℂ) → ℂ, (∀ t, (poly (c z₁)).IsRoot t → AnalyticAt ℂ (r t) z₁ ∧ r t z₁ = t ∧
      ∃ V ∈ 𝓝 t, ∀ᶠ z in 𝓝 z₁, ∀ x ∈ V, (poly (c z)).IsRoot x ↔ r t z = x) ∧
      ∀ᶠ z in 𝓝 z₁, ∀ x, (poly (c z)).IsRoot x ↔ ∃ t, (poly (c z₁)).IsRoot t ∧ r t z = x := by
  classical
  have hroot (t : ℂ) : ∃ r : (Fin e → ℂ) → ℂ, (poly (c z₁)).IsRoot t → AnalyticAt ℂ r z₁ ∧ r z₁ = t ∧
      ∃ V ∈ 𝓝 t, ∀ᶠ z in 𝓝 z₁, ∀ x ∈ V, (poly (c z)).IsRoot x ↔ r z = x := by
    by_cases ht : (poly (c z₁)).IsRoot t
    swap
    · exact ⟨0, fun h ↦ (ht h).elim⟩
    have hder : (poly (c z₁)).derivative.eval t ≠ 0 := by
      intro h0
      exact hs.eval₂_derivative_ne_zero (RingHom.id ℂ) ht h0
    obtain ⟨U, V, hU, hV, hcU, htV, r, hrc, hrV, hr⟩ := exists_continuousOn_simpleRoot (fun c : Fin n → ℂ ↦ poly c) monic_poly natDegree_poly
      continuous_coeff_poly ht hder
    have hcU' : ∀ᶠ z in 𝓝 z₁, c z ∈ U := hc.continuousAt.eventually (hU.mem_nhds hcU)
    refine ⟨fun z ↦ r (c z), fun _ ↦ ⟨?_, (hr _ hcU t htV).mp ht, V, hV.mem_nhds htV, ?_⟩⟩
    · have hsep : ∀ᶠ z in 𝓝 z₁, (poly (c z)).Separable := hc.continuousAt.eventually (isOpen_separable.mem_nhds hs)
      refine analyticAt_of_eventually_differentiableAt ?_
      filter_upwards [hc.eventually_analyticAt, hsep, hcU'.eventually_nhds] with z hz hzs hzU
      have hzU' : c z ∈ U := hzU.self_of_nhds
      have hcont : ContinuousAt (fun z ↦ r (c z)) z :=
        ContinuousAt.comp (g := r) (hrc.continuousAt (hU.mem_nhds hzU')) hz.continuousAt
      have hrt : ∀ᶠ z' in 𝓝 z, (poly (c z')).IsRoot (r (c z')) := by
        filter_upwards [hzU] with z' hz'
        exact (hr _ hz' _ (hrV hz')).mpr rfl
      refine differentiableAt_of_simpleRoot (n := n + 1) (a := fun i z ↦ (poly (c z)).coeff i) (fun i ↦ ?_) hcont ?_ ?_
      · exact (differentiable_coeff_poly i).differentiableAt.comp z hz.differentiableAt
      · filter_upwards [hrt] with z' hz'
        have h1 := hz'
        rw [IsRoot.def, eval_eq_sum_range, natDegree_poly] at h1
        exact h1
      · have h1 : (poly (c z)).derivative.eval (r (c z)) ≠ 0 := fun h0 ↦
          hzs.eval₂_derivative_ne_zero (RingHom.id ℂ) hrt.self_of_nhds h0
        rw [derivative_eval, sum_over_range' _ (fun i ↦ by simp) (n + 1) (by rw [natDegree_poly]; omega)] at h1
        simpa only [mul_assoc] using h1
    · filter_upwards [hcU'] with z hz x hx
      exact hr _ hz x hx
  choose r hr using hroot
  refine ⟨r, hr, ?_⟩
  -- all roots
  let J := (poly (c z₁)).roots.toFinset
  have hJ (t : ℂ) : t ∈ J ↔ (poly (c z₁)).IsRoot t := by
    rw [Multiset.mem_toFinset, mem_roots (monic_poly _).ne_zero]
  have hJcard : J.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree, natDegree_poly]
  have hrj : ∀ᶠ z in 𝓝 z₁, ∀ t ∈ J, (poly (c z)).IsRoot (r t z) := by
    rw [Filter.eventually_all_finset]
    intro t ht
    obtain ⟨hra, hrt, V, hV, hVr⟩ := hr t ((hJ t).mp ht)
    have h1 : ∀ᶠ z in 𝓝 z₁, r t z ∈ V := hra.continuousAt.eventually (by rw [hrt]; exact hV)
    filter_upwards [hVr, h1] with z hz hz'
    exact (hz _ hz').mpr rfl
  have hinj : ∀ᶠ z in 𝓝 z₁, ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' → r t z ≠ r t' z := by
    rw [Filter.eventually_all_finset]
    intro t ht
    rw [Filter.eventually_all_finset]
    intro t' ht'
    obtain ⟨hra, hrt, -⟩ := hr t ((hJ t).mp ht)
    obtain ⟨hra', hrt', -⟩ := hr t' ((hJ t').mp ht')
    by_cases htt : t = t'
    · exact Eventually.of_forall fun z h ↦ (h htt).elim
    · have h0 : r t z₁ - r t' z₁ ≠ 0 := by
        rw [hrt, hrt']
        exact sub_ne_zero.mpr htt
      filter_upwards [(hra.continuousAt.sub hra'.continuousAt).eventually_ne h0] with z hz _ using sub_ne_zero.mp hz
  filter_upwards [hrj, hinj] with z hz hz' x
  constructor
  · intro hx
    have himg : J.image (fun t ↦ r t z) = (poly (c z)).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots (monic_poly _).ne_zero]
        exact hz t ht
      · rw [Finset.card_image_of_injOn (fun t ht t' ht' h ↦ by
          by_contra hne
          exact hz' t ht t' ht' hne h), hJcard]
        refine (Multiset.toFinset_card_le _).trans ?_
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_poly]
    have hxr : x ∈ (poly (c z)).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (monic_poly _).ne_zero]
      exact hx
    rw [← himg] at hxr
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxr
    exact ⟨t, (hJ t).mp ht, htx⟩
  · rintro ⟨t, ht, rfl⟩
    exact hz t ((hJ t).mpr ht)

/-- A polynomial with few small roots: its coefficients are bounded. -/
lemma norm_coeff_prod_le_pow {T : Finset ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hT : ∀ w ∈ T, ‖w‖ ≤ ε) {N : ℕ} (hN : T.card ≤ N) (k : ℕ) :
    ‖(∏ w ∈ T, (Polynomial.X - C w)).coeff k‖ ≤ (1 + ε) ^ N := by
  refine (norm_coeff_prod_X_sub_C_le T (fun w ↦ w) k).trans ?_
  calc ∏ w ∈ T, (1 + ‖w‖) ≤ ∏ _w ∈ T, (1 + ε) := Finset.prod_le_prod (fun _ _ ↦ by positivity) fun w hw ↦ by linarith [hT w hw]
    _ = (1 + ε) ^ T.card := by rw [Finset.prod_const]
    _ ≤ (1 + ε) ^ N := pow_le_pow_right₀ (by linarith) hN

/-- The local condition: near `z₀` the points of `S` are roots of a monic polynomial, which is squarefree for many `z`. -/
def HasLocalPolynomial (S : Set ((Fin e → ℂ) × ℂ)) (ε : ℝ) (z₀ : Fin e → ℂ) : Prop :=
  ∃ (n : ℕ) (c : (Fin e → ℂ) → Fin n → ℂ), AnalyticAt ℂ c z₀ ∧ (∃ᶠ z in 𝓝 z₀, (poly (c z)).Separable) ∧
    ∀ᶠ z in 𝓝 z₀, ∀ w, ‖w‖ < ε → (z, w) ∈ S → (poly (c z)).IsRoot w

/-- The same, with a polynomial that is squarefree at the point. -/
def HasSquarefreePolynomial (S : Set ((Fin e → ℂ) × ℂ)) (ε : ℝ) (z₀ : Fin e → ℂ) : Prop :=
  ∃ (n : ℕ) (c : (Fin e → ℂ) → Fin n → ℂ), AnalyticAt ℂ c z₀ ∧ (poly (c z₀)).Separable ∧
    ∀ᶠ z in 𝓝 z₀, ∀ w, ‖w‖ < ε → (z, w) ∈ S → (poly (c z)).IsRoot w

variable {S O : Set ((Fin e → ℂ) × ℂ)} {ε r : ℝ} {Δ : Set (Fin e → ℂ)}

/-- The fibre of `S`. -/
def fib (S : Set ((Fin e → ℂ) × ℂ)) (ε : ℝ) (z : Fin e → ℂ) : Set ℂ := {w | ‖w‖ < ε ∧ (z, w) ∈ S}

lemma HasLocalPolynomial.finite_fib {z₀ : Fin e → ℂ} (h : HasLocalPolynomial S ε z₀) :
    ∃ N : ℕ, ∀ᶠ z in 𝓝 z₀, (fib S ε z).Finite ∧ ∀ hf : (fib S ε z).Finite, hf.toFinset.card ≤ N := by
  classical
  obtain ⟨n, c, hc, hsep, hS⟩ := h
  refine ⟨n, hS.mono fun z hz ↦ ?_⟩
  have hsub : fib S ε z ⊆ (poly (c z)).roots.toFinset := fun w hw ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (monic_poly _).ne_zero]
    exact hz w hw.1 hw.2
  refine ⟨(Finset.finite_toSet _).subset hsub, fun hf ↦ ?_⟩
  have h1 : hf.toFinset ⊆ (poly (c z)).roots.toFinset := fun w hw ↦ hsub (hf.mem_toFinset.mp hw)
  refine (Finset.card_le_card h1).trans ((Multiset.toFinset_card_le _).trans ?_)
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_poly]

open Classical in
/-- The polynomial whose roots are the points of the fibre. -/
def fibPoly (S : Set ((Fin e → ℂ) × ℂ)) (ε : ℝ) (z : Fin e → ℂ) : ℂ[X] :=
  if h : (fib S ε z).Finite then ∏ w ∈ h.toFinset, (Polynomial.X - C w) else 1

lemma fibPoly_eq {z : Fin e → ℂ} (h : (fib S ε z).Finite) : fibPoly S ε z = ∏ w ∈ h.toFinset, (Polynomial.X - C w) := dite_eq_left h

lemma monic_fibPoly (z : Fin e → ℂ) : (fibPoly S ε z).Monic := by
  rw [fibPoly]
  split_ifs
  · exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  · exact monic_one

/-- The structure of `S` near a point where the polynomial is squarefree: the polynomial of the fibre has holomorphic coefficients, and a constant degree. -/
lemma HasSquarefreePolynomial.fibPoly (hS : RigidIn S O) (hcl : ∀ x ∈ O, x ∉ S → ∀ᶠ y in 𝓝 x, y ∉ S) {z₁ : Fin e → ℂ}
    (hO : ∀ᶠ z in 𝓝 z₁, ∀ w, ‖w‖ < ε → (z, w) ∈ O) (hrε : r < ε) (hr : ∀ᶠ z in 𝓝 z₁, ∀ w, ‖w‖ < ε → (z, w) ∈ S → ‖w‖ ≤ r)
    (h : HasSquarefreePolynomial S ε z₁) :
    (fib S ε z₁).Finite ∧ (∀ k, DifferentiableAt ℂ (fun z ↦ (RootSets.fibPoly S ε z).coeff k) z₁) ∧
      ∀ᶠ z in 𝓝 z₁, (RootSets.fibPoly S ε z).natDegree = (RootSets.fibPoly S ε z₁).natDegree := by
  classical
  obtain ⟨n, c, hc, hs, hSc⟩ := h
  obtain ⟨ρ, hρ, hall⟩ := exists_local_roots hc hs
  let J := (poly (c z₁)).roots.toFinset
  have hJ (t : ℂ) : t ∈ J ↔ (poly (c z₁)).IsRoot t := by
    rw [Multiset.mem_toFinset, mem_roots (monic_poly _).ne_zero]
  let I := J.filter fun t ↦ ‖t‖ < ε ∧ (z₁, t) ∈ S
  have hρt {t : ℂ} (ht : t ∈ J) : Tendsto (fun z ↦ (z, ρ t z)) (𝓝 z₁) (𝓝 (z₁, t)) := by
    obtain ⟨hra, hrt, -⟩ := hρ t ((hJ t).mp ht)
    have h1 := (continuousAt_id.prodMk hra.continuousAt).tendsto
    rw [hrt] at h1
    exact h1
  -- which roots belong to `S`
  have hmem : ∀ᶠ z in 𝓝 z₁, ∀ t ∈ J, (‖ρ t z‖ < ε ∧ (z, ρ t z) ∈ S) ↔ t ∈ I := by
    rw [Filter.eventually_all_finset]
    intro t ht
    obtain ⟨hra, hrt, V, hV, hVr⟩ := hρ t ((hJ t).mp ht)
    by_cases htε : ‖t‖ < ε
    · have htO : (z₁, t) ∈ O := hO.self_of_nhds t htε
      by_cases htS : (z₁, t) ∈ S
      · have htI : t ∈ I := Finset.mem_filter.mpr ⟨ht, htε, htS⟩
        have h1 : ∀ᶠ z in 𝓝 z₁, (z, ρ t z) ∈ S := by
          refine hS.graph z₁ (ρ t) hra (by rw [hrt]; exact htO) (by rw [hrt]; exact htS) ?_
          rw [hrt]
          have h2 : ∀ᶠ x in 𝓝 (z₁, t), x.2 ∈ V ∧ ‖x.2‖ < ε := by
            have h4 : ∀ᶠ w in 𝓝 t, w ∈ V ∧ ‖w‖ < ε :=
              Filter.inter_mem hV ((isOpen_lt continuous_norm continuous_const).mem_nhds htε)
            exact (continuousAt_snd (p := (z₁, t))).eventually h4
          have h3 := (continuousAt_fst (p := (z₁, t))).eventually (hVr.and hSc)
          filter_upwards [h2, h3] with x hx hx' hxS
          exact ((hx'.1 x.2 hx.1).mp (hx'.2 x.2 hx.2 hxS)).symm
        have h2 : ∀ᶠ z in 𝓝 z₁, ‖ρ t z‖ < ε := by
          refine (hra.continuousAt.norm).eventually_lt continuousAt_const ?_
          rw [hrt]
          exact htε
        filter_upwards [h1, h2] with z hz hz' using ⟨fun _ ↦ htI, fun _ ↦ ⟨hz', hz⟩⟩
      · have htI : t ∉ I := fun h ↦ htS (Finset.mem_filter.mp h).2.2
        filter_upwards [(hρt ht).eventually (hcl _ htO htS)] with z hz using ⟨fun h ↦ (hz h.2).elim, fun h ↦ (htI h).elim⟩
    · have htI : t ∉ I := fun h ↦ htε (Finset.mem_filter.mp h).2.1
      have h2 : ∀ᶠ z in 𝓝 z₁, r < ‖ρ t z‖ := by
        refine (continuousAt_const).eventually_lt hra.continuousAt.norm ?_
        rw [hrt]
        linarith
      filter_upwards [h2, hr] with z hz hz'
      exact ⟨fun h ↦ (not_le.mpr hz (hz' _ h.1 h.2)).elim, fun h ↦ (htI h).elim⟩
  have hinj : ∀ᶠ z in 𝓝 z₁, Set.InjOn (fun t ↦ ρ t z) J := by
    have h1 : ∀ᶠ z in 𝓝 z₁, ∀ t ∈ J, ∀ t' ∈ J, t ≠ t' → ρ t z ≠ ρ t' z := by
      rw [Filter.eventually_all_finset]
      intro t ht
      rw [Filter.eventually_all_finset]
      intro t' ht'
      obtain ⟨hra, hrt, -⟩ := hρ t ((hJ t).mp ht)
      obtain ⟨hra', hrt', -⟩ := hρ t' ((hJ t').mp ht')
      by_cases htt : t = t'
      · exact Eventually.of_forall fun z h ↦ (h htt).elim
      · have h0 : ρ t z₁ - ρ t' z₁ ≠ 0 := by
          rw [hrt, hrt']
          exact sub_ne_zero.mpr htt
        filter_upwards [(hra.continuousAt.sub hra'.continuousAt).eventually_ne h0] with z hz _ using sub_ne_zero.mp hz
    filter_upwards [h1] with z hz t ht t' ht' htt
    by_contra hne
    exact hz t ht t' ht' hne htt
  -- the fibres near the point
  have hfib : ∀ᶠ z in 𝓝 z₁, fib S ε z = (I.image fun t ↦ ρ t z : Finset ℂ) := by
    filter_upwards [hmem, hall, hSc] with z hz hz' hz''
    ext w
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨t, ht, rfl⟩ := (hz' w).mp (hz'' w hw.1 hw.2)
      exact ⟨t, (hz t ((hJ t).mpr ht)).mp hw, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact (hz t (Finset.mem_filter.mp ht).1).mpr ht
  have hpoly : ∀ᶠ z in 𝓝 z₁, RootSets.fibPoly S ε z = ∏ t ∈ I, (Polynomial.X - C (ρ t z)) := by
    filter_upwards [hfib, hinj] with z hz hz'
    have hf : (fib S ε z).Finite := by
      rw [hz]
      exact Finset.finite_toSet _
    have h1 : hf.toFinset = I.image fun t ↦ ρ t z := by
      ext w
      rw [hf.mem_toFinset, hz, Finset.mem_coe]
    rw [fibPoly_eq hf, h1, Finset.prod_image]
    intro t ht t' ht' htt
    exact hz' (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1 htt
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · rw [hfib.self_of_nhds]
    exact Finset.finite_toSet _
  · refine (differentiableAt_coeff_prod I (ρ := ρ) (fun t ht ↦ ?_) k).congr_of_eventuallyEq ?_
    · exact (hρ t ((hJ t).mp (Finset.mem_filter.mp ht).1)).1.differentiableAt
    · filter_upwards [hpoly] with z hz
      rw [hz]
  · filter_upwards [hpoly] with z hz
    rw [hz, hpoly.self_of_nhds, natDegree_finsetProd_X_sub_C_eq_card, natDegree_finsetProd_X_sub_C_eq_card]

/-- The points near which the polynomial can be chosen squarefree. -/
def good (S : Set ((Fin e → ℂ) × ℂ)) (ε : ℝ) : Set (Fin e → ℂ) := {z | HasSquarefreePolynomial S ε z}

lemma isOpen_good : IsOpen (good S ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨n, c, hc, hs, hS⟩
  have h1 : ∀ᶠ z' in 𝓝 z, (poly (c z')).Separable := hc.continuousAt.eventually (isOpen_separable.mem_nhds hs)
  filter_upwards [hc.eventually_analyticAt, h1, hS.eventually_nhds] with z' h1 h2 h3
  exact ⟨n, c, h1, h2, h3⟩

lemma HasLocalPolynomial.exists_disc {z₀ : Fin e → ℂ} (h : HasLocalPolynomial S ε z₀) :
    ∃ D : (Fin e → ℂ) → ℂ, AnalyticAt ℂ D z₀ ∧ (∃ᶠ z in 𝓝 z₀, D z ≠ 0) ∧ ∀ᶠ z in 𝓝 z₀, D z ≠ 0 → z ∈ good S ε := by
  obtain ⟨n, c, hc, hsep, hS⟩ := h
  refine ⟨fun z ↦ MvPolynomial.eval (c z) (disc n), ?_, hsep.mono fun z hz ↦ (eval_disc_ne_zero_iff (c z)).mpr hz, ?_⟩
  · have h1 : AnalyticAt ℂ (fun c : Fin n → ℂ ↦ MvPolynomial.eval c (disc n)) (c z₀) :=
      (AnalyticOnNhd.eval_mvPolynomial (disc n)) _ (Set.mem_univ _)
    exact AnalyticAt.comp (g := fun c : Fin n → ℂ ↦ MvPolynomial.eval c (disc n)) h1 hc
  · filter_upwards [hc.eventually_analyticAt, hS.eventually_nhds] with z h1 h2 hD
    exact ⟨n, c, h1, (eval_disc_ne_zero_iff (c z)).mp hD, h2⟩

/-- **A rigid closed set is the set of roots of a monic polynomial**, if it is so locally "up to more roots". -/
theorem exists_polynomial_of_rigid (hS : RigidIn S O) (hcl : ∀ x ∈ O, x ∉ S → ∀ᶠ y in 𝓝 x, y ∉ S) (hΔ : IsOpen Δ) (hΔc : IsPreconnected Δ)
    (hrε : r < ε) (hO : ∀ z ∈ Δ, ∀ w, ‖w‖ < ε → (z, w) ∈ O) (hr : ∀ z ∈ Δ, ∀ w, ‖w‖ < ε → (z, w) ∈ S → ‖w‖ ≤ r)
    (hloc : ∀ z ∈ Δ, HasLocalPolynomial S ε z) :
    ∃ (n : ℕ) (c : (Fin e → ℂ) → Fin n → ℂ), DifferentiableOn ℂ c Δ ∧ (∀ z ∈ Δ, ∀ w, (poly (c z)).IsRoot w ↔ ‖w‖ < ε ∧ (z, w) ∈ S) ∧
      ∀ z ∈ Δ, ∃ᶠ z' in 𝓝 z, (poly (c z')).Separable := by
  classical
  rcases Δ.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨0, fun _ ↦ 0, differentiableOn_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  let G : Set (Fin e → ℂ) := Δ ∩ good S ε
  have hG : IsOpen G := hΔ.inter isOpen_good
  have hOn (z) (hz : z ∈ Δ) : ∀ᶠ z' in 𝓝 z, ∀ w, ‖w‖ < ε → (z', w) ∈ O := by
    filter_upwards [hΔ.mem_nhds hz] with z' hz' using hO z' hz'
  have hrn (z) (hz : z ∈ Δ) : ∀ᶠ z' in 𝓝 z, ∀ w, ‖w‖ < ε → (z', w) ∈ S → ‖w‖ ≤ r := by
    filter_upwards [hΔ.mem_nhds hz] with z' hz' using hr z' hz'
  have hgood (z) (hz : z ∈ G) := HasSquarefreePolynomial.fibPoly hS hcl (hOn z hz.1) hrε (hrn z hz.1) hz.2
  have hdense (z) (hz : z ∈ Δ) : ∃ᶠ z' in 𝓝 z, z' ∈ G := by
    obtain ⟨D, -, hne, hDG⟩ := (hloc z hz).exists_disc
    exact (hne.and_eventually (hDG.and (hΔ.mem_nhds hz))).mono fun z' h ↦ ⟨h.2.2, h.2.1 h.1⟩
  -- extension of functions
  have hext (f : (Fin e → ℂ) → ℂ) (hf : ∀ z ∈ G, DifferentiableAt ℂ f z) (hfb : ∀ z ∈ Δ, ∃ B, ∀ᶠ z' in 𝓝 z, ‖f z'‖ ≤ B) :
      ∃ F, DifferentiableOn ℂ F Δ ∧ ∀ z ∈ G, F z = f z := by
    obtain ⟨F, hF, hFf⟩ := exists_extension_of_bounded (Δ := Δ) hG hf fun z₀ hz₀ ↦ by
      obtain ⟨D, hD, hne, hDG⟩ := (hloc z₀ hz₀).exists_disc
      obtain ⟨B, hB⟩ := hfb z₀ hz₀
      refine ⟨D, B, hD, hne, ?_⟩
      filter_upwards [hDG, hB, hΔ.mem_nhds hz₀] with z h1 h2 h3 h4 using ⟨⟨h3, h1 h4⟩, h2⟩
    exact ⟨F, hF, fun z hz ↦ hFf z hz.1 hz⟩
  have hε : ∀ z ∈ Δ, ∀ w ∈ fib S ε z, ‖w‖ ≤ |ε| := fun z hz w hw ↦ hw.1.le.trans (le_abs_self ε)
  have hbound (z) (hz : z ∈ Δ) : ∃ N : ℕ, ∀ᶠ z' in 𝓝 z, (fibPoly S ε z').natDegree ≤ N ∧ ∀ k, ‖(fibPoly S ε z').coeff k‖ ≤ (1 + |ε|) ^ N := by
    obtain ⟨N, hN⟩ := (hloc z hz).finite_fib
    refine ⟨N, ?_⟩
    filter_upwards [hN, hΔ.mem_nhds hz] with z' hz' hz'Δ
    rw [fibPoly_eq hz'.1]
    refine ⟨?_, fun k ↦ norm_coeff_prod_le_pow (abs_nonneg _) (fun w hw ↦ hε z' hz'Δ w (hz'.1.mem_toFinset.mp hw)) (hz'.2 hz'.1) k⟩
    rw [natDegree_finsetProd_X_sub_C_eq_card]
    exact hz'.2 hz'.1
  -- the degree is constant
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ z ∈ G, (fibPoly S ε z).natDegree = n := by
    obtain ⟨d, hd, hdG⟩ := hext (fun z ↦ ((fibPoly S ε z).natDegree : ℂ))
      (fun z hz ↦ (differentiableAt_const ((fibPoly S ε z).natDegree : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [(hgood z hz).2.2] with z' hz'
        rw [hz'])) (fun z hz ↦ by
        obtain ⟨N, hN⟩ := hbound z hz
        refine ⟨N, hN.mono fun z' hz' ↦ ?_⟩
        rw [Complex.norm_natCast]
        exact_mod_cast hz'.1)
    have hnear (z) (hz : z ∈ Δ) : ∀ᶠ z' in 𝓝 z, z' ∈ G → d z' = d z := by
      have hcd : ContinuousAt d z := (hd.differentiableAt (hΔ.mem_nhds hz)).continuousAt
      have h1 : ∀ᶠ z' in 𝓝 z, dist (d z') (d z) < 1 / 2 := hcd.eventually (Metric.ball_mem_nhds _ (by norm_num))
      -- the values on `G` are integers, and they are close to each other
      have h2 : ∀ᶠ z' in 𝓝 z, z' ∈ G → ∀ z'' , dist (d z'') (d z) < 1 / 2 → z'' ∈ G → d z'' = d z' := by
        filter_upwards [h1] with z' hz' hz'G z'' hz'' hz''G
        have h3 : dist (d z'') (d z') < 1 := by
          have := dist_triangle_right (d z'') (d z') (d z)
          linarith
        rw [hdG z'' hz''G, hdG z' hz'G] at h3 ⊢
        rw [Complex.dist_eq, ← Int.cast_natCast, ← Int.cast_natCast (n := (fibPoly S ε z').natDegree), ← Int.cast_sub, Complex.norm_intCast] at h3
        have h4 : |((fibPoly S ε z'').natDegree : ℤ) - (fibPoly S ε z').natDegree| < 1 := by exact_mod_cast h3
        have h5 := Int.abs_lt_one_iff.mp h4
        have h6 : (fibPoly S ε z'').natDegree = (fibPoly S ε z').natDegree := by omega
        rw [h6]
      filter_upwards [h2] with z' hz' hz'G
      by_contra hne
      have h3 : ∀ᶠ z'' in 𝓝 z, d z'' ≠ d z' := hcd.eventually_ne fun h ↦ hne h.symm
      obtain ⟨z'', ⟨hG'', h4⟩, h5⟩ := (((hdense z hz).and_eventually h1).and_eventually h3).exists
      exact h5 (hz' hz'G z'' h4 hG'')
    have hconst (z) (hz : z ∈ Δ) : ∀ᶠ z' in 𝓝 z, d z' = d z := by
      filter_upwards [(hnear z hz).eventually_nhds, hΔ.mem_nhds hz] with z' hz' hz'Δ
      by_contra hne
      have hcd : ContinuousAt d z' := (hd.differentiableAt (hΔ.mem_nhds hz'Δ)).continuousAt
      obtain ⟨z'', ⟨h1, h2⟩, h3⟩ := (((hdense z' hz'Δ).and_eventually hz').and_eventually (hcd.eventually_ne hne)).exists
      exact h3 (h2 h1)
    have hderiv : Set.EqOn (fderiv ℂ d) 0 Δ := fun z hz ↦ by
      have h1 : d =ᶠ[𝓝 z] fun _ ↦ d z := hconst z hz
      rw [h1.fderiv_eq]
      simp
    obtain ⟨z₁, hz₁⟩ := (hdense b hb).exists
    refine ⟨(fibPoly S ε z₁).natDegree, fun z hz ↦ ?_⟩
    have h1 := hΔ.is_const_of_fderiv_eq_zero hΔc hd hderiv hz.1 hz₁.1
    rw [hdG z hz, hdG z₁ hz₁] at h1
    exact_mod_cast h1
  -- the polynomial
  choose F hF hFG using fun k : Fin n ↦ hext (fun z ↦ (fibPoly S ε z).coeff k) (fun z hz ↦ (hgood z hz).2.1 k) fun z hz ↦ by
    obtain ⟨N, hN⟩ := hbound z hz
    exact ⟨_, hN.mono fun z' hz' ↦ hz'.2 k⟩
  let c : (Fin e → ℂ) → Fin n → ℂ := fun z k ↦ F k z
  have hc : DifferentiableOn ℂ c Δ := differentiableOn_pi.mpr hF
  have hcG (z) (hz : z ∈ G) : poly (c z) = fibPoly S ε z := by
    ext k
    rw [coeff_poly]
    split_ifs with h1 h2
    · exact hFG ⟨k, h1⟩ z hz
    · rw [h2, ← hn z hz]
      exact (monic_fibPoly z).coeff_natDegree.symm
    · exact (coeff_eq_zero_of_natDegree_lt (by rw [hn z hz]; omega)).symm
  have hrootG (z) (hz : z ∈ G) (w) : (poly (c z)).IsRoot w ↔ w ∈ fib S ε z := by
    rw [hcG z hz, fibPoly_eq (hgood z hz).1, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Set.Finite.mem_toFinset, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun h ↦ ⟨w, h, rfl⟩⟩
  have hevc (z) (hz : z ∈ Δ) (w : ℂ) : ContinuousAt (fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) (z, w) := by
    have h1 : (fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) = fun x ↦ x.2 ^ n + ∑ k, c x.1 k * x.2 ^ (k : ℕ) := by
      funext x
      rw [poly, eval_add, eval_pow, eval_X, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [h1]
    have h2 (k : Fin n) : ContinuousAt (fun x : (Fin e → ℂ) × ℂ ↦ c x.1 k) (z, w) := by
      have h3 : ContinuousAt (F k) z := ((hF k).differentiableAt (hΔ.mem_nhds hz)).continuousAt
      exact ContinuousAt.comp (g := F k) (f := fun x : (Fin e → ℂ) × ℂ ↦ x.1) h3 continuousAt_fst
    exact (continuousAt_snd.pow n).add (tendsto_finsetSum _ fun k _ ↦ (h2 k).mul (continuousAt_snd.pow _))
  refine ⟨n, c, hc, fun z₁ hz₁ w₁ ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩, fun z hz ↦ ?_⟩
  · -- a root lies in `S`, as `S` is closed
    by_contra hcon
    obtain ⟨η, hη, hηs⟩ : ∃ η > 0, ∀ᶠ z in 𝓝 z₁, ∀ w ∈ fib S ε z, η ≤ ‖w₁ - w‖ := by
      have h1 : ∀ᶠ x in 𝓝 (z₁, w₁), x.2 ∉ fib S ε x.1 := by
        by_cases hwε : ‖w₁‖ < ε
        · filter_upwards [hcl (z₁, w₁) (hO z₁ hz₁ w₁ hwε) fun h ↦ hcon ⟨hwε, h⟩] with x hx h using hx h.2
        · have h2 : ∀ᶠ x : (Fin e → ℂ) × ℂ in 𝓝 (z₁, w₁), r < ‖x.2‖ :=
            continuousAt_const.eventually_lt continuousAt_snd.norm (by change r < ‖w₁‖; linarith)
          filter_upwards [h2, (continuousAt_fst (p := (z₁, w₁))).eventually (hrn z₁ hz₁)] with x hx hx' h
          exact not_le.mpr hx (hx' _ h.1 h.2)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := h1
      obtain ⟨η, hη, hηb⟩ := Metric.mem_nhds_iff.mp hpb
      refine ⟨η, hη, hpa.mono fun z hz w hw ↦ ?_⟩
      by_contra! hlt
      refine hab hz (hηb ?_) hw
      rw [mem_ball_iff_norm, norm_sub_rev]
      exact hlt
    have h1 : ∃ᶠ z in 𝓝 z₁, η ^ n ≤ ‖(poly (c z)).eval w₁‖ := by
      refine ((hdense z₁ hz₁).and_eventually hηs).mono fun z hz ↦ ?_
      have hfin := (hgood z hz.1).1
      have hcard : hfin.toFinset.card = n := by
        rw [← hn z hz.1, fibPoly_eq hfin, natDegree_finsetProd_X_sub_C_eq_card]
      rw [hcG z hz.1, fibPoly_eq hfin, eval_prod, norm_prod, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ ↦ hη.le) fun w hwf ↦ ?_
      rw [eval_sub, eval_X, eval_C]
      exact hz.2 w (hfin.mem_toFinset.mp hwf)
    have h2 : ContinuousAt (fun z ↦ (poly (c z)).eval w₁) z₁ :=
      ContinuousAt.comp (g := fun x : (Fin e → ℂ) × ℂ ↦ (poly (c x.1)).eval x.2) (f := fun z ↦ (z, w₁)) (hevc z₁ hz₁ w₁)
        (continuousAt_id.prodMk continuousAt_const)
    have h3 : ∀ᶠ z in 𝓝 z₁, ‖(poly (c z)).eval w₁‖ < η ^ n := by
      refine h2.norm.eventually_lt continuousAt_const ?_
      rw [IsRoot.def.mp hw, norm_zero]
      positivity
    obtain ⟨z, hz, hz'⟩ := (h1.and_eventually h3).exists
    exact not_lt.mpr hz hz'
  · -- a point of `S` is a root, as `S` is rigid
    by_contra hcon
    have h1 : ∀ᶠ x : (Fin e → ℂ) × ℂ in 𝓝 (z₁, w₁), (poly (c x.1)).eval x.2 ≠ 0 := (hevc z₁ hz₁ w₁).eventually_ne hcon
    obtain ⟨D, hD, hne, hDG⟩ := (hloc z₁ hz₁).exists_disc
    refine hS.vertical z₁ w₁ D hD hne (hO z₁ hz₁ w₁ hw.1) ?_ ?_ hw.2
    · have h2 : ∀ᶠ x : (Fin e → ℂ) × ℂ in 𝓝 (z₁, w₁), ‖x.2‖ < ε := continuousAt_snd.norm.eventually_lt continuousAt_const hw.1
      filter_upwards [h1, h2, (continuousAt_fst (p := (z₁, w₁))).eventually (hDG.and (hΔ.mem_nhds hz₁))] with x hx hxε hx' hxS
      by_contra hDx
      exact hx ((hrootG x.1 ⟨hx'.2, hx'.1 hDx⟩ x.2).mpr ⟨hxε, hxS⟩)
    · obtain ⟨N, hN⟩ := (hloc z₁ hz₁).finite_fib
      have hfin := hN.self_of_nhds.1
      have h2 : ∀ᶠ w in 𝓝[≠] w₁, w ∉ fib S ε z₁ := by
        have h3 : (fib S ε z₁ \ {w₁})ᶜ ∈ 𝓝 w₁ := (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
        filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with w hw hw' hwf
        exact hw ⟨hwf, hw'⟩
      have h3 : ∀ᶠ w in 𝓝[≠] w₁, ‖w‖ < ε := nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hw.1)
      have h4 : ∃ᶠ w in 𝓝[≠] w₁, (z₁, w) ∉ S := ((h2.and h3).mono fun w hw h ↦ hw.1 ⟨hw.2, h⟩).frequently
      exact h4.filter_mono nhdsWithin_le_nhds
  · refine ((hdense z hz)).mono fun z' hz' ↦ ?_
    rw [hcG z' hz', fibPoly_eq (hgood z' hz').1]
    exact separable_prod_X_sub_C_iff'.mpr fun x _ y _ h ↦ h

end SGA.SGA1.ExposeXII.RootSets
