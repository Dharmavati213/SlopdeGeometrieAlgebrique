/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.GrauertRemmertCriterion
import SGA.SGA1.ExposeXII.RadicalSpreading

/-!
# The normal points of an analytic space form an open set

If the local ring of a local model at `x₀` is an integrally closed domain, then so are the local rings at all points near `x₀`
(`exists_forall_isNormal`). This is a theorem of Oka. The proof follows Grauert–Remmert, *Coherent analytic sheaves*, 6.5.

Proof. Near `x₀` the space is regular where a certain function `Δ` is not zero. Let `J` be the radical of `(Δ)` at `x₀`. At `x₀`, the condition
`c J ⊆ Δ J` implies `c ∈ (Δ)`, because the local ring is integrally closed. Both this condition and the radicality of `J` hold at all points near
`x₀`. So by the criterion of Grauert and Remmert the local rings near `x₀` contain all integral fractions with denominator `Δ^N`. By the
Nullstellensatz they contain all integral fractions.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData
  LocallyRingedSpace GrauertRemmertCriterion

namespace SGA.SGA1.ExposeXII.IdealSpreading

open FiniteMapSheets

variable {n : ℕ} {D : LocalModelData ℂ (Fin n → ℂ)}

/-- If `f` is in an ideal at all points near `x₀` where `Δ` is not zero, then a power of `Δ` times `f` is in the ideal at `x₀`. -/
theorem exists_pow_mul_mem {W : Opens D.toLocallyRingedSpace} {x₀ : D.zeroSet} (hx₀ : x₀ ∈ W) {ι : Type} [Fintype ι]
    (f : D.toLocallyRingedSpace.presheaf.obj (op W)) (b : ι → D.toLocallyRingedSpace.presheaf.obj (op W))
    (Δ : D.toLocallyRingedSpace.presheaf.obj (op W))
    (h : ∀ (y : D.zeroSet) (hy : y ∈ W), IsUnit (D.toLocallyRingedSpace.presheaf.germ W y hy Δ) →
      D.toLocallyRingedSpace.presheaf.germ W y hy f ∈ idealAt b y hy) :
    ∃ N, D.toLocallyRingedSpace.presheaf.germ W x₀ hx₀ Δ ^ N * D.toLocallyRingedSpace.presheaf.germ W x₀ hx₀ f ∈ idealAt b x₀ hx₀ := by
  obtain ⟨V, hV, hxV, μ, _, a, ha⟩ := exists_colon (X := D.toLocallyRingedSpace) D.hasLocallyFiniteRelations hx₀ f b
  obtain ⟨N, hN⟩ := exists_pow_mem_span (D := D) hxV a (D.toLocallyRingedSpace.presheaf.map (homOfLE hV).op Δ) (fun y hy hu ↦ by
    rw [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV) y hy Δ] at hu
    refine exists_isUnit_of_one_mem ((ha y hy 1).mp ?_)
    rw [one_mul]
    exact h y (hV hy) hu)
  rw [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV) x₀ hxV Δ] at hN
  exact ⟨N, (ha x₀ hxV _).mpr hN⟩

/-- A section that is not a zero divisor at a point is not a zero divisor at the points near it. -/
lemma exists_forall_mem_nonZeroDivisors {X : LocallyRingedSpace.{0}} (hX : X.HasLocallyFiniteRelations) {W : Opens X} {x₀ : X} (hx₀ : x₀ ∈ W)
    (g : X.presheaf.obj (op W)) (hg : X.presheaf.germ W x₀ hx₀ g ∈ nonZeroDivisors (X.presheaf.stalk x₀)) :
    ∃ (W' : Opens X) (hW : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : X) (hx : x ∈ W'), X.presheaf.germ W x (hW hx) g ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  obtain ⟨W', hW, hx', h⟩ := transfer hX hx₀ (ι := Unit) (κ := Unit) (ν := Fin 0) (fun _ _ ↦ g) (fun _ ↦ 1) (fun _ ↦ 0) (fun c hc ↦ by
    have h1 := hc ()
    rw [Fintype.sum_unique] at h1
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [Fintype.sum_unique, (mem_nonZeroDivisors_iff_right.mp hg) _ h1]
    simp)
  refine ⟨W', hW, hx', fun x hx ↦ mem_nonZeroDivisors_iff_right.mpr fun c hc ↦ ?_⟩
  obtain ⟨e, he⟩ := h x hx (fun _ ↦ c) fun _ ↦ by rw [Fintype.sum_unique]; exact hc
  rw [Fintype.sum_unique, map_one, mul_one] at he
  rw [he]
  simp

/-- In an integrally closed domain, an integral fraction is an element. -/
lemma dvd_of_isIntegralFraction {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {f g : R} (hg : g ≠ 0)
    (h : IsIntegralFraction f g) : g ∣ f := by
  obtain ⟨n, a, hn, h⟩ := h
  let K := FractionRing R
  have hg0 : algebraMap R K g ≠ 0 := fun h0 ↦ hg (IsFractionRing.injective R K (by rw [h0, map_zero]))
  have hint : IsIntegral R (algebraMap R K f / algebraMap R K g) := by
    have hdeg : (∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i).degree < (n : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
    refine ⟨Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i, Polynomial.monic_X_pow_add hdeg, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have h1 := congrArg (algebraMap R K) h
    rw [map_add, map_pow, map_sum, map_zero] at h1
    have h2 : algebraMap R K g ^ n ≠ 0 := pow_ne_zero _ hg0
    refine (mul_eq_zero.mp (?_ : algebraMap R K g ^ n * _ = 0)).resolve_left h2
    rw [← h1, mul_add, ← mul_pow, mul_div_cancel₀ _ hg0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hpow : algebraMap R K g ^ n = algebraMap R K g ^ (n - i) * algebraMap R K g ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi'.le]
    rw [map_mul, map_mul, map_pow, map_pow, hpow, div_pow, ← mul_div_assoc, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hg0)]
    ring
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance hint
  refine ⟨y, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hy, mul_div_cancel₀ _ hg0]

/-- In an integrally closed noetherian domain, `c J ⊆ Δ J` implies `Δ ∣ c`, for an ideal `J ≠ 0`. -/
lemma dvd_of_forall_mul_mem {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] {Δ c : R} (hΔ : Δ ≠ 0) {J : Ideal R}
    (hΔJ : Δ ∈ J) (h : ∀ j ∈ J, ∃ b ∈ J, c * j = Δ * b) : Δ ∣ c := by
  let K := FractionRing R
  have hΔ0 : algebraMap R K Δ ≠ 0 := fun h0 ↦ hΔ (IsFractionRing.injective R K (by rw [h0, map_zero]))
  let N : Submodule R K := Submodule.map (Algebra.linearMap R K) J
  have hN : N ≠ ⊥ := fun h0 ↦ hΔ0 (by
    have h1 : algebraMap R K Δ ∈ N := ⟨Δ, hΔJ, rfl⟩
    rw [h0] at h1
    exact (Submodule.mem_bot R).mp h1)
  have hint : IsIntegral R (algebraMap R K c / algebraMap R K Δ) := by
    refine isIntegral_of_smul_mem_submodule N hN ((IsNoetherian.noetherian J).map _) _ ?_
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨b, hb, hcb⟩ := h j hj
    refine ⟨b, hb, ?_⟩
    have h1 := congrArg (algebraMap R K) hcb
    rw [map_mul, map_mul] at h1
    change algebraMap R K b = algebraMap R K c / algebraMap R K Δ * algebraMap R K j
    rw [div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ hΔ0]
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance hint
  refine ⟨y, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hy, mul_div_cancel₀ _ hΔ0]

/-- **Oka's theorem**: the normal points of a local model form an open set. -/
theorem exists_forall_isNormal (x₀ : D.zeroSet) [hdom : IsDomain (D.toLocallyRingedSpace.presheaf.stalk x₀)]
    [hnorm : IsIntegrallyClosed (D.toLocallyRingedSpace.presheaf.stalk x₀)] :
    ∃ (W' : Opens D.toLocallyRingedSpace) (_ : x₀ ∈ W'), ∀ x ∈ W', IsDomain (D.toLocallyRingedSpace.presheaf.stalk x) ∧
      IsIntegrallyClosed (D.toLocallyRingedSpace.presheaf.stalk x) := by
  classical
  have hX : D.toLocallyRingedSpace.HasLocallyFiniteRelations := D.hasLocallyFiniteRelations
  have hnoeth (x : D.zeroSet) : IsNoetherianRing (D.toLocallyRingedSpace.presheaf.stalk x) := isNoetherianRing_stalk_localModel x
  -- a function off whose zeros the space is normal
  have hbot {W : Opens D.toLocallyRingedSpace} (j : Fin 0 → D.toLocallyRingedSpace.presheaf.obj (op W)) (x : D.toLocallyRingedSpace) (hx : x ∈ W) :
      idealAt j x hx = ⊥ := by
    rw [idealAt, Set.range_eq_empty, Ideal.span_empty]
  let W₀ : Opens D.toLocallyRingedSpace := ⊤
  let j₀ : Fin 0 → D.toLocallyRingedSpace.presheaf.obj (op W₀) := fun i ↦ i.elim0
  have hbot₀ : idealAt j₀ x₀ (hx := (trivial : x₀ ∈ W₀)) = ⊥ := hbot j₀ x₀ trivial
  obtain ⟨W₁, hW₁, hx₁, Δ, hΔ, hgen⟩ := exists_generic (D := D) (W := W₀) (x₀ := x₀) trivial j₀ (hbot₀ ▸ Ideal.isPrime_bot)
  replace hΔ : D.toLocallyRingedSpace.presheaf.germ W₁ x₀ hx₁ Δ ∉ (⊥ : Ideal (D.toLocallyRingedSpace.presheaf.stalk x₀)) := hbot₀ ▸ hΔ
  have hΔ0 : D.toLocallyRingedSpace.presheaf.germ W₁ x₀ hx₁ Δ ≠ 0 := fun h ↦ hΔ ((Submodule.mem_bot _).mpr h)
  have hgood (x : D.zeroSet) (hx : x ∈ W₁) (hu : IsUnit (D.toLocallyRingedSpace.presheaf.germ W₁ x hx Δ)) :
      IsDomain (D.toLocallyRingedSpace.presheaf.stalk x) ∧ IsIntegrallyClosed (D.toLocallyRingedSpace.presheaf.stalk x) := by
    rcases hgen x hx hu with h | ⟨h1, h2⟩
    · exact (bot_ne_top ((hbot j₀ x (hW₁ hx)).symm.trans h)).elim
    · let ε : D.toLocallyRingedSpace.presheaf.stalk x ⧸ idealAt j₀ x (hW₁ hx) ≃+* D.toLocallyRingedSpace.presheaf.stalk x :=
        (Ideal.quotEquivOfEq (hbot j₀ x (hW₁ hx))).trans (RingEquiv.quotientBot _)
      exact ⟨@MulEquiv.isDomain _ _ _ _ h1 ε.symm.toMulEquiv, IsIntegrallyClosed.of_equiv ε⟩
  -- the radical of the ideal of `Δ`
  let J : Ideal (D.toLocallyRingedSpace.presheaf.stalk x₀) := (Ideal.span {D.toLocallyRingedSpace.presheaf.germ W₁ x₀ hx₁ Δ}).radical
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  obtain ⟨W₂, hW₂, hx₂, j, hj⟩ := exists_sections (X := D.toLocallyRingedSpace) hx₁ g
  let Δ₂ : D.toLocallyRingedSpace.presheaf.obj (op W₂) := D.toLocallyRingedSpace.presheaf.map (homOfLE hW₂).op Δ
  have hΔ₂ {x : D.toLocallyRingedSpace} (hx : x ∈ W₂) : D.toLocallyRingedSpace.presheaf.germ W₂ x hx Δ₂ =
      D.toLocallyRingedSpace.presheaf.germ W₁ x (hW₂ hx) Δ := D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hW₂) x hx Δ
  have hJ : idealAt j x₀ hx₂ = J := by
    rw [idealAt, ← hg]
    simp only [hj]
  have hΔJ : D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ Δ₂ ∈ J := by
    rw [hΔ₂]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have hΔ₂0 : D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ Δ₂ ≠ 0 := by
    rw [hΔ₂]
    exact hΔ0
  -- the facts that hold near `x₀`
  obtain ⟨V₁, hV₁, hxV₁, hrad⟩ := exists_forall_isRadical (D := D) hx₂ j (by rw [hJ]; exact Ideal.radical_isRadical _)
  obtain ⟨V₂, hV₂, hxV₂, hmem⟩ := exists_forall_mem_idealAt (X := D.toLocallyRingedSpace) hx₂ Δ₂ j (by rw [hJ]; exact hΔJ)
  have hpow (l : Fin r) : ∃ k, D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ (j l ^ k) ∈ idealAt (fun _ : Unit ↦ Δ₂) x₀ hx₂ := by
    have h1 : g l ∈ J := by
      rw [← hg]
      exact Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    rw [map_pow, hj, idealAt, Set.range_const, hΔ₂]
    exact hk
  choose k hk using hpow
  choose V₃ hV₃ hxV₃ hpow' using fun l ↦ exists_forall_mem_idealAt (X := D.toLocallyRingedSpace) hx₂ (j l ^ k l) (fun _ : Unit ↦ Δ₂) (hk l)
  obtain ⟨V₄, hV₄, hxV₄, hhom⟩ := transfer hX hx₂ (ι := Option (Fin r × Fin r)) (κ := Fin r) (ν := Unit)
    (fun o l ↦ o.elim (j l) fun p ↦ if p.1 = l then Δ₂ * j p.2 else 0) (fun o ↦ o.elim 1 fun _ ↦ 0) (fun _ ↦ Δ₂) (fun c hc ↦ by
      have h1 (l : Fin r) : c none * D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ (j l) =
          D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ Δ₂ * ∑ b, -c (some (l, b)) * D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ (j b) := by
        have h2 := hc l
        rw [Fintype.sum_option, Fintype.sum_prod_type] at h2
        simp only [Option.elim] at h2
        rw [Finset.sum_eq_single l] at h2
        · rw [eq_neg_of_add_eq_zero_left h2, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [ite_eq_left rfl, map_mul]
          ring
        · intro l' _ hl'
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [ite_eq_right hl', map_zero, mul_zero]
        · simp
      have h3 : D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ Δ₂ ∣ c none := by
        refine dvd_of_forall_mul_mem hΔ₂0 hΔJ fun t ht ↦ ?_
        rw [← hJ] at ht
        obtain ⟨e, rfl⟩ := mem_idealAt_iff.mp ht
        refine ⟨∑ l, e l * ∑ b, -c (some (l, b)) * D.toLocallyRingedSpace.presheaf.germ W₂ x₀ hx₂ (j b), ?_, ?_⟩
        · rw [← hJ]
          refine sum_mem fun l _ ↦ Ideal.mul_mem_left _ _ (sum_mem fun b _ ↦ Ideal.mul_mem_left _ _ ?_)
          exact Ideal.subset_span ⟨b, rfl⟩
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_left_comm, h1, mul_left_comm]
      obtain ⟨y, hy⟩ := h3
      refine ⟨fun _ ↦ y, ?_⟩
      rw [Fintype.sum_option]
      simp only [Option.elim, map_one, mul_one, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hy, mul_comm]
      simp)
  obtain ⟨V₅, hV₅, hxV₅, hnzd⟩ := exists_forall_mem_nonZeroDivisors hX hx₂ Δ₂ (mem_nonZeroDivisors_of_ne_zero hΔ₂0)
  let W' : Opens D.toLocallyRingedSpace := ((V₁ ⊓ V₂) ⊓ (V₄ ⊓ V₅)) ⊓ ⨅ l, V₃ l
  refine ⟨W', ⟨⟨⟨hxV₁, hxV₂⟩, hxV₄, hxV₅⟩, mem_iInf_opens hxV₃⟩, fun x hx ↦ ?_⟩
  have hxW₂ : x ∈ W₂ := hV₁ hx.1.1.1
  have := hnoeth x
  let R := D.toLocallyRingedSpace.presheaf.stalk x
  let δ : R := D.toLocallyRingedSpace.presheaf.germ W₂ x hxW₂ Δ₂
  let I : Ideal R := idealAt j x hxW₂
  have hδ : δ ∈ nonZeroDivisors R := hnzd x hx.1.2.2
  have hI : I.IsRadical := hrad x hx.1.1.1
  have hδI : δ ∈ I := hmem x hx.1.1.2
  have hunit (y : D.zeroSet) (hy : y ∈ W₂) (hu : IsUnit (D.toLocallyRingedSpace.presheaf.germ W₂ y hy Δ₂)) :=
    hgood y (hW₂ hy) (by rwa [hΔ₂ hy] at hu)
  obtain ⟨E, hE⟩ : ∃ E, I ^ E ≤ Ideal.span {δ} := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian I)
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    refine ⟨k l, ?_⟩
    have h1 := hpow' l x ((iInf_le V₃ l) hx.2)
    rw [idealAt, Set.range_const, map_pow] at h1
    exact h1
  have hhom' (c : R) (hc : ∀ t ∈ I, ∃ b ∈ I, c * t = δ * b) : δ ∣ c := by
    have h1 (l : Fin r) : ∃ e : Fin r → R, c * D.toLocallyRingedSpace.presheaf.germ W₂ x hxW₂ (j l) =
        δ * ∑ b, e b * D.toLocallyRingedSpace.presheaf.germ W₂ x hxW₂ (j b) := by
      obtain ⟨b, hb, hcb⟩ := hc _ (Ideal.subset_span ⟨l, rfl⟩)
      obtain ⟨e, rfl⟩ := mem_idealAt_iff.mp hb
      exact ⟨e, hcb⟩
    choose e he using h1
    obtain ⟨y, hy⟩ := hhom x hx.1.2.1 (fun o ↦ o.elim c fun p ↦ -e p.1 p.2) (fun l ↦ by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Option.elim]
      rw [Finset.sum_eq_single l]
      · rw [he l, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_left rfl, map_mul]
        ring
      · intro l' _ hl'
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right hl', map_zero, mul_zero]
      · simp)
    rw [Fintype.sum_option] at hy
    simp only [Option.elim, map_one, mul_one, map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hy
    refine ⟨y (), ?_⟩
    rw [hy, mul_comm]
    exact Fintype.sum_unique _
  have hcancel {c : R} {N : ℕ} (h : δ ^ N * c = 0) : c = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hδ N)).1 c h
  -- the local ring is reduced
  have hred : IsReduced R := by
    refine ⟨fun f ⟨m, hm⟩ ↦ ?_⟩
    obtain ⟨V, hV, hxV, F, hF⟩ := exists_sections (X := D.toLocallyRingedSpace) hxW₂ (ι := Unit) fun _ ↦ f
    obtain ⟨V', hV', hxV', hzero⟩ := exists_forall_germ_eq (X := D.toLocallyRingedSpace) hxV (F () ^ m) 0 (by rw [map_pow, hF, hm, map_zero])
    obtain ⟨N, hN⟩ := exists_pow_mul_mem (D := D) hxV' (ι := Fin 0) (D.toLocallyRingedSpace.presheaf.map (homOfLE hV').op (F ())) (fun i ↦ i.elim0)
      (D.toLocallyRingedSpace.presheaf.map (homOfLE (hV'.trans hV)).op Δ₂) (fun y hy hu ↦ by
        rw [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE (hV'.trans hV)) y hy Δ₂] at hu
        have := (hunit y (hV (hV' hy)) hu).1
        have h1 := hzero y hy
        rw [map_pow, map_zero] at h1
        rw [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV') y hy (F ()), eq_zero_of_pow_eq_zero h1]
        exact zero_mem _)
    rw [hbot, Submodule.mem_bot, D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE (hV'.trans hV)) x hxV' Δ₂,
      D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV') x hxV' (F ()), hF] at hN
    exact hcancel hN
  refine isDomain_and_isIntegrallyClosed fun f g hgn hfg ↦ ?_
  -- an integral fraction
  obtain ⟨m, a, hm, hrel⟩ := hfg
  obtain ⟨V, hV, hxV, S, hS⟩ := exists_sections (X := D.toLocallyRingedSpace) hxW₂ (ι := Option (Option (Fin m))) fun o ↦
    o.elim f fun o ↦ o.elim g fun i ↦ a i
  let F := S none
  let G := S (some none)
  let A (i : ℕ) : D.toLocallyRingedSpace.presheaf.obj (op V) := if h : i < m then S (some (some ⟨i, h⟩)) else 0
  have hF : D.toLocallyRingedSpace.presheaf.germ V x hxV F = f := hS none
  have hG : D.toLocallyRingedSpace.presheaf.germ V x hxV G = g := hS (some none)
  have hA (i : ℕ) (hi : i < m) : D.toLocallyRingedSpace.presheaf.germ V x hxV (A i) = a i := by
    have h1 : A i = S (some (some ⟨i, hi⟩)) := dite_eq_left hi
    rw [h1]
    exact hS (some (some ⟨i, hi⟩))
  obtain ⟨V₆, hV₆, hxV₆, hGn⟩ := exists_forall_mem_nonZeroDivisors hX hxV G (by rw [hG]; exact hgn)
  obtain ⟨V₇, hV₇, hxV₇, hrel'⟩ := exists_forall_germ_eq (X := D.toLocallyRingedSpace) hxV
    (F ^ m + ∑ i ∈ Finset.range m, A i * F ^ i * G ^ (m - i)) 0 (by
      rw [map_add, map_sum, map_zero, map_pow, hF, ← hrel]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_mul, map_mul, map_pow, map_pow, hF, hG, hA i (Finset.mem_range.mp hi)])
  let V₈ : Opens D.toLocallyRingedSpace := V₆ ⊓ V₇
  have hV₈ : V₈ ≤ V := inf_le_left.trans hV₆
  obtain ⟨N, hN⟩ := exists_pow_mul_mem (D := D) (W := V₈) (x₀ := x) ⟨hxV₆, hxV₇⟩ (ι := Unit) (D.toLocallyRingedSpace.presheaf.map (homOfLE hV₈).op F)
    (fun _ ↦ D.toLocallyRingedSpace.presheaf.map (homOfLE hV₈).op G) (D.toLocallyRingedSpace.presheaf.map (homOfLE (hV₈.trans hV)).op Δ₂)
    (fun y hy hu ↦ by
      rw [D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE (hV₈.trans hV)) y hy Δ₂] at hu
      obtain ⟨h1, h2⟩ := hunit y (hV (hV₈ hy)) hu
      have h3 := hrel' y hy.2
      rw [map_add, map_sum, map_zero, map_pow] at h3
      simp only [map_mul, map_pow] at h3
      have h4 : D.toLocallyRingedSpace.presheaf.germ V y (hV₈ hy) G ∣ D.toLocallyRingedSpace.presheaf.germ V y (hV₈ hy) F :=
        dvd_of_isIntegralFraction (nonZeroDivisors.ne_zero (hGn y hy.1))
          ⟨m, fun i ↦ D.toLocallyRingedSpace.presheaf.germ V y (hV₈ hy) (A i), hm, h3⟩
      rw [← D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₈) y hy F,
        ← D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₈) y hy G] at h4
      obtain ⟨c, hc⟩ := h4
      refine mem_idealAt_iff.mpr ⟨fun _ ↦ c, ?_⟩
      rw [hc, mul_comm]
      exact (Fintype.sum_unique fun _ : Unit ↦ c * D.toLocallyRingedSpace.presheaf.germ V₈ y hy
        (D.toLocallyRingedSpace.presheaf.map (homOfLE hV₈).op G)).symm)
  obtain ⟨h, hh⟩ := mem_idealAt_iff.mp hN
  have hh' : δ ^ N * f = g * h () := by
    rw [Fintype.sum_unique, D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₈) x ⟨hxV₆, hxV₇⟩ F,
      D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hV₈) x ⟨hxV₆, hxV₇⟩ G,
      D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE (hV₈.trans hV)) x ⟨hxV₆, hxV₇⟩ Δ₂, hF, hG, mul_comm (h default)] at hh
    exact hh
  generalize h () = h at hh'
  -- the fraction with denominator `δ ^ N` is integral
  have hrel₂ : h ^ m + ∑ i ∈ Finset.range m, a i * (δ ^ N) ^ (m - i) * h ^ i = 0 := by
    refine (mem_nonZeroDivisors_iff.mp (pow_mem hgn m)).1 _ ?_
    have h1 := congrArg ((δ ^ N) ^ m * ·) hrel
    simp only [mul_zero, mul_add, Finset.mul_sum] at h1
    rw [← h1, mul_add, ← mul_pow, ← mul_pow, hh', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := (Finset.mem_range.mp hi).le
    have e1 : (δ ^ N) ^ m = (δ ^ N) ^ (m - i) * (δ ^ N) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    have e2 : g ^ m = g ^ (m - i) * g ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    have e3 : (δ ^ N) ^ i * f ^ i = g ^ i * h ^ i := by rw [← mul_pow, hh', mul_pow]
    calc g ^ m * (a i * (δ ^ N) ^ (m - i) * h ^ i) = a i * (δ ^ N) ^ (m - i) * g ^ (m - i) * (g ^ i * h ^ i) := by rw [e2]; ring
      _ = (δ ^ N) ^ m * (a i * f ^ i * g ^ (m - i)) := by rw [← e3, e1]; ring
  let L := Localization.Away δ
  have hinj : Function.Injective (algebraMap R L) := IsLocalization.injective L (Submonoid.powers_le.mpr hδ)
  have hδu : IsUnit (algebraMap R L (δ ^ N)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit δ).pow N
  obtain ⟨u, hu⟩ := hδu
  have hint : IsIntegral R (algebraMap R L h * ↑u⁻¹) := by
    have hdeg : (∑ i ∈ Finset.range m, Polynomial.C (a i) * Polynomial.X ^ i).degree < (m : WithBot ℕ) :=
      (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i hi ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
    refine ⟨Polynomial.X ^ m + ∑ i ∈ Finset.range m, Polynomial.C (a i) * Polynomial.X ^ i, Polynomial.monic_X_pow_add hdeg, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have h1 := congrArg (algebraMap R L) hrel₂
    rw [map_add, map_pow, map_sum, map_zero] at h1
    have h2 := congrArg (fun z ↦ (↑u⁻¹ : L) ^ m * z) h1
    simp only [mul_zero] at h2
    rw [← h2, mul_add, mul_pow, mul_comm ((↑u⁻¹ : L) ^ m), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := (Finset.mem_range.mp hi).le
    have e1 : (↑u⁻¹ : L) ^ m = (↑u⁻¹ : L) ^ (m - i) * (↑u⁻¹ : L) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    have e2 : (↑u⁻¹ : L) ^ (m - i) * algebraMap R L (δ ^ N) ^ (m - i) = 1 := by rw [← mul_pow, ← hu, Units.inv_mul, one_pow]
    rw [map_mul, map_mul, map_pow (algebraMap R L) (δ ^ N), map_pow (algebraMap R L) h, mul_pow, e1]
    calc algebraMap R L (a i) * (algebraMap R L h ^ i * (↑u⁻¹ : L) ^ i)
        = ((↑u⁻¹ : L) ^ (m - i) * algebraMap R L (δ ^ N) ^ (m - i)) * (algebraMap R L (a i) * (algebraMap R L h ^ i * (↑u⁻¹ : L) ^ i)) := by
          rw [e2, one_mul]
      _ = _ := by ring
  obtain ⟨c, hc⟩ := exists_algebraMap_eq hδ hI hδI hE hhom' hint
  have hch : h = δ ^ N * c := by
    refine hinj ?_
    rw [map_mul, hc, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨c, ?_⟩
  have h1 : δ ^ N * (f - g * c) = 0 := by
    rw [mul_sub, hh', hch]
    ring
  exact sub_eq_zero.mp (hcancel h1)

end SGA.SGA1.ExposeXII.IdealSpreading
