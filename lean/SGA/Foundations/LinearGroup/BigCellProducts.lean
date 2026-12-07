/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.TorusCentralizers

/-!
# The two factors of a matrix in the big cell

Let `Γ` be a closed group of matrices that contains a one-parameter subgroup `σ`. Take a basis (the columns of `P`) of eigenvectors of `σ`, with the weights `N i`.

* `Subgroup.IsOneParameter P N σ`: the matrix of `σ s` in this basis is diagonal, with the entries `s ^ N i`.
* `Subgroup.IsLowerFor P N g`: in this basis, `g` is the identity plus a part that lowers weights. `Subgroup.IsUpperFor P N g`: `g` does not lower weights.
* `Subgroup.cellUpper_mem`: if `g` is in `Γ` and its minors are not zero, the matrix `cellUpper χ g` is in `Γ`.
* `Subgroup.exists_lower_mul_upper`: there is a polynomial `F` with `F(1) ≠ 0`, such that every `g` in `Γ` with `F(g) ≠ 0` is a product `l q`, where `l` and `q` are in `Γ`,
  `l` is lower and `q` is upper.

The proof of `cellUpper_mem` is the proof of `cellLevi_mem` in `BigCell`, with another last step.
-/

open MvPolynomial Matrix

namespace Subgroup

section Cell

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {χ : n → ℤ}

/-- Let `Γ` be a closed group that contains the diagonal matrices with the entries `s ^ χ i`. If `g` is in `Γ` and its minors are not zero, then the matrix
`cellUpper χ g` is in `Γ`. -/
theorem cellUpper_mem [Infinite k] {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed)
    (hχ : ∀ s : kˣ, ∃ d ∈ Γ, (d : Matrix n n k) = diagonal fun i ↦ ((s ^ χ i : kˣ) : k)) {g : GL n k} (hg : g ∈ Γ) (hm : cellMinor χ (g : Matrix n n k) ≠ 0) :
    ∃ c ∈ Γ, (c : Matrix n n k) = cellUpper χ (g : Matrix n n k) := by
  classical
  let w (p : n × n) : ℤ := χ p.2
  let Z : Set (n × n → k) := {x | ∃ g ∈ Γ, ∀ i j, (g : Matrix n n k) i j = x (i, j)}
  let I := vanishingIdeal k Z
  have hI (f : MvPolynomial (n × n) k) : f ∈ I ↔ ∀ γ ∈ Γ, eval (γ : Matrix n n k).coords f = 0 := by
    refine mem_vanishingIdeal_iff_eval.trans ⟨fun h γ hγ ↦ h _ ⟨γ, hγ, fun i j ↦ rfl⟩, ?_⟩
    rintro h z ⟨γ, hγ, hγz⟩
    have h1 : (γ : Matrix n n k).coords = z := funext fun p ↦ hγz p.1 p.2
    rw [← h1]
    exact h γ hγ
  obtain ⟨S, hS⟩ : I.FG := IsNoetherian.noetherian _
  let m := ∑ P ∈ S, P.totalDegree
  let M : Submodule k (MvPolynomial (n × n) k) := I.restrictScalars k ⊓ restrictTotalDegree (n × n) k m
  have hMm (f : MvPolynomial (n × n) k) : f ∈ M ↔ f ∈ I ∧ f.totalDegree ≤ m := and_congr Iff.rfl (mem_restrictTotalDegree _ _ _)
  have hdfin : FiniteDimensional k (restrictTotalDegree (n × n) k m) := by
    have h1 : {α : n × n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ m}.Finite := by
      refine (Finsupp.finite_of_degree_le m).subset fun α hα ↦ ?_
      change α.degree ≤ m
      rw [Finsupp.degree_apply]
      exact hα
    have : Finite {α : n × n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ m} := h1
    exact Module.Finite.of_basis (basisRestrictSupport k {α : n × n →₀ ℕ | (α.sum fun _ e ↦ e) ≤ m})
  have hMfd : FiniteDimensional k M := Submodule.finiteDimensional_of_le inf_le_right
  -- homogeneous parts
  let cp (b : ℤ) (f : MvPolynomial (n × n) k) : MvPolynomial (n × n) k := weightedHomogeneousComponent w b f
  let Bs (f : MvPolynomial (n × n) k) : Finset ℤ := f.support.image (Finsupp.weight w)
  have hcp (b : ℤ) (f : MvPolynomial (n × n) k) : (cp b f).IsWeightedHomogeneous w b := weightedHomogeneousComponent_isWeightedHomogeneous b f
  have hsum (f : MvPolynomial (n × n) k) : ∑ b ∈ Bs f, cp b f = f := by
    ext α
    rw [coeff_sum]
    simp only [cp, coeff_weightedHomogeneousComponent]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (mem_support_iff.mpr (Ne.symm hne)))
  have hcpdeg (b : ℤ) (f : MvPolynomial (n × n) k) : (cp b f).totalDegree ≤ f.totalDegree := by
    refine Finset.sup_le fun α hα ↦ ?_
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hα
    split_ifs at hα with h
    · exact le_totalDegree (mem_support_iff.mpr hα)
    · exact (hα rfl).elim
  have hlin : LinearIndependent k fun b : ℤ ↦ (fun s : kˣ ↦ ((s ^ b : kˣ) : k)) := by
    have hinj : Function.Injective fun b : ℤ ↦ (Units.coeHom k).comp (zpowGroupHom b : kˣ →* kˣ) := fun b b' hbb ↦ by
      by_contra hne
      have hne' : (b - b').natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
      have h1 (s : kˣ) : s ^ (b - b').natAbs = 1 := by
        have h2 : s ^ b = s ^ b' := Units.ext congr($hbb s)
        have h3 : s ^ (b - b') = 1 := by rw [zpow_sub, h2, mul_inv_cancel]
        rcases Int.natAbs_eq (b - b') with h4 | h4
        · rwa [h4, zpow_natCast] at h3
        · rwa [h4, zpow_neg, zpow_natCast, inv_eq_one] at h3
      have h2 : (Polynomial.X ^ (b - b').natAbs - 1 : Polynomial k) = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun s hs ↦ by
          have h3 := congrArg Units.val (h1 (Units.mk0 s hs))
          rw [Units.val_pow_eq_pow_val, Units.val_one] at h3
          change s ^ _ = 1 at h3
          change Polynomial.eval s _ = 0
          rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h3, sub_self])
      exact (Polynomial.monic_X_pow_sub_C (1 : k) hne').ne_zero (by rw [Polynomial.C_1]; exact h2)
    exact (linearIndependent_monoidHom kˣ k).comp _ hinj
  have hcpI (f : MvPolynomial (n × n) k) (hf : f ∈ I) (b : ℤ) : cp b f ∈ I := by
    by_cases hb : b ∈ Bs f
    · refine (hI _).mpr fun γ hγ ↦ ?_
      have h1 : ∑ b ∈ Bs f, eval (γ : Matrix n n k).coords (cp b f) • (fun s : kˣ ↦ ((s ^ b : kˣ) : k)) = 0 := funext fun s ↦ by
        obtain ⟨d, hd, hds⟩ := hχ s
        have h2 := (hI f).mp hf (γ * d) (mul_mem hγ hd)
        rw [Units.val_mul, hds, ← hsum f, map_sum] at h2
        simp only [fun b ↦ eval_mul_diagonal (χ := χ) (γ : Matrix n n k) s (hcp b f)] at h2
        rw [Finset.sum_apply, Pi.zero_apply, ← h2]
        exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      exact linearIndependent_iff'.mp hlin _ _ h1 b hb
    · have h1 : cp b f = 0 := weightedHomogeneousComponent_eq_zero' b f fun α hα h ↦ hb (h ▸ Finset.mem_image_of_mem _ hα)
      rw [h1]
      exact zero_mem _
  have hcpM (f : MvPolynomial (n × n) k) (hf : f ∈ M) (b : ℤ) : cp b f ∈ M :=
    (hMm _).mpr ⟨hcpI f ((hMm f).mp hf).1 b, (hcpdeg b f).trans ((hMm f).mp hf).2⟩
  -- the filtrations
  let F (a : ℤ) : Submodule k (MvPolynomial (n × n) k) := weightGe χ a
  let G (a : ℤ) : Submodule k (MvPolynomial (n × n) k) := weightGe (fun i ↦ -χ i) (1 - a)
  have hwneg (α : n × n →₀ ℕ) : Finsupp.weight (fun p : n × n ↦ -χ p.2) α = -Finsupp.weight w α := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ smul_neg _ _
  have hF (a : ℤ) (f : MvPolynomial (n × n) k) : f ∈ F a ↔ ∀ α, coeff α f ≠ 0 → a ≤ Finsupp.weight w α := mem_weightGe
  have hG (a : ℤ) (f : MvPolynomial (n × n) k) : f ∈ G a ↔ ∀ α, coeff α f ≠ 0 → Finsupp.weight w α < a := by
    refine mem_weightGe.trans (forall_congr' fun α ↦ imp_congr_right fun _ ↦ ?_)
    rw [hwneg]
    lia
  have hFG (a : ℤ) : Disjoint (F a) (G a) := by
    rw [Submodule.disjoint_def]
    intro f hf hf'
    ext α
    rw [coeff_zero]
    by_contra hα
    exact absurd ((hF a f).mp hf α hα) (not_le.mpr ((hG a f).mp hf' α hα))
  have hcpF (b a : ℤ) (f : MvPolynomial (n × n) k) (h : a ≤ b) : cp b f ∈ F a := weightGe_anti χ h (isWeightedHomogeneous_mem_weightGe (hcp b f))
  have hcpG (b a : ℤ) (f : MvPolynomial (n × n) k) (h : b < a) : cp b f ∈ G a := (hG a _).mpr fun α hα ↦ by
    rw [hcp b f hα]
    exact h
  have hMFG (a : ℤ) : M ≤ (M ⊓ F a) ⊔ (M ⊓ G a) := fun f hf ↦ by
    rw [← hsum f]
    refine sum_mem fun b _ ↦ ?_
    rcases lt_or_ge b a with h | h
    · exact Submodule.mem_sup_right ⟨hcpM f hf b, hcpG b a f h⟩
    · exact Submodule.mem_sup_left ⟨hcpM f hf b, hcpF b a f h⟩
  -- the matrices
  let q := cellUpper χ (g : Matrix n n k)
  let u := (g : Matrix n n k) * q
  have hu (i j : n) (h : χ j ≤ χ i) : u i j = (1 : Matrix n n k) i j := mul_cellUpper_apply hm h
  have huU : IsUnit u := isUnit_of_lower_unipotent hu
  have hqU : IsUnit q := by
    have h1 : q = ((g⁻¹ : GL n k) : Matrix n n k) * u := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [h1]
    exact (g⁻¹ : GL n k).isUnit.mul huU
  have hqup (l j : n) (h : q l j ≠ 0) : χ j ≤ χ l := by
    by_contra hlt
    exact h (cellUpper_apply_eq_zero hm (not_le.mp hlt))
  have hulow (l j : n) (h : u l j ≠ 0) : -χ j ≤ -χ l := by
    by_contra hlt
    have h1 : χ j < χ l := by lia
    rw [hu l j h1.le, Matrix.one_apply_ne (fun hlj ↦ h1.ne (congrArg χ hlj).symm)] at h
    exact h rfl
  let p : MvPolynomial (n × n) k ≃ₗ[k] MvPolynomial (n × n) k := (translateEquiv hqU).symm
  let υ : MvPolynomial (n × n) k ≃ₗ[k] MvPolynomial (n × n) k := translateEquiv huU
  let N := M.map (p : MvPolynomial (n × n) k →ₗ[k] MvPolynomial (n × n) k)
  have hgM (γ : GL n k) (hγ : γ ∈ Γ) (f : MvPolynomial (n × n) k) (hf : f ∈ M) : translateHom (γ : Matrix n n k) f ∈ M := by
    rw [hMm] at hf ⊢
    refine ⟨(hI _).mpr fun γ' hγ' ↦ ?_, (totalDegree_translateHom_le _ _).trans hf.2⟩
    rw [eval_translateHom, ← Units.val_mul]
    exact (hI f).mp hf.1 _ (mul_mem hγ' hγ)
  have hdet : IsUnit q.det := (Matrix.isUnit_iff_isUnit_det q).mp hqU
  have hυp (f : MvPolynomial (n × n) k) : υ (p f) = translateHom (g : Matrix n n k) f := by
    change translateHom u (translateHom q⁻¹ f) = _
    rw [← translateHom_mul, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  have huN : M = N.map (υ : MvPolynomial (n × n) k →ₗ[k] MvPolynomial (n × n) k) := by
    refine le_antisymm (fun f hf ↦ ?_) ?_
    · refine ⟨_, ⟨translateHom ((g⁻¹ : GL n k) : Matrix n n k) f, hgM _ (inv_mem hg) f hf, rfl⟩, ?_⟩
      change υ (p _) = f
      rw [hυp, ← translateHom_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, translateHom_one]
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      change υ (p f) ∈ M
      rw [hυp]
      exact hgM g hg f hf
  -- bounds for the weights
  let K := m * ∑ j, (χ j).natAbs
  have hbound (f : MvPolynomial (n × n) k) (hf : f.totalDegree ≤ m) (α : n × n →₀ ℕ) (hα : coeff α f ≠ 0) : |Finsupp.weight w α| ≤ (K : ℤ) := by
    have h1 : ∑ p : n × n, α p ≤ m := by
      refine le_trans (le_of_eq ?_) ((le_totalDegree (mem_support_iff.mpr hα)).trans hf)
      rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 (p : n × n) : |α p • w p| ≤ ((α p * ∑ j, (χ j).natAbs : ℕ) : ℤ) := by
      rw [nsmul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun j ↦ (χ j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)
    refine (Finset.sum_le_sum fun p _ ↦ h2 p).trans ?_
    rw [← Nat.cast_sum, ← Finset.sum_mul]
    exact_mod_cast Nat.mul_le_mul_right _ h1
  have hNdeg (f : MvPolynomial (n × n) k) (hf : f ∈ N) : f.totalDegree ≤ m := by
    obtain ⟨f', hf', rfl⟩ := hf
    exact (totalDegree_translateHom_le _ _).trans ((hMm f').mp hf').2
  have h₀ : N ⊓ G (-K) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
    ext α
    rw [coeff_zero]
    by_contra hα
    have h1 := hbound f (hNdeg f hf.1) α hα
    have h2 := (hG _ f).mp hf.2 α hα
    rw [abs_le] at h1
    lia
  have h₁ : N ≤ G (-K + (2 * K + 1 : ℕ)) := fun f hf ↦ (hG _ f).mpr fun α hα ↦ by
    have h1 := hbound f (hNdeg f hf) α hα
    rw [abs_le] at h1
    push_cast
    lia
  have hNM : N = M := by
    refine Submodule.eq_of_filtrations hFG (fun a f hf ↦ ?_) hMFG p υ (fun a f hf ↦ ?_) (fun a f hf ↦ ?_) (fun a f hf hf' ↦ ?_) rfl huN h₀ h₁
    · rw [hG] at hf ⊢
      exact fun α hα ↦ (hf α hα).trans (by lia)
    · exact translateHom_mem_weightGe (inv_apply_of_upper hqU hqup) hf
    · exact translateHom_mem_weightGe (χ := fun i ↦ -χ i) (inv_apply_of_upper (χ := fun i ↦ -χ i) huU hulow) hf
    · have hfh : f.IsWeightedHomogeneous (fun p : n × n ↦ -χ p.2) (-a) := fun α hα ↦ by
        have h1 := (hF a f).mp hf α hα
        have h2 := (hG _ f).mp hf' α hα
        rw [hwneg]
        lia
      have h1 := (translateHom_of_upper (χ := fun i ↦ -χ i) hulow hfh).2
      have h2 : sameWeight (fun i ↦ -χ i) u = 1 := by
        ext i j
        rw [sameWeight]
        split_ifs with h
        · exact hu i j (neg_injective h).ge
        · rw [Matrix.one_apply_ne fun hij ↦ h (congrArg (fun i ↦ -χ i) hij)]
      rw [h2, translateHom_one, show -a + 1 = 1 - a by ring] at h1
      exact h1
  -- the polynomials of `M` are zero at `q`
  have hc (f : MvPolynomial (n × n) k) (hf : f ∈ M) : eval q.coords f = 0 := by
    have h2 : f ∈ N := hNM.symm ▸ hf
    obtain ⟨f', hf', hff⟩ := h2
    have h3 : translateHom q f = f' := by
      rw [← hff]
      exact (translateEquiv hqU).apply_symm_apply f'
    have h6 := (hI _).mp ((hMm _).mp hf').1 1 (one_mem Γ)
    rw [← h3, eval_translateHom, Units.val_one, one_mul] at h6
    exact h6
  have hmem {P : MvPolynomial (n × n) k} (hP : P ∈ Submodule.span (MvPolynomial (n × n) k) (S : Set (MvPolynomial (n × n) k))) : P ∈ I := hS ▸ hP
  obtain ⟨c, hcΓ, hcc⟩ := isZariskiClosed_iff.mp hΓ q.coords fun f hf ↦ by
    have h1 : f ∈ Ideal.span (S : Set (MvPolynomial (n × n) k)) := hS.symm ▸ hf
    induction h1 using Submodule.span_induction with
    | mem P hPS => exact hc P ((hMm P).mpr ⟨hf,
        Finset.single_le_sum (f := fun P : MvPolynomial (n × n) k ↦ P.totalDegree) (fun _ _ ↦ Nat.zero_le _) hPS⟩)
    | zero => rw [map_zero]
    | add P P' hP1 hP2 ih ih' => rw [map_add, ih (hmem hP1), ih' (hmem hP2), add_zero]
    | smul a P hP1 ih => rw [smul_eq_mul, map_mul, ih (hmem hP1), mul_zero]
  exact ⟨c, hcΓ, Matrix.ext hcc⟩

end Cell

section Basis

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- The columns of `P` are eigenvectors of the one-parameter group `σ`, with the weights `N i`. -/
def IsOneParameter (P : GL n k) (N : n → ℤ) (σ : kˣ → GL n k) : Prop := ∀ s, ((P⁻¹ * σ s * P : GL n k) : Matrix n n k) = diagonal fun i ↦ ((s ^ N i : kˣ) : k)

/-- In the basis of the columns of `P`, the matrix `g` is the identity plus a part that lowers the weights. -/
def IsLowerFor (P : GL n k) (N : n → ℤ) (g : GL n k) : Prop := ∀ i j, N j ≤ N i → ((P⁻¹ * g * P : GL n k) : Matrix n n k) i j = (1 : Matrix n n k) i j

/-- In the basis of the columns of `P`, the matrix `g` does not lower the weights. -/
def IsUpperFor (P : GL n k) (N : n → ℤ) (g : GL n k) : Prop := ∀ i j, N i < N j → ((P⁻¹ * g * P : GL n k) : Matrix n n k) i j = 0

variable {P : GL n k} {N : n → ℤ} {σ : kˣ → GL n k}

lemma IsOneParameter.neg (h : IsOneParameter P N σ) : IsOneParameter P (fun i ↦ -N i) fun s ↦ σ s⁻¹ := fun s ↦ by
  rw [h s⁻¹]
  congr 1
  funext i
  rw [inv_zpow, ← zpow_neg]

lemma IsLowerFor.isUpperFor {g : GL n k} (h : IsLowerFor P N g) : IsUpperFor P (fun i ↦ -N i) g := fun i j hij ↦ by
  have hij' : N j < N i := by lia
  rw [h i j hij'.le, Matrix.one_apply_ne fun h0 ↦ hij'.ne (congrArg N h0).symm]

lemma isLowerFor_iff {g : GL n k} : IsLowerFor P N g ↔ IsUpperFor P (fun i ↦ -N i) g ∧ ∀ i j, N i = N j → ((P⁻¹ * g * P : GL n k) : Matrix n n k) i j = (1 : Matrix n n k) i j := by
  refine ⟨fun h ↦ ⟨h.isUpperFor, fun i j hij ↦ h i j hij.ge⟩, fun h i j hij ↦ ?_⟩
  rcases hij.lt_or_eq with h1 | h1
  · rw [h.1 i j (by lia), Matrix.one_apply_ne fun h0 ↦ h1.ne (congrArg N h0).symm]
  · exact h.2 i j h1.symm

/-- There is a polynomial `F` with `F(1) ≠ 0`, such that every `g` in `Γ` with `F(g) ≠ 0` is a product `l q` of elements of `Γ`, where `l` is the identity plus a part that
lowers the weights of a one-parameter subgroup of `Γ`, and `q` does not lower them. -/
theorem exists_lower_mul_upper [Infinite k] {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) (hσ : IsOneParameter P N σ) (hσΓ : ∀ s, σ s ∈ Γ) :
    ∃ F : MvPolynomial (n × n) k, eval (1 : Matrix n n k).coords F ≠ 0 ∧
      ∀ g ∈ Γ, eval (g : Matrix n n k).coords F ≠ 0 → ∃ l ∈ Γ, ∃ q ∈ Γ, g = l * q ∧ IsLowerFor P N l ∧ IsUpperFor P N q := by
  let c : GL n k →* GL n k := (MulAut.conj P⁻¹).toMonoidHom
  have hcapp (g : GL n k) : c g = P⁻¹ * g * P := by
    change P⁻¹ * g * P⁻¹⁻¹ = _
    rw [inv_inv]
  let Q : n × n → MvPolynomial (n × n) k := fun p ↦ ∑ i, ∑ j, C (((P⁻¹ : GL n k) : Matrix n n k) p.1 i * (P : Matrix n n k) j p.2) * X (i, j)
  have hQ (x : Matrix n n k) : evalMap Q x.coords = (((P⁻¹ : GL n k) : Matrix n n k) * x * (P : Matrix n n k)).coords := funext fun p ↦ by
    change eval _ (∑ i, ∑ j, _) = (((P⁻¹ : GL n k) : Matrix n n k) * x * (P : Matrix n n k)) p.1 p.2
    rw [map_sum, Matrix.mul_apply]
    simp only [map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply, Finset.sum_mul, Matrix.coords]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hF (x : Matrix n n k) : eval x.coords (aeval Q (∏ j, (cellBlockPoly N k (N j)).det)) = cellMinor N (((P⁻¹ : GL n k) : Matrix n n k) * x * (P : Matrix n n k)) := by
    rw [← eval_evalMap, hQ, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [RingHom.map_det, map_cellBlockPoly]
  refine ⟨aeval Q (∏ j, (cellBlockPoly N k (N j)).det), ?_, fun g hg hgF ↦ ?_⟩
  · rw [hF, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 (a : ℤ) : cellBlock N a (1 : Matrix n n k) = 1 := by
      ext i j
      rw [cellBlock]
      split_ifs with h h'
      · rfl
      · rw [Matrix.one_apply_ne fun h0 : i = j ↦ h' (h0 ▸ h)]
      · rfl
    rw [cellMinor]
    simp only [h1, det_one]
    rw [Finset.prod_const_one]
    exact one_ne_zero
  · rw [hF, ← Units.val_mul, ← Units.val_mul, ← hcapp] at hgF
    obtain ⟨_, ⟨q, hq, rfl⟩, hqc⟩ := cellUpper_mem (hΓ.map_conj P⁻¹) (χ := N) (fun s ↦ ⟨c (σ s), ⟨σ s, hσΓ s, rfl⟩, by rw [hcapp, hσ]⟩) ⟨g, hg, rfl⟩ hgF
    have hqc' : ((P⁻¹ * q * P : GL n k) : Matrix n n k) = cellUpper N ((c g : GL n k) : Matrix n n k) := by
      rw [← hcapp]
      exact hqc
    refine ⟨g * q, mul_mem hg hq, q⁻¹, inv_mem hq, by group, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have h1 : P⁻¹ * (g * q) * P = c g * (P⁻¹ * q * P) := by
        rw [hcapp]
        group
      rw [h1, Units.val_mul, hqc']
      exact mul_cellUpper_apply hgF hij
    · by_contra hne
      have h1 : P⁻¹ * q⁻¹ * P = (P⁻¹ * q * P)⁻¹ := by group
      rw [h1, Matrix.coe_units_inv] at hne
      have h2 := inv_apply_of_upper (χ := N) (P⁻¹ * q * P).isUnit (fun l j h ↦ by
        by_contra hlt
        rw [hqc'] at h
        exact h (cellUpper_apply_eq_zero hgF (not_le.mp hlt))) i j hne
      lia

end Basis

end Subgroup
