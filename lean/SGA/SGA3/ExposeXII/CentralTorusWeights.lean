/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.ConnectedCentralizers

/-!
# SGA 3, Exposé XII: subgroups of multiplicative type of a nilpotent group

Let `G` be a smooth connected affine group over an algebraically closed field, with a central maximal torus `K`.

* `injective_of_triangular`: algebra. Let `G` be a group of triangular matrices, and `D(M) ⟶ G` a homomorphism whose weights generate `M`. If every point of `G`
  is the product of a unipotent point and a point of the torus `D(ℤ ^ r)`, then `M → ℤ ^ r` is injective.
* `le_of_isMultSubgroup_of_le`: a subgroup of multiplicative type of `G` which contains `K` is equal to `K`.

This is used for 4.5. It is not numbered in SGA 3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

section Algebra

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [IsDomain C] {r : ℕ}
  {N : ℕ} {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j)
  {ρ : FieldPoints k C →* GL (Fin N) k} (hρ : ∀ (x : C →ₐ[k] k) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) k) i j = x (a i j))
  {M : Type u} [CommGroup M] (ψ : C →ₐ[k] MonoidAlgebra k M) (hψ : IsGroupAlgHom ψ)

omit [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C] in
include ha hψ in
/-- The projections to the spaces of weights. -/
lemma weightProjection_mul [DecidableEq M] (m m' : M) : (Matrix.of fun i j ↦ (ψ (a i j)).coeff m : Matrix (Fin N) (Fin N) k) *
    (Matrix.of fun i j ↦ (ψ (a i j)).coeff m') = if m = m' then (Matrix.of fun i j ↦ (ψ (a i j)).coeff m) else 0 := by
  ext i j
  have h1 := congrArg (fun z : C →ₐ[k] MonoidAlgebra k (M × M) ↦ (z (a i j)).coeff (m, m')) hψ
  have h2 : ((mapChar (R := k) k (diagChar M)) (ψ (a i j))).coeff (m, m') = if m = m' then (ψ (a i j)).coeff m else 0 :=
    MonoidAlgebra.coeff_mapDomain_diag (ψ (a i j)) m m'
  have h3 := h2.symm.trans h1
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ha, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h3
  have h4 : ((Matrix.of fun i j ↦ (ψ (a i j)).coeff m : Matrix (Fin N) (Fin N) k) * (Matrix.of fun i j ↦ (ψ (a i j)).coeff m')) i j =
      if m = m' then (ψ (a i j)).coeff m else 0 := by
    rw [h3, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Eq.symm ((congrArg (fun z : MonoidAlgebra k (M × M) ↦ z.coeff (m, m')) (Algebra.TensorProduct.lift_tmul _ _ _ _ _)).trans ?_)
    exact MonoidAlgebra.coeff_mapDomain_inl_mul_mapDomain_inr (ψ (a i l)) (ψ (a l j)) m m'
  rw [h4]
  split_ifs <;> rfl

include ha hρ hψ in
/-- Let the group of points of `Spec C` stabilize a complete flag, and let `ψ : C → k[M]` be a homomorphism `D(M) ⟶ Spec C` whose weights generate `M`. Let
`v : M → ℤ ^ r` be a homomorphism, such that every point is the product of a unipotent point and a point of the torus `D(ℤ ^ r)`. Then `v` is injective. -/
theorem injective_of_triangular {x : ℕ → Fin N → k} (hx : ρ.range ≤ flagStabilizer x) (htop : flagOf x N = ⊤)
    (hM : ∀ M₁ : Subgroup M, (∀ i j m, (ψ (a i j)).coeff m ≠ 0 → m ∈ M₁) → M₁ = ⊤) (v : M →* TorusChar.{u} r)
    (hT : ∀ g ∈ ρ.range, ∃ t : Fin r → kˣ, g * (ρ (algPoint ((torusEval t).comp ((mapChar k v).comp ψ))))⁻¹ ∈ flagUnipotent x 1) :
    Function.Injective v := by
  classical
  let P (m : M) : Matrix (Fin N) (Fin N) k := Matrix.of fun i j ↦ (ψ (a i j)).coeff m
  have hP (m m' : M) : P m * P m' = if m = m' then P m else 0 := weightProjection_mul ha ψ hψ m m'
  -- linear conditions on the matrices of the points
  let lin (l : Module.Dual k (Fin N → k)) (w : Fin N → k) : C := ∑ i, ∑ j, (l (Pi.single i 1) * w j) • a i j
  have hlin (l : Module.Dual k (Fin N → k)) (w : Fin N → k) (B : Matrix (Fin N) (Fin N) k) :
      ∑ i, ∑ j, (l (Pi.single i 1) * w j) * B i j = l (B *ᵥ w) := by
    have h2 : B *ᵥ w = ∑ i, (∑ j, B i j * w j) • (Pi.single i 1 : Fin N → k) := by
      refine (pi_eq_sum_univ' _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rfl
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlinx (l : Module.Dual k (Fin N → k)) (w : Fin N → k) (y : C →ₐ[k] k) : y (lin l w) = l ((ρ (algPoint y) : Matrix (Fin N) (Fin N) k) *ᵥ w) := by
    rw [← hlin]
    simp only [lin, map_sum, map_smul, smul_eq_mul, hρ]
  have hlinP (l : Module.Dual k (Fin N → k)) (w : Fin N → k) (m : M) : (ψ (lin l w)).coeff m = l (P m *ᵥ w) := by
    rw [← hlin]
    simp only [lin, map_sum, map_smul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hzero (c : C) (h : ∀ y : C →ₐ[k] k, y c = 0) : c = 0 := by
    by_contra hc
    obtain ⟨y, hy⟩ := exists_algHom_ne_zero (Ω := k) hc
    exact hy (h y)
  have hst (y : C →ₐ[k] k) (i : ℕ) (w : Fin N → k) (hw : w ∈ flagOf x i) : (ρ (algPoint y) : Matrix (Fin N) (Fin N) k) *ᵥ w ∈ flagOf x i :=
    mem_flagStabilizer.mp (hx ⟨_, rfl⟩) i w hw
  -- the projections respect the flag
  have hPst (m : M) (i : ℕ) (w : Fin N → k) (hw : w ∈ flagOf x i) : P m *ᵥ w ∈ flagOf x i := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro l hl
    rw [← hlinP, hzero (lin l w) fun y ↦ ?_, map_zero]
    · rfl
    · rw [hlinx]
      exact (Submodule.mem_dualAnnihilator l).mp hl _ (hst y i w hw)
  -- the sum of the projections
  let F : Finset M := Finset.univ.biUnion fun p : Fin N × Fin N ↦ (ψ (a p.1 p.2)).coeff.support
  have hPF (m : M) (hm : m ∉ F) : P m = 0 := by
    ext i j
    by_contra hne
    exact hm (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
  have hsum : ∑ m ∈ F, P m = 1 := by
    let y₀ : C →ₐ[k] k := (evalChar (AlgHom.id k k) (1 : M →* k)).comp ψ
    have h1 : (ρ (algPoint y₀) : Matrix (Fin N) (Fin N) k) = ∑ m ∈ F, P m := by
      ext i j
      rw [hρ, AlgHom.comp_apply, Matrix.sum_apply]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (ψ (a i j))]
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun p : Fin N × Fin N ↦ (ψ (a p.1 p.2)).coeff.support) (Finset.mem_univ (i, j))) _
        fun m _ ↦ MonoidAlgebra.single_zero m, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine (evalChar_single _ _ _ _).trans ?_
      rw [MonoidHom.one_apply, _root_.mul_one]
      rfl
    have h2 : (∑ m ∈ F, P m) * ∑ m ∈ F, P m = ∑ m ∈ F, P m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem m hm fun m' _ hm' ↦ by rw [hP, ite_eq_right hm'.symm], hP, ite_eq_left rfl]
    rw [← h1] at h2 ⊢
    have h3 : ρ (algPoint y₀) * ρ (algPoint y₀) = ρ (algPoint y₀) := Units.ext h2
    rw [mul_eq_left.mp h3, Units.val_one]
  -- the weights on the steps of the flag
  have hxi (i : Fin N) : x i ∉ flagOf x i := notMem_flagOf_of_eq_top (by rw [Fintype.card_fin]; exact htop) (by rw [Fintype.card_fin]; exact i.2)
  choose f hf hfU using fun i : Fin N ↦ Submodule.exists_dual_map_eq_bot_of_notMem (hxi i) inferInstance
  have hf0 (i : Fin N) (w : Fin N → k) (hw : w ∈ flagOf x i) : f i w = 0 := by
    have h1 : f i w ∈ (flagOf x i).map (f i) := ⟨w, hw, rfl⟩
    rwa [hfU] at h1
  have hxi' (i : Fin N) : x i ∈ flagOf x (i + 1) := (le_sup_right : _ ≤ flagOf x (i + 1)) (Submodule.mem_span_singleton_self _)
  have hdec (i : Fin N) (w : Fin N → k) (hw : w ∈ flagOf x (i + 1)) : w - (f i w / f i (x i)) • x i ∈ flagOf x i := by
    obtain ⟨w', hw', z, hz, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add, hf0 i w' hw', zero_add, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (hf i), add_sub_cancel_right]
    exact hw'
  let wt (i : Fin N) (m : M) : k := f i (P m *ᵥ x i) / f i (x i)
  have hwt (i : Fin N) (m : M) (B : Matrix (Fin N) (Fin N) k) (hB : ∀ w ∈ flagOf x i, B *ᵥ w ∈ flagOf x i) :
      f i (B *ᵥ (P m *ᵥ x i)) = wt i m * f i (B *ᵥ x i) := by
    have h1 := hf0 i _ (hB _ (hdec i _ (hPst m _ _ (hxi' i))))
    rwa [mulVec_sub, mulVec_smul, map_sub, sub_eq_zero, map_smul, smul_eq_mul] at h1
  have hwtwt (i : Fin N) (m m' : M) : wt i m * wt i m' = if m = m' then wt i m else 0 := by
    have h1 := hwt i m (P m') (fun w hw ↦ hPst m' i w hw)
    rw [mulVec_mulVec, hP] at h1
    have h2 : wt i m * wt i m' = wt i m * f i (P m' *ᵥ x i) / f i (x i) := (mul_div_assoc _ _ _).symm
    rw [h2, ← h1]
    by_cases hmm : m' = m
    · subst hmm
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hmm, ite_eq_right (Ne.symm hmm), zero_mulVec, map_zero, zero_div]
  have hwtsum (i : Fin N) : ∑ m ∈ F, wt i m = 1 := by
    rw [← Finset.sum_div, ← map_sum, ← sum_mulVec, hsum, one_mulVec, div_self (hf i)]
  have hw₀ (i : Fin N) : ∃ m₀, ∀ m, wt i m = if m = m₀ then 1 else 0 := by
    obtain ⟨m₀, -, hm₀⟩ : ∃ m ∈ F, wt i m ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 := hwtsum i
      rw [Finset.sum_eq_zero hall] at h1
      exact zero_ne_one h1
    have h1 : wt i m₀ = 1 := by
      have h2 := hwtwt i m₀ m₀
      rw [ite_eq_left rfl] at h2
      exact mul_left_cancel₀ hm₀ (h2.trans (_root_.mul_one _).symm)
    refine ⟨m₀, fun m ↦ ?_⟩
    split_ifs with hm
    · rw [hm, h1]
    · have h2 := hwtwt i m m₀
      rwa [h1, _root_.mul_one, ite_eq_right hm] at h2
  choose w hw using hw₀
  -- the functions of the eigenvalues
  let E (i : Fin N) : C := (f i (x i))⁻¹ • lin (f i) (x i)
  have hψE (i : Fin N) : ψ (E i) = MonoidAlgebra.single (w i) 1 := by
    refine MonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hlinP, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have h1 := hw i m
    change f i (P m *ᵥ x i) / f i (x i) = _ at h1
    rw [inv_mul_eq_div, h1]
    exact if_congr eq_comm rfl rfl
  have hEu (i : Fin N) (y z : C →ₐ[k] k) (h : ρ (algPoint y) * (ρ (algPoint z))⁻¹ ∈ flagUnipotent x 1) : y (E i) = z (E i) := by
    rw [map_smul, map_smul, hlinx, hlinx]
    congr 1
    have h1 : ρ (algPoint y) = ρ (algPoint y) * (ρ (algPoint z))⁻¹ * ρ (algPoint z) := by rw [inv_mul_cancel_right]
    rw [← sub_eq_zero, ← map_sub]
    refine hf0 i _ ?_
    rw [h1, Units.val_mul, ← mulVec_mulVec]
    have h2 := h.2 (i + 1) _ (hst z (i + 1) _ (hxi' i))
    rwa [sub_mulVec, one_mulVec] at h2
  -- the weights generate
  have hgen : Subgroup.closure (Set.range w) = ⊤ := hM _ fun i j m hm ↦ by
    by_contra hmem
    have hne (l : Fin N) : m ≠ w l := fun h ↦ hmem (h ▸ Subgroup.subset_closure ⟨l, rfl⟩)
    have h1 : P m ∈ flagShift x 1 := fun l u hu ↦ by
      cases l with
      | zero =>
        rw [show u = 0 from hu, mulVec_zero]
        exact zero_mem _
      | succ l =>
        rcases Nat.lt_or_ge l N with hl | hl
        · have h2 := hdec ⟨l, hl⟩ _ (hPst m (l + 1) u hu)
          have h3 : f ⟨l, hl⟩ (P m *ᵥ u) = 0 := by
            have h4 := hf0 ⟨l, hl⟩ _ (hPst m l _ (hdec ⟨l, hl⟩ u hu))
            rw [mulVec_sub, mulVec_smul, map_sub, sub_eq_zero, map_smul, smul_eq_mul] at h4
            have h5 := hw ⟨l, hl⟩ m
            rw [ite_eq_right (hne _)] at h5
            change f ⟨l, hl⟩ (P m *ᵥ x l) / f ⟨l, hl⟩ (x l) = 0 at h5
            rw [h4, (div_eq_zero_iff.mp h5).resolve_right (hf ⟨l, hl⟩), mul_zero]
          rw [h3, zero_div, zero_smul, sub_zero] at h2
          exact h2
        · exact flagOf_mono x hl (htop ▸ trivial)
    have h2 (e : ℕ) : P m ^ (e + 1) = P m := by
      induction e with
      | zero => rw [zero_add, pow_one]
      | succ e ih => rw [pow_succ, ih, hP, ite_eq_left rfl]
    have h3 : P m = 0 := by
      rw [← h2 N]
      refine eq_zero_of_mem_flagShift htop (flagShift_anti (Nat.le_succ N) (pow_mem_flagShift h1 _))
    exact hm (congrFun (congrFun h3 i) j)
  refine (injective_iff_map_eq_one v).mpr fun m hmv ↦ ?_
  -- write the element with positive exponents
  obtain ⟨p, q, hpq⟩ : ∃ p q : Fin N → ℕ, m * ∏ i, w i ^ q i = ∏ i, w i ^ p i := by
    clear hmv
    have h1 : m ∈ Subgroup.closure (Set.range w) := hgen ▸ Subgroup.mem_top m
    induction h1 using Subgroup.closure_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      refine ⟨Pi.single i 1, 0, ?_⟩
      have h2 : ∏ j, w j ^ (Pi.single i 1 : Fin N → ℕ) j = w i := by
        rw [Finset.prod_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, pow_zero]) fun h ↦ (h (Finset.mem_univ _)).elim, Pi.single_eq_same,
          pow_one]
      rw [h2]
      simp
    | one => exact ⟨0, 0, by simp⟩
    | mul m m' _ _ h h' =>
      obtain ⟨p, q, hpq⟩ := h
      obtain ⟨p', q', hpq'⟩ := h'
      refine ⟨p + p', q + q', ?_⟩
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [← hpq, ← hpq']
      exact mul_mul_mul_comm _ _ _ _
    | inv m _ h =>
      obtain ⟨p, q, hpq⟩ := h
      refine ⟨q, p, ?_⟩
      rw [← hpq, inv_mul_cancel_left]
  have hψprod (e : Fin N → ℕ) : ψ (∏ i, E i ^ e i) = MonoidAlgebra.of k M (∏ i, w i ^ e i) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, map_pow, hψE]
    rfl
  have hval (t : Fin r → kˣ) (e : Fin N → ℕ) : (torusEval t).comp ((mapChar k v).comp ψ) (∏ i, E i ^ e i) = (torusChar t (v (∏ i, w i ^ e i)) : k) := by
    have h1 : ψ (∏ i, E i ^ e i) = MonoidAlgebra.single (∏ i, w i ^ e i) 1 := hψprod e
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h1]
    refine (congrArg (torusEval t) (mapChar_single (R := k) v _ _)).trans ?_
    rw [torusEval_single, _root_.one_mul]
  have hPQ : ∏ i, E i ^ p i = ∏ i, E i ^ q i := by
    rw [← sub_eq_zero]
    refine hzero _ fun y ↦ ?_
    obtain ⟨t, ht⟩ := hT _ ⟨algPoint y, rfl⟩
    have h1 (e : Fin N → ℕ) : y (∏ i, E i ^ e i) = (torusEval t).comp ((mapChar k v).comp ψ) (∏ i, E i ^ e i) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_pow, hEu i y _ ht]
    rw [map_sub, h1, h1, hval, hval, ← hpq, map_mul v, hmv, _root_.one_mul, sub_self]
  have h2 := congrArg ψ hPQ
  rw [hψprod, hψprod] at h2
  have h3 := MonoidAlgebra.of_injective h2
  rw [← hpq] at h3
  exact mul_eq_right.mp h3

end Algebra

end SGA.SGA3.ExposeXII
