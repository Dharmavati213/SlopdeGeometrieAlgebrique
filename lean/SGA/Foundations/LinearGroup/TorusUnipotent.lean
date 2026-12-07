/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import SGA.Foundations.LinearGroup.TriangularTori

/-!
# A triangular group is the product of a torus and its unipotent part

Let `k` be an algebraically closed field, and `B` a closed irreducible subgroup of `GL n k` which stabilizes a complete flag.

* `Subgroup.exists_lift_torsion`: finite groups of eigenvalues, of order prime to the characteristic, can be lifted to `B`.
* `exists_torusHom_of_basis`: the torus that is diagonal in a given basis, with given characters.
* `Subgroup.exists_torus_mul_unipotent`: there is a torus `T` in `B` such that every element of `B` is the product of an element of `T` and a unipotent
  element. So `B = T N`.

The proof: the eigenvalues of the elements of `B` form a torus. Lift its points of order `ℓ ^ j` to `B`, for a large `j`, choose eigenvectors, and take the
torus with the same eigenvectors. It is in `B`, because the equations of `B` have bounded degree.
-/

open MvPolynomial Matrix

section Flags

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {x : ℕ → n → k}

omit [DecidableEq n] in
/-- In a complete flag, each vector is outside of the span of the vectors before. -/
lemma Matrix.notMem_flagOf_of_eq_top (h : flagOf x (Fintype.card n) = ⊤) {i : ℕ} (hi : i < Fintype.card n) : x i ∉ flagOf x i := fun hx ↦ by
  have hone (v : n → k) : Module.finrank k (Submodule.span k {v}) ≤ 1 := (finrank_span_le_card ({v} : Set (n → k))).trans (by simp)
  have key (m : ℕ) : Module.finrank k (flagOf x m) ≤ m := by
    induction m with
    | zero =>
      rw [show flagOf x 0 = ⊥ from rfl, finrank_bot]
    | succ m ih => exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ih (hone _))
  have key' (m : ℕ) : Module.finrank k (flagOf x (i + 1 + m)) ≤ i + m := by
    induction m with
    | zero =>
      have h1 : flagOf x (i + 1) = flagOf x i := sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      rw [add_zero, add_zero, h1]
      exact key i
    | succ m ih =>
      have h1 : Module.finrank k (flagOf x (i + 1 + m + 1)) ≤ Module.finrank k (flagOf x (i + 1 + m)) + 1 :=
        (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left (hone _) _)
      exact h1.trans (Nat.add_le_add_right ih 1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hi
  have h1 := key' m
  rw [show i + 1 + m = Fintype.card n by lia, h, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  lia

omit [DecidableEq n] in
/-- Vectors, each in one step of a complete flag and not in the step before, form a basis. -/
lemma Matrix.exists_basis_of_flagOf (h : flagOf x (Fintype.card n) = ⊤) (b : Fin (Fintype.card n) → n → k) 
    (hb : ∀ i : Fin (Fintype.card n), b i ∈ flagOf x (i + 1)) (hb' : ∀ i : Fin (Fintype.card n), b i ∉ flagOf x i) : ∃ β : Module.Basis (Fin (Fintype.card n)) k (n → k), ∀ i, β i = b i := by
  have key (m : ℕ) (hm : m ≤ Fintype.card n) : flagOf x m ≤ Submodule.span k (Set.range b) := by
    induction m with
    | zero => exact bot_le
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      refine sup_le ih' ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hb ⟨m, hm⟩)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have ha : a ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul, add_zero] at huv
        exact hb' ⟨m, hm⟩ (huv ▸ hu)
      have h1 : x m = a⁻¹ • (b ⟨m, hm⟩ - u) := by
        rw [← huv, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨_, rfl⟩) (ih' hu))
  have hspan : ⊤ ≤ Submodule.span k (Set.range b) := h ▸ key _ le_rfl
  refine ⟨basisOfTopLeSpanOfCardEqFinrank b hspan ?_, fun i ↦ ?_⟩
  · rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card]
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]

end Flags

/-- The torus that is diagonal in a given basis, with given characters. -/
lemma exists_torusHom_of_basis {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (b : Module.Basis n k (n → k)) (χ : n → Fin r → ℤ) :
    ∃ τ : (Fin r → kˣ) →* GL n k, ∀ t i, (τ t : Matrix n n k) *ᵥ b i = (torusWeight t (χ i) : k) • b i := by
  let D (t : Fin r → kˣ) : Matrix n n k := LinearMap.toMatrix' (b.constr k fun i ↦ (torusWeight t (χ i) : k) • b i)
  have hD (t : Fin r → kˣ) (i : n) : D t *ᵥ b i = (torusWeight t (χ i) : k) • b i := by
    rw [LinearMap.toMatrix'_mulVec, Module.Basis.constr_basis]
  have hext {a a' : Matrix n n k} (h : ∀ i, a *ᵥ b i = a' *ᵥ b i) : a = a' := by
    have h1 : mulVecLin a = mulVecLin a' := b.ext h
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h1 v)
  let δ : (Fin r → kˣ) →* Matrix n n k :=
    { toFun := D
      map_one' := hext fun i ↦ by rw [hD, torusWeight_one, Units.val_one, one_smul, one_mulVec]
      map_mul' := fun t t' ↦ hext fun i ↦ by
        rw [hD, ← mulVec_mulVec, hD, mulVec_smul, hD, smul_smul, torusWeight_mul, Units.val_mul, mul_comm] }
  exact ⟨δ.toHomUnits, hD⟩

namespace Subgroup

section Lift

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {x : ℕ → n → k}

/-- Let `B` be a closed group which stabilizes a complete flag, and `e` the homomorphism of the eigenvalues. Let `θ` be a homomorphism from a group in which
`q ^ (ℓ ^ j) = 1`, with values in `e B`, and `ℓ` a prime number that is invertible in the field. Then `θ` lifts to `B`. -/
theorem exists_lift_torsion {B : Subgroup (GL n k)} (hB : B.IsZariskiClosed) (hBx : B ≤ flagStabilizer x) {d : ℕ} (hd : flagOf x d = ⊤)
    {e : flagStabilizer x →* (Fin d → kˣ)} (he : ∀ g, e g = 1 ↔ (g : GL n k) ∈ flagUnipotent x 1) {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : (ℓ : k) ≠ 0) (j : ℕ)
    {Q : Type*} [Group Q] (θ : Q →* (Fin d → kˣ)) (hθ : ∀ q, θ q ^ ℓ ^ j = 1) (hθB : ∀ q, ∃ b : B, e (inclusion hBx b) = θ q) :
    ∃ σ : Q →* B, ∀ q, e (inclusion hBx (σ q)) = θ q := by
  let m := ℓ ^ j
  have hm0 : NeZero m := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  let ε : B →* (Fin d → kˣ) := e.comp (inclusion hBx)
  have hε (h : B) : ε h = 1 ↔ (h : GL n k) ∈ flagUnipotent x 1 := he _
  -- the elements whose eigenvalues have order `m`
  let E : Subgroup B := ((powMonoidHom m).comp ε).ker
  have hE (h : B) : h ∈ E ↔ ε h ^ m = 1 := Iff.rfl
  let ι : E →* GL n k := B.subtype.comp E.subtype
  have hιinj : Function.Injective ι := fun a b hab ↦ Subtype.ext (Subtype.ext hab)
  let N (i : ℕ) : Subgroup E := (flagUnipotent x (i + 1)).comap ι
  have hN0 (a : E) : a ∈ N 0 ↔ ε a = 1 := (hε a).symm
  have hchain {m' : ℕ} (hm' : (m' : k) ≠ 0) : IsDivisibleChain N m' := by
    refine isDivisibleChain_flagUnipotent ι (fun a ↦ hBx (a : B).2) hm' fun a ha ↦ ?_
    obtain ⟨y, hyH, hy, hyj⟩ := exists_root_of_mem_flagUnipotent hB hBx hd hm' (a : B).2 ha
    have hy1 : ε ⟨y, hyH⟩ = 1 := (hε _).mpr (hyj 0 ha)
    refine ⟨⟨⟨y, hyH⟩, (hE _).mpr (by rw [hy1, one_pow])⟩, hιinj ?_, hyj⟩
    rw [map_pow]
    exact hy
  have hNr : N d = ⊥ := by
    refine eq_bot_iff.mpr fun a ha ↦ hιinj ?_
    have h1 : ι a ∈ flagUnipotent x d := flagUnipotent_anti (Nat.le_succ d) ha
    rw [flagUnipotent_eq_bot hd] at h1
    rw [map_one]
    exact h1
  -- the index of `N 0`
  let π : E →* (Fin d → rootsOfUnity m k) := MonoidHom.pi fun i ↦
    ((Pi.evalMonoidHom _ i).comp (ε.comp E.subtype)).codRestrict (rootsOfUnity m k) fun a ↦ (mem_rootsOfUnity m _).mpr (congrFun ((hE a).mp a.2) i)
  have hπ (a : E) : π a = 1 ↔ ε a = 1 := by
    constructor
    · exact fun h ↦ funext fun i ↦ congrArg Subtype.val (congrFun h i)
    · exact fun h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have hker : π.ker = N 0 := Subgroup.ext fun a ↦ (hπ a).trans (hN0 a).symm
  have hpow (y : Fin d → rootsOfUnity m k) : y ^ ℓ ^ j = 1 := funext fun i ↦ Subtype.ext ((mem_rootsOfUnity m _).mp (y i).2)
  have hidx : (N 0).index = Nat.card π.range := by rw [← hker, index_ker]
  have hidx' : ((N 0).index : k) ≠ 0 := by
    rw [hidx]
    exact natCast_card_ne_zero hℓ hk (j := j) fun q ↦ Subtype.ext (hpow q)
  obtain ⟨F, hFN, hFN'⟩ := exists_complement_of_chain d (hchain hidx') hNr rfl (fun h ↦ hidx' (by rw [h, Nat.cast_zero]))
  have hN0n : (N 0).Normal := (hchain hidx').normal 0
  -- the eigenvalues are injective on the complement
  let ρ : F →* (Fin d → kˣ) := (ε.comp E.subtype).comp F.subtype
  have hρ : Function.Injective ρ := (injective_iff_map_eq_one ρ).mpr fun f hf ↦ Subtype.ext (by
    have h1 : (f : E) ∈ F ⊓ N 0 := ⟨f.2, (hN0 _).mpr hf⟩
    rw [hFN] at h1
    exact h1)
  have hrange (q : Q) : θ q ∈ ρ.range := by
    obtain ⟨b, hb⟩ := hθB q
    have hbE : b ∈ E := (hE b).mpr (by
      change (e (inclusion hBx b)) ^ m = 1
      rw [hb]
      exact hθ q)
    have h1 : (⟨b, hbE⟩ : E) ∈ F ⊔ N 0 := hFN' ▸ trivial
    obtain ⟨f, hf, a, ha, hfa⟩ := (mem_sup_of_normal_right (t := N 0)).mp h1
    refine ⟨⟨f, hf⟩, ?_⟩
    change ε (f : B) = θ q
    have h2 : ε (f : B) * ε (a : B) = ε b := by
      rw [← map_mul, ← coe_mul, hfa]
    rw [(hN0 a).mp ha, mul_one] at h2
    rw [h2]
    exact hb
  let ρ' : F ≃* ρ.range := MonoidHom.ofInjective hρ
  refine ⟨(E.subtype.comp F.subtype).comp (ρ'.symm.toMonoidHom.comp (θ.codRestrict ρ.range hrange)), fun q ↦ ?_⟩
  have h1 : ρ (ρ'.symm ⟨θ q, hrange q⟩) = θ q := congrArg Subtype.val (ρ'.apply_symm_apply ⟨θ q, hrange q⟩)
  exact h1

end Lift

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {x : ℕ → n → k}

/-- A torus with given eigenvectors is in a closed group `B`, if its points of order `N` are in `B`, where `N` is large. The bound for `N` depends only on the
group and the characters. -/
theorem exists_bound_torus_mem {B : Subgroup (GL n k)} (hB : B.IsZariskiClosed) {r : ℕ} (χ : n → Fin r → ℤ) :
    ∃ N₀ : ℕ, ∀ N > N₀, (N : k) ≠ 0 → ∀ (b : Module.Basis n k (n → k)) (τ : (Fin r → kˣ) →* GL n k),
      (∀ t i, (τ t : Matrix n n k) *ᵥ b i = (torusWeight t (χ i) : k) • b i) → (∀ t, t ^ N = 1 → τ t ∈ B) → ∀ t, τ t ∈ B := by
  classical
  let Z : Set (n × n → k) := {x | ∃ g ∈ B, ∀ i j, (g : Matrix n n k) i j = x (i, j)}
  obtain ⟨S, hS⟩ : (vanishingIdeal k Z).FG := IsNoetherian.noetherian _
  let D := ∑ P ∈ S, P.totalDegree
  let M := ∑ i, ∑ c, (χ i c).natAbs
  have hM (i : n) (c : Fin r) : (χ i c).natAbs ≤ M :=
    (Finset.single_le_sum (f := fun c ↦ (χ i c).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ c, (χ i c).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨2 * M * D, fun N hN hNk b τ hτ hτN t ↦ ?_⟩
  have hN0 : 0 < N := (Nat.zero_le _).trans_lt hN
  have : NeZero (N : k) := ⟨hNk⟩
  -- the projections to the eigenspaces
  let proj (i : n) : Matrix n n k := LinearMap.toMatrix' ((b.coord i).smulRight (b i))
  have hproj (i i' : n) : proj i *ᵥ b i' = if i' = i then b i else 0 := by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  have hext {a a' : Matrix n n k} (h : ∀ i, a *ᵥ b i = a' *ᵥ b i) : a = a' := by
    have h1 : mulVecLin a = mulVecLin a' := b.ext h
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h1 v)
  have hτproj (t : Fin r → kˣ) : (τ t : Matrix n n k) = ∑ i, (torusWeight t (χ i) : k) • proj i := hext fun i' ↦ by
    rw [hτ, sum_mulVec, Finset.sum_eq_single i' (fun i _ hi ↦ by rw [smul_mulVec, hproj, ite_eq_right hi.symm, smul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), smul_mulVec, hproj, ite_eq_left rfl]
  -- one coordinate of the torus
  have key (c : Fin r) (s : kˣ) : τ (Function.update 1 c s) ∈ B := by
    let w (p : n × n) : Polynomial k := ∑ i, Polynomial.C (proj i p.1 p.2) * Polynomial.X ^ (χ i c + M).toNat
    have hwdeg (p : n × n) : (w p).natDegree ≤ 2 * M := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hM i c; lia)
    have hw (p : n × n) (s : kˣ) : (w p).eval (s : k) = (s : k) ^ M * (τ (Function.update 1 c s) : Matrix n n k).coords p := by
      change _ = (s : k) ^ M * (τ (Function.update 1 c s) : Matrix n n k) p.1 p.2
      rw [hτproj, Matrix.sum_apply, Finset.mul_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul, torusWeight_update]
      have h1 : (s : k) ^ (χ i c + M).toNat = ((s ^ M * s ^ χ i c : kˣ) : k) := by
        rw [← zpow_natCast s M, ← zpow_add, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (by have := hM i c; lia), add_comm]
      rw [h1, Units.val_mul, Units.val_pow_eq_pow_val]
      ring
    have hP (P : MvPolynomial (n × n) k) (hPS : P ∈ S) (s : kˣ) : eval (τ (Function.update 1 c s) : Matrix n n k).coords P = 0 := by
      have hPD : P.totalDegree ≤ D := Finset.single_le_sum (f := fun P : MvPolynomial (n × n) k ↦ P.totalDegree) (fun _ _ ↦ Nat.zero_le _) hPS
      have hαD (α : n × n →₀ ℕ) (hα : α ∈ P.support) : ∑ p, α p ≤ D := by
        refine le_trans (le_of_eq ?_) ((le_totalDegree hα).trans hPD)
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      let W : Polynomial k := ∑ α ∈ P.support, Polynomial.C (P.coeff α) * (Polynomial.X ^ (M * (D - ∑ p, α p)) * ∏ p, w p ^ α p)
      have hWdeg : W.natDegree ≤ 2 * M * D := Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
        have h1 : (∏ p, w p ^ α p).natDegree ≤ 2 * M * ∑ p, α p := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ ↦ (Polynomial.natDegree_pow_le).trans ?_
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ (hwdeg p)
        rw [Polynomial.natDegree_X_pow]
        refine (Nat.add_le_add_left h1 _).trans ?_
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (hαD α hα)
        rw [ha, Nat.add_sub_cancel_left]
        nlinarith [Nat.zero_le (M * a)]
      have hW (s : kˣ) : W.eval (s : k) = (s : k) ^ (M * D) * eval (τ (Function.update 1 c s) : Matrix n n k).coords P := by
        rw [Polynomial.eval_finsetSum, eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
        simp only [Polynomial.eval_pow, hw, mul_pow, Finset.prod_mul_distrib]
        have h1 : (s : k) ^ (M * (D - ∑ p, α p)) * ∏ p : n × n, ((s : k) ^ M) ^ α p = (s : k) ^ (M * D) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (hαD α hα)]
        rw [← h1]
        ring
      have hW0 : W = 0 := by
        obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' W (Polynomial.nthRootsFinset N (1 : k)) (fun s hs ↦ ?_) ?_
        · rw [Polynomial.mem_nthRootsFinset hN0] at hs
          have hs0 : s ≠ 0 := fun h ↦ by
            rw [h, zero_pow hN0.ne'] at hs
            exact zero_ne_one hs
          have h1 := hW (Units.mk0 s hs0)
          rw [Units.val_mk0] at h1
          rw [h1]
          have h2 : τ (Function.update 1 c (Units.mk0 s hs0)) ∈ B := hτN _ (funext fun c' ↦ by
            by_cases hc : c' = c
            · subst hc
              rw [Pi.pow_apply, Function.update_self]
              exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hs]; rfl)
            · rw [Pi.pow_apply, Function.update_of_ne hc, Pi.one_apply, one_pow])
          have h3 : P ∈ vanishingIdeal k Z := hS ▸ Ideal.subset_span hPS
          rw [mem_vanishingIdeal_iff_eval.mp h3 _ ⟨_, h2, fun i j ↦ rfl⟩, mul_zero]
        · rw [hζ.card_nthRootsFinset]
          exact hWdeg.trans_lt hN
      have h1 := hW s
      rw [hW0, Polynomial.eval_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (Units.ne_zero s))
    refine (mem_matrixSet_iff _).mp (isZariskiClosed_iff.mp hB _ fun f hf ↦ ?_)
    have h1 : f ∈ Ideal.span (S : Set (MvPolynomial (n × n) k)) := hS.symm ▸ hf
    induction h1 using Submodule.span_induction with
    | mem P hPS => exact hP P hPS s
    | zero => rw [map_zero]
    | add P P' hP1 hP2 ih ih' => rw [map_add, ih (hS ▸ hP1), ih' (hS ▸ hP2), add_zero]
    | smul a P hP1 ih => rw [smul_eq_mul, map_mul, ih (hS ▸ hP1), mul_zero]
  have h1 (s : Finset (Fin r)) : τ (fun c ↦ if c ∈ s then t c else 1) ∈ B := by
    induction s using Finset.induction_on with
    | empty =>
      have h2 : (fun c : Fin r ↦ if c ∈ (∅ : Finset (Fin r)) then t c else 1) = 1 := funext fun c ↦ by simp
      rw [h2, map_one]
      exact one_mem _
    | insert a s ha ih =>
      have h2 : (fun c : Fin r ↦ if c ∈ insert a s then t c else 1) = (Function.update 1 a (t a) : Fin r → kˣ) *
          (fun c ↦ if c ∈ s then t c else 1 : Fin r → kˣ) := funext fun c ↦ by
        by_cases hc : c = a
        · subst hc
          simp [ha]
        · simp [hc, Function.update_of_ne]
      rw [h2, map_mul]
      exact mul_mem (key a (t a)) ih
  have h2 := h1 Finset.univ
  simpa using h2

/-- Let `B` be a closed irreducible group of matrices over an algebraically closed field, which stabilizes a complete flag. There is a torus `T` in `B` such
that every element of `B` is the product of a unipotent element and an element of `T`. -/
theorem exists_torus_mul_unipotent {B : Subgroup (GL n k)} (hB : B.IsZariskiClosed) (hirr : B.IsIrreducibleGroup) (hBx : B ≤ flagStabilizer x)
    (hx : flagOf x (Fintype.card n) = ⊤) : ∃ (r : ℕ) (τ : (Fin r → kˣ) →* GL n k), IsTorusHom τ ∧ (∀ t, τ t ∈ B) ∧
      ∀ b ∈ B, ∃ t, b * (τ t)⁻¹ ∈ flagUnipotent x 1 := by
  classical
  let d := Fintype.card n
  -- the eigenvalues
  choose e₀ he₀ he₀' using fun i : Fin d ↦ exists_eigenvalue x i
  let e : flagStabilizer x →* (Fin d → kˣ) := MonoidHom.pi e₀
  have he (g : flagStabilizer x) : e g = 1 ↔ (g : GL n k) ∈ flagUnipotent x 1 := by
    constructor
    · refine fun hg ↦ ⟨g.2, fun i u hu ↦ ?_⟩
      have key (i : ℕ) (hi : i ≤ d) (u : n → k) (hu : u ∈ flagOf x i) : (((g : GL n k) : Matrix n n k) - 1) *ᵥ u ∈ flagOf x (i - 1) := by
        rw [sub_mulVec, one_mulVec]
        cases i with
        | zero =>
          rw [show u = 0 from hu, mulVec_zero, sub_self]
          exact zero_mem _
        | succ i =>
          have h1 := he₀ ⟨i, hi⟩ g u hu
          rwa [show e₀ ⟨i, hi⟩ g = 1 from congrFun hg ⟨i, hi⟩, Units.val_one, one_smul] at h1
      rcases le_total i d with hi | hi
      · exact key i hi u hu
      · exact flagOf_mono x (Nat.sub_le_sub_right hi 1) (key d le_rfl u (hx ▸ trivial))
    · intro hg
      refine funext fun i ↦ he₀' i g fun u hu ↦ ?_
      have h1 := hg.2 (i + 1) u hu
      rwa [sub_mulVec, one_mulVec] at h1
  have hxi (i : Fin d) : x i ∉ flagOf x i := notMem_flagOf_of_eq_top hx i.2
  have hxi' (i : Fin d) : x i ∈ flagOf x (i + 1) := (le_sup_right : _ ≤ flagOf x (i + 1)) (Submodule.mem_span_singleton_self _)
  let ε : B →* (Fin d → kˣ) := e.comp (inclusion hBx)
  have hε (i : Fin d) : (fun g ↦ (ε g i : k)) ∈ regularFunctions B.subtype := by
    obtain ⟨f, hf, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hxi i) inferInstance
    have hfU' (u : n → k) (hu : u ∈ flagOf x i) : f u = 0 := by
      have h1 : f u ∈ (flagOf x i).map f := ⟨u, hu, rfl⟩
      rwa [hfU] at h1
    have h1 : (fun g ↦ (ε g i : k)) = (f (x i))⁻¹ • fun g : B ↦ f ((B.subtype g : Matrix n n k) *ᵥ x i) := funext fun g ↦ by
      have h2 := hfU' _ (he₀ i (inclusion hBx g) (x i) (hxi' i))
      rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h2
      change (e₀ i (inclusion hBx g) : k) = (f (x i))⁻¹ * f (((g : GL n k) : Matrix n n k) *ᵥ x i)
      have h3 : f (((g : GL n k) : Matrix n n k) *ᵥ x i) = (e₀ i (inclusion hBx g) : k) * f (x i) := h2
      rw [h3, mul_comm, mul_inv_cancel_right₀ hf]
    rw [h1]
    exact Subalgebra.smul_mem _ (dual_mulVec_mem_regularFunctions B.subtype f (x i)) _
  obtain ⟨r, m, hsurj, himg⟩ := exists_torus_of_characters hB hirr ε hε
  let eq := Fintype.equivFin n
  let χ (p : n) : Fin r → ℤ := m (eq p)
  obtain ⟨N₀, hN₀⟩ := exists_bound_torus_mem hB χ
  -- a prime number that is invertible in `k`
  obtain ⟨ℓ, hℓ, hk⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
    by_cases h2 : (2 : k) = 0
    · refine ⟨3, Nat.prime_three, fun h3 ↦ one_ne_zero (α := k) ?_⟩
      have h4 : ((3 : ℕ) : k) = 2 + 1 := by norm_num
      rwa [h4, h2, zero_add] at h3
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2⟩
  let N := ℓ ^ N₀
  have hNN : N₀ < N := Nat.lt_pow_self hℓ.one_lt
  have hNk : (N : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hk
  have hN0 : NeZero N := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  -- the points of order `N` of the torus
  let Q := Fin r → rootsOfUnity N k
  let t₀ : Q →* (Fin r → kˣ) := MonoidHom.pi fun i ↦ (rootsOfUnity N k).subtype.comp (Pi.evalMonoidHom _ i)
  have ht₀ (q : Q) : t₀ q ^ N = 1 := funext fun i ↦ (mem_rootsOfUnity N _).mp (q i).2
  let θ : Q →* (Fin d → kˣ) := MonoidHom.pi fun i ↦ (torusWeightHom (m i)).comp t₀
  have hθ (q : Q) (i : Fin d) : θ q i = torusWeight (t₀ q) (m i) := rfl
  obtain ⟨σ, hσ⟩ := exists_lift_torsion hB hBx hx he hℓ hk N₀ θ (fun q ↦ by
    rw [← map_pow]
    have h1 : q ^ ℓ ^ N₀ = 1 := funext fun i ↦ Subtype.ext ((mem_rootsOfUnity N _).mp (q i).2)
    rw [h1, map_one]) fun q ↦ by
      obtain ⟨b, hb⟩ := hsurj (t₀ q)
      exact ⟨b, funext hb⟩
  have hQ : (Nat.card Q : k) ≠ 0 := natCast_card_ne_zero hℓ hk (j := N₀) fun q ↦ funext fun i ↦ Subtype.ext ((mem_rootsOfUnity N _).mp (q i).2)
  have hQf : Fintype Q := Fintype.ofFinite Q
  -- eigenvectors
  let v (i : Fin d) : n → k := ∑ q : Q, ((θ q i)⁻¹ : kˣ).1 • (((σ q : B) : GL n k) : Matrix n n k) *ᵥ x i
  have hσx (q : Q) (i : Fin d) : (((σ q : B) : GL n k) : Matrix n n k) *ᵥ x i - (θ q i : k) • x i ∈ flagOf x i := by
    have h1 := he₀ i (inclusion hBx (σ q)) (x i) (hxi' i)
    have h2 : e₀ i (inclusion hBx (σ q)) = θ q i := congrFun (hσ q) i
    rwa [h2] at h1
  have hv (i : Fin d) : v i - (Nat.card Q : k) • x i ∈ flagOf x i := by
    have h1 : v i - (Nat.card Q : k) • x i = ∑ q : Q, ((θ q i)⁻¹ : kˣ).1 • ((((σ q : B) : GL n k) : Matrix n n k) *ᵥ x i - (θ q i : k) • x i) := by
      have h2 : (Nat.card Q : k) • x i = ∑ _q : Q, x i := by
        rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [h1]
    exact sum_mem fun q _ ↦ Submodule.smul_mem _ _ (hσx q i)
  have hv1 (i : Fin d) : v i ∈ flagOf x (i + 1) := by
    have h1 := add_mem (flagOf_mono x (Nat.le_succ i) (hv i)) (Submodule.smul_mem _ (Nat.card Q : k) (hxi' i))
    rwa [sub_add_cancel] at h1
  have hv2 (i : Fin d) : v i ∉ flagOf x i := fun h ↦ by
    have h1 := sub_mem h (hv i)
    rw [sub_sub_cancel] at h1
    have h2 := Submodule.smul_mem _ (Nat.card Q : k)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ hQ, one_smul] at h2
    exact hxi i h2
  have hσv (q : Q) (i : Fin d) : (((σ q : B) : GL n k) : Matrix n n k) *ᵥ v i = (θ q i : k) • v i := by
    rw [mulVec_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun q' ↦ ?_
    rw [mulVec_smul, mulVec_mulVec, ← Units.val_mul, ← coe_mul, ← map_mul, smul_smul, Equiv.coe_mulLeft, map_mul θ, Pi.mul_apply, mul_inv,
      ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨β, hβ⟩ := exists_basis_of_flagOf hx v hv1 hv2
  let b : Module.Basis n k (n → k) := β.reindex eq.symm
  have hb (p : n) : b p = v (eq p) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hβ]
  obtain ⟨τ, hτ⟩ := exists_torusHom_of_basis b χ
  have hτB (t : Fin r → kˣ) : τ t ∈ B := hN₀ N hNN hNk b τ hτ (fun t ht ↦ by
    let q : Q := fun i ↦ ⟨t i, (mem_rootsOfUnity N _).mpr (congrFun ht i)⟩
    have h1 : τ t = σ q := by
      refine Units.ext ?_
      have h2 : mulVecLin (τ t : Matrix n n k) = mulVecLin (((σ q : B) : GL n k) : Matrix n n k) := b.ext fun p ↦ by
        rw [mulVecLin_apply, mulVecLin_apply, hτ, hb, hσv, hθ]
        rfl
      exact Matrix.mulVec_injective (funext fun w ↦ LinearMap.congr_fun h2 w)
    rw [h1]
    exact (σ q).2) t
  refine ⟨r, τ, ⟨b, χ, hτ⟩, hτB, fun g hg ↦ ?_⟩
  obtain ⟨t, ht⟩ := himg ⟨g, hg⟩
  refine ⟨t, ?_⟩
  have heτ (i : Fin d) : ε ⟨τ t, hτB t⟩ i = torusWeight t (m i) := by
    have h1 := he₀ i (inclusion hBx ⟨τ t, hτB t⟩) (v i) (hv1 i)
    have h2 : (τ t : Matrix n n k) *ᵥ v i = (torusWeight t (m i) : k) • v i := by
      have h3 := hτ t (eq.symm i)
      have h4 : b (eq.symm i) = v i := by rw [hb, Equiv.apply_symm_apply]
      have h5 : χ (eq.symm i) = m i := congrArg m (eq.apply_symm_apply i)
      rwa [h4, h5] at h3
    change (τ t : Matrix n n k) *ᵥ v i - (e₀ i (inclusion hBx ⟨τ t, hτB t⟩) : k) • v i ∈ flagOf x i at h1
    rw [h2, ← sub_smul] at h1
    by_contra hne
    have h3 : (torusWeight t (m i) : k) - (e₀ i (inclusion hBx ⟨τ t, hτB t⟩) : k) ≠ 0 := fun h ↦ hne (Units.ext (sub_eq_zero.mp h).symm)
    have h4 := Submodule.smul_mem _ ((torusWeight t (m i) : k) - (e₀ i (inclusion hBx ⟨τ t, hτB t⟩) : k))⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ h3, one_smul] at h4
    exact hv2 i h4
  have h1 : ε (⟨g, hg⟩ * ⟨τ t, hτB t⟩⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact funext fun i ↦ (ht i).trans (heτ i).symm
  exact (he _).mp h1

end Subgroup
