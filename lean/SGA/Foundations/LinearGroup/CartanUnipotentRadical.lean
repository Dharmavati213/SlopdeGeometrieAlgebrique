/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.CartanUnipotent

/-!
# The centralizer of a maximal torus is in the product of the torus and a normal unipotent group

Let `Γ` be a closed irreducible (connected) group of matrices over an algebraically closed field, and `T` a maximal torus of `Γ`.

* `Subgroup.IsIrreducibleGroup.le_of_relIndex_ne_zero`: an irreducible group is in every closed group that contains a subgroup of finite index of it.
* `Subgroup.isIrreducibleGroup_unipotentPart`: the unipotent part of a connected nilpotent group is irreducible (connected).
* `Subgroup.exists_normal_irreducible`: a closed normal subgroup of `Γ` has an irreducible subgroup of finite index that is normal in `Γ`.
* `Subgroup.exists_normal_unipotent`: there is a closed irreducible normal unipotent subgroup `N` of `Γ` such that the centralizer of `T` in `Γ` is in `T N`.
-/

open MvPolynomial Matrix

universe u

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- Polynomials in the entries of a matrix are regular functions. -/
lemma eval_coords_mem_regularFunctions {Δ : Type*} [Group Δ] (ρ : Δ →* GL n k) (P : MvPolynomial (n × n) k) :
    (fun g ↦ eval (ρ g : Matrix n n k).coords P) ∈ regularFunctions ρ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact Subalgebra.algebraMap_mem _ a
  | add P Q hP hQ =>
    simp only [map_add]
    exact add_mem hP hQ
  | mul_X P p hP =>
    simp only [map_mul, eval_X]
    exact mul_mem hP (entry_mem_regularFunctions p.1 p.2)

namespace Subgroup

/-- An irreducible group is in every closed group that contains a subgroup of finite index of it. -/
lemma IsIrreducibleGroup.le_of_relIndex_ne_zero {Γ N : Subgroup (GL n k)} (hirr : Γ.IsIrreducibleGroup) (hN : N.IsZariskiClosed) (hi : N.relIndex Γ ≠ 0) : Γ ≤ N := by
  have : (N.subgroupOf Γ).FiniteIndex := ⟨hi⟩
  have h1 := hirr.eq_univ_of_finiteIndex (N := N.subgroupOf Γ)
    (J := {f | ∃ P ∈ vanishingIdeal k {x : n × n → k | ∃ g ∈ N, ∀ i j, (g : Matrix n n k) i j = x (i, j)}, f = fun g : Γ ↦ eval (Γ.subtype g : Matrix n n k).coords P})
    (by
      rintro _ ⟨P, -, rfl⟩
      exact eval_coords_mem_regularFunctions Γ.subtype P)
    fun g ↦ by
      constructor
      · rintro hg _ ⟨P, hP, rfl⟩
        exact mem_vanishingIdeal_iff_eval.mp hP _ ((mem_matrixSet_iff (g : GL n k)).mpr hg)
      · intro h
        refine (mem_matrixSet_iff (g : GL n k)).mp (isZariskiClosed_iff.mp hN _ fun P hP ↦ ?_)
        exact h _ ⟨P, hP, rfl⟩
  exact subgroupOf_eq_top.mp h1

/-- The image of an irreducible group is irreducible. -/
lemma isIrreducibleGroup_of_surjective {Δ : Type*} [Group Δ] {H : Subgroup (GL n k)} {ψ : Δ →* H} (hψ : Function.Surjective ψ)
    (h : IsIrreducibleFor (H.subtype.comp ψ) (Set.univ : Set Δ)) : H.IsIrreducibleGroup := by
  intro f hf f' hf' x _ y _ hx hy
  obtain ⟨x, rfl⟩ := hψ x
  obtain ⟨y, rfl⟩ := hψ y
  obtain ⟨z, -, hz, hz'⟩ := h _ (comp_mem_regularFunctions hf ψ) _ (comp_mem_regularFunctions hf' ψ) x trivial y trivial hx hy
  exact ⟨_, trivial, hz, hz'⟩

/-- The unipotent part of a triangular group, which is the product of a central torus and the unipotent part, is irreducible if the group is. -/
theorem isIrreducibleGroup_unipotentPart {Λ : Subgroup (GL n k)} (hirr : Λ.IsIrreducibleGroup) {x : ℕ → n → k} (hx : Λ ≤ flagStabilizer x)
    (htop : flagOf x (Fintype.card n) = ⊤) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ) (hτΛ : ∀ t, τ t ∈ Λ) (hcen : ∀ t, ∀ g ∈ Λ, Commute (τ t) g)
    (hdec : ∀ g ∈ Λ, ∃ t, (τ t)⁻¹ * g ∈ flagUnipotent x 1) : (Λ ⊓ flagUnipotent x 1).IsIrreducibleGroup := by
  classical
  choose t ht using fun g : Λ ↦ hdec g g.2
  have huniq {g : GL n k} {a b : Fin r → kˣ} (ha : (τ a)⁻¹ * g ∈ flagUnipotent x 1) (hb : (τ b)⁻¹ * g ∈ flagUnipotent x 1) : τ a = τ b := by
    have h1 : τ (a⁻¹ * b) ∈ flagUnipotent x 1 := by
      have h2 := mul_mem ha (inv_mem hb)
      have h3 : (τ a)⁻¹ * g * ((τ b)⁻¹ * g)⁻¹ = τ (a⁻¹ * b) := by
        rw [map_mul, map_inv]
        group
      rwa [h3] at h2
    have h2 := eq_one_of_torus_mem_flagUnipotent hτ htop h1
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2
  have hmul (g h : Λ) : τ (t (g * h)) = τ (t g) * τ (t h) := by
    rw [← map_mul]
    refine huniq (ht (g * h)) ?_
    have h1 : (τ (t g * t h))⁻¹ * ((g * h : Λ) : GL n k) = ((τ (t g))⁻¹ * (g : GL n k)) * ((τ (t h))⁻¹ * (h : GL n k)) := by
      have h2 := (hcen (t h) g g.2).inv_left
      rw [map_mul, MulMemClass.coe_mul, _root_.mul_inv_rev, mul_assoc, mul_assoc]
      rw [← mul_assoc (g : GL n k), ← h2.eq, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      have h3 : Commute ((τ (t h))⁻¹) ((τ (t g))⁻¹) := (((Commute.all (t h) (t g)).map τ).inv_left).inv_right
      rw [h3.eq]
      group
    rw [h1]
    exact mul_mem (ht g) (ht h)
  let H := Λ ⊓ flagUnipotent x 1
  let ψ : Λ →* H := MonoidHom.mk' (fun g ↦ ⟨(τ (t g))⁻¹ * g, Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem (hτΛ _)) g.2, ht g⟩⟩) fun g h ↦ Subtype.ext (by
    change (τ (t (g * h)))⁻¹ * ((g * h : Λ) : GL n k) = ((τ (t g))⁻¹ * (g : GL n k)) * ((τ (t h))⁻¹ * (h : GL n k))
    have h2 := (hcen (t h) g g.2).inv_left
    have h3 : Commute ((τ (t h))⁻¹) ((τ (t g))⁻¹) := (((Commute.all (t h) (t g)).map τ).inv_left).inv_right
    rw [hmul, MulMemClass.coe_mul, _root_.mul_inv_rev, h3.eq, mul_assoc, mul_assoc, ← mul_assoc _ (g : GL n k), h2.eq, mul_assoc])
  have hψ : Function.Surjective ψ := fun h ↦ by
    refine ⟨⟨h, h.2.1⟩, Subtype.ext ?_⟩
    change (τ (t ⟨h, h.2.1⟩))⁻¹ * (h : GL n k) = h
    have h1 : τ (t ⟨h, h.2.1⟩) = τ 1 := huniq (ht ⟨h, h.2.1⟩) (by
      rw [map_one, inv_one, one_mul]
      exact h.2.2)
    rw [h1, map_one, inv_one, one_mul]
  refine isIrreducibleGroup_of_surjective hψ ?_
  -- the weights are regular functions
  obtain ⟨b, χ, hb⟩ := hτ
  have hweight (i : n) : (fun g : Λ ↦ (torusWeight (t g) (χ i) : k)) ∈ regularFunctions Λ.subtype := by
    have hex : ∃ j, b i ∈ flagOf x j := ⟨Fintype.card n, by rw [htop]; trivial⟩
    have hspec := Nat.find_spec hex
    have hmin := fun j ↦ Nat.find_min hex (m := j)
    rcases hj : Nat.find hex with _ | j
    · rw [hj] at hspec
      exact (b.ne_zero i ((Submodule.mem_bot k).mp hspec)).elim
    · rw [hj] at hspec hmin
      obtain ⟨φ, hφ, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hmin j (Nat.lt_succ_self j)) inferInstance
      have hφ0 (u : n → k) (hu : u ∈ flagOf x j) : φ u = 0 := by
        have h1 : φ u ∈ (flagOf x j).map φ := ⟨u, hu, rfl⟩
        rwa [hφU] at h1
      have h1 (g : Λ) : (torusWeight (t g) (χ i) : k) = (φ (b i))⁻¹ * φ ((Λ.subtype g : Matrix n n k) *ᵥ b i) := by
        have h2 : (g : GL n k) = τ (t g) * ((τ (t g))⁻¹ * g) := by group
        have h3 := (ht g).2 (j + 1) (b i) hspec
        rw [Nat.add_sub_cancel, sub_mulVec, one_mulVec] at h3
        have h4 := mem_flagStabilizer.mp (hx (hτΛ (t g))) j _ h3
        rw [Nat.sub_zero, mulVec_sub, mulVec_mulVec, ← Units.val_mul, ← h2, hb] at h4
        have h5 := hφ0 _ h4
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h5
        rw [coe_subtype, h5, mul_comm, mul_assoc, mul_inv_cancel₀ hφ, mul_one]
      have h2 : (fun g : Λ ↦ (torusWeight (t g) (χ i) : k)) = (φ (b i))⁻¹ • fun g : Λ ↦ φ ((Λ.subtype g : Matrix n n k) *ᵥ b i) := funext h1
      rw [h2]
      exact Subalgebra.smul_mem _ (dual_mulVec_mem_regularFunctions Λ.subtype φ (b i)) _
  -- the matrices of the torus part
  have hmat (g : Λ) : (τ (t g) : Matrix n n k) = ∑ i, (torusWeight (t g) (χ i) : k) • LinearMap.toMatrix' ((b.coord i).smulRight (b i)) := by
    have h1 : mulVecLin (τ (t g) : Matrix n n k) = mulVecLin (∑ i, (torusWeight (t g) (χ i) : k) • LinearMap.toMatrix' ((b.coord i).smulRight (b i))) := b.ext fun j ↦ by
      rw [mulVecLin_apply, mulVecLin_apply, hb, sum_mulVec, Finset.sum_eq_single j]
      · rw [smul_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
      · intro i _ hij
        rw [smul_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij, zero_smul,
          smul_zero]
      · exact fun h ↦ (h (Finset.mem_univ j)).elim
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h1 v)
  have hentry (i j : n) : (fun g : Λ ↦ (τ (t g) : Matrix n n k) i j) ∈ regularFunctions Λ.subtype := by
    have h1 : (fun g : Λ ↦ (τ (t g) : Matrix n n k) i j) =
        ∑ l, (LinearMap.toMatrix' ((b.coord l).smulRight (b l)) i j) • fun g : Λ ↦ (torusWeight (t g) (χ l) : k) := by
      funext g
      rw [hmat, Matrix.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [h1]
    exact sum_mem fun l _ ↦ Subalgebra.smul_mem _ (hweight l) _
  have hinv (g : Λ) : (τ (t g))⁻¹ = τ (t g⁻¹) := by
    have h1 := hmul g⁻¹ g
    rw [inv_mul_cancel] at h1
    have h2 : τ (t 1) = τ 1 := huniq (ht 1) (by
      rw [map_one, inv_one, one_mul, OneMemClass.coe_one]
      exact one_mem _)
    rw [h2, map_one] at h1
    exact (eq_inv_of_mul_eq_one_left h1.symm).symm
  refine IsIrreducibleFor.of_entries hirr fun i j ↦ ?_
  have h1 : (fun g : Λ ↦ (H.subtype.comp ψ g : Matrix n n k) i j) = ∑ l, (fun g : Λ ↦ (τ (t g⁻¹) : Matrix n n k) i l) * fun g : Λ ↦ (Λ.subtype g : Matrix n n k) l j := by
    funext g
    rw [Finset.sum_apply]
    change (((τ (t g))⁻¹ * (g : GL n k) : GL n k) : Matrix n n k) i j = _
    rw [hinv, Units.val_mul, Matrix.mul_apply]
    rfl
  rw [h1]
  exact sum_mem fun l _ ↦ mul_mem (inv_mem_regularFunctions (hentry i l)) (entry_mem_regularFunctions l j)

variable [IsAlgClosed k] {Γ : Subgroup (GL n k)}

/-- A closed normal subgroup has an irreducible closed subgroup of finite index that is normal. -/
theorem exists_normal_irreducible {M : Subgroup (GL n k)} (hM : M.IsZariskiClosed) (hMn : ∀ γ ∈ Γ, ∀ g ∈ M, γ * g * γ⁻¹ ∈ M) :
    ∃ N ≤ M, N.IsZariskiClosed ∧ N.IsIrreducibleGroup ∧ N.relIndex M ≠ 0 ∧ ∀ γ ∈ Γ, ∀ g ∈ N, γ * g * γ⁻¹ ∈ N := by
  obtain ⟨N, hNM, hNc, hNi, hNf⟩ := exists_irreducible_finiteIndex hM
  refine ⟨N, hNM, hNc, hNi, hNf, fun γ hγ g hg ↦ ?_⟩
  let c := (MulAut.conj γ⁻¹).toMonoidHom
  have hconj : (N.map c).IsZariskiClosed := hNc.map_conj γ⁻¹
  have hMc : M.map c = M := by
    refine le_antisymm ?_ fun h hh ↦ ?_
    · rintro _ ⟨h, hh, rfl⟩
      exact hMn γ⁻¹ (inv_mem hγ) h hh
    · refine ⟨γ * h * γ⁻¹, hMn γ hγ h hh, ?_⟩
      change γ⁻¹ * (γ * h * γ⁻¹) * γ⁻¹⁻¹ = h
      group
  have hfin : (N.map c).relIndex M ≠ 0 := by
    have h1 : (N.map c).relIndex (M.map c) ≠ 0 := by
      rw [relIndex_map_map_of_injective N M (MulAut.conj γ⁻¹).injective]
      exact hNf
    rwa [hMc] at h1
  have hfin' : (N.map c).relIndex N ≠ 0 := fun h ↦ hfin (relIndex_eq_zero_of_le_right hNM h)
  obtain ⟨h, hh, hhg⟩ := hNi.le_of_relIndex_ne_zero hconj hfin' hg
  have h1 : γ * g * γ⁻¹ = h := by
    rw [← hhg]
    change γ * (γ⁻¹ * h * γ⁻¹⁻¹) * γ⁻¹ = h
    group
  rw [h1]
  exact hh

/-- Let `Γ` be a closed irreducible group of matrices over an algebraically closed field, and `τ` a maximal torus of `Γ`. There is a closed irreducible normal unipotent
subgroup `N` of `Γ`, such that every element of `Γ` which commutes with the torus is the product of an element of the torus and an element of `N`. -/
theorem exists_normal_unipotent (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ) (hτΓ : ∀ t, τ t ∈ Γ)
    (hmax : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ) :
    ∃ (N : Subgroup (GL n k)) (x : ℕ → n → k), N ≤ Γ ∧ N.IsZariskiClosed ∧ N.IsIrreducibleGroup ∧ (∀ γ ∈ Γ, ∀ g ∈ N, γ * g * γ⁻¹ ∈ N) ∧ N ≤ flagUnipotent x 1 ∧
      flagOf x (Fintype.card n) = ⊤ ∧ ∀ g ∈ Γ, (∀ t, Commute g (τ t)) → ∃ t, (τ t)⁻¹ * g ∈ N := by
  classical
  let Λ : Subgroup (GL n k) := Γ ⊓ centralizer (Set.range τ)
  obtain ⟨hΛc, hΛi⟩ := isIrreducibleGroup_centralizer_torus hΓ hirr hτ hτΓ
  have hΛn : Group.IsNilpotent Λ := isNilpotent_centralizer_torus hΓ hirr hτ hτΓ hmax
  have hτcomm (t t' : Fin r → kˣ) : Commute (τ t) (τ t') := (Commute.all t t').map τ
  have hτΛ (t : Fin r → kˣ) : τ t ∈ Λ := ⟨hτΓ t, mem_centralizer_iff.mpr (by rintro _ ⟨t', rfl⟩; exact hτcomm t' t)⟩
  have hcen (t : Fin r → kˣ) (g : GL n k) (hg : g ∈ Λ) : Commute (τ t) g := mem_centralizer_iff.mp hg.2 _ ⟨t, rfl⟩
  obtain ⟨r', σ, x, hσ, hσΛ, -, hx, htop, hdec⟩ := exists_torus_prod_unipotent hΛc hΛi
  have hdec' (g : GL n k) (hg : g ∈ Λ) : ∃ t, (τ t)⁻¹ * g ∈ flagUnipotent x 1 := by
    obtain ⟨⟨q₁, q₂⟩, ⟨⟨s, hs⟩, ⟨-, hq₂⟩, hq⟩, -⟩ := hdec g hg
    obtain ⟨t, ht⟩ := hmax σ hσ (fun s ↦ (hσΛ s).1) (fun t s ↦ hcen t _ (hσΛ s)) s
    refine ⟨t, ?_⟩
    have h1 : (τ t)⁻¹ * g = q₂ := by
      rw [ht, hs, ← hq]
      exact inv_mul_cancel_left q₁ q₂
    rw [h1]
    exact hq₂
  let H := Λ ⊓ flagUnipotent x 1
  have hHi : H.IsIrreducibleGroup := isIrreducibleGroup_unipotentPart hΛi hx htop hτ hτΛ hcen hdec'
  have hpow {g : GL n k} {y : ℕ → n → k} {d : ℕ} (hd : flagOf y d = ⊤) (hg : g ∈ flagUnipotent y 1) : ((g : Matrix n n k) - 1) ^ d = 0 :=
    eq_zero_of_mem_flagShift hd (pow_mem_flagShift hg.2 d)
  -- unipotent elements of `Λ` are in `H`
  have hHmem (g : GL n k) (hg : g ∈ Λ) (hnil : IsNilpotent ((g : Matrix n n k) - 1)) : g ∈ H := by
    obtain ⟨t, ht⟩ := hdec' g hg
    let u := (τ t)⁻¹ * g
    have hgu : g = τ t * u := by simp [u]
    have hcomm : Commute (τ t) u := (Commute.refl (τ t)).inv_right.mul_right (hcen t g hg)
    have hgu' : Commute g u := by
      rw [hgu]
      exact hcomm.mul_left (Commute.refl u)
    have hcM {a b : GL n k} (h : Commute a b) : Commute (a : Matrix n n k) (b : Matrix n n k) := congrArg Units.val h.eq
    have h1 : IsNilpotent ((τ t : Matrix n n k) - 1) := by
      have h2 : (τ t : Matrix n n k) - 1 = (((g : Matrix n n k) - 1) - ((u : Matrix n n k) - 1)) * ((u⁻¹ : GL n k) : Matrix n n k) := by
        have h3 : τ t = g * u⁻¹ := by rw [hgu, mul_inv_cancel_right]
        rw [sub_sub_sub_cancel_right, sub_mul, ← Units.val_mul, ← Units.val_mul, ← h3, mul_inv_cancel, Units.val_one]
      have h4 : Commute ((g : Matrix n n k) - 1) ((u : Matrix n n k) - 1) := ((hcM hgu').sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
      rw [h2]
      refine Commute.isNilpotent_mul_right ?_ (h4.isNilpotent_sub hnil ⟨_, hpow htop ht⟩)
      rw [sub_sub_sub_cancel_right]
      exact (hcM hgu'.inv_right).sub_left (hcM (Commute.refl u).inv_right)
    have h2 : τ t = 1 := by
      obtain ⟨b, χ, hb⟩ := hτ
      obtain ⟨e, he⟩ := h1
      have hpw (e : ℕ) (i : n) : ((τ t : Matrix n n k) - 1) ^ e *ᵥ b i = ((torusWeight t (χ i) : k) - 1) ^ e • b i := by
        induction e with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
        | succ e ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, hb, one_mulVec, pow_succ, mul_smul, sub_smul _ _ (b i), one_smul]
      refine Units.ext ?_
      have h3 : mulVecLin (τ t : Matrix n n k) = mulVecLin ((1 : GL n k) : Matrix n n k) := b.ext fun i ↦ by
        have h4 := hpw e i
        rw [he, zero_mulVec] at h4
        have h5 := (smul_eq_zero.mp h4.symm).resolve_right (b.ne_zero i)
        rw [mulVecLin_apply, mulVecLin_apply, hb, Units.val_one, one_mulVec, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h5), one_smul]
      exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h3 v)
    refine ⟨hg, ?_⟩
    rw [h2, inv_one, one_mul] at ht
    exact ht
  have hHn (w : GL n k) (hw : w ∈ Γ) (hw2 : ∀ t, w⁻¹ * τ t * w ∈ Set.range τ) (h : GL n k) (hh : h ∈ H) : w * h * w⁻¹ ∈ H := by
    refine hHmem _ (Subgroup.mem_inf.mpr ⟨mul_mem (mul_mem hw hh.1.1) (inv_mem hw), mem_centralizer_iff.mpr ?_⟩) ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht'⟩ := hw2 t
      have h1 : τ t = MulAut.conj w (τ t') := by
        rw [MulAut.conj_apply, ht']
        group
      rw [h1]
      exact ((hcen t' h hh.1).map (MulAut.conj w)).eq
    · refine ⟨Fintype.card n, ?_⟩
      have h1 (e : ℕ) : (((w * h * w⁻¹ : GL n k) : Matrix n n k) - 1) ^ e = (w : Matrix n n k) * ((h : Matrix n n k) - 1) ^ e * ((w⁻¹ : GL n k) : Matrix n n k) := by
        induction e with
        | zero => rw [pow_zero, pow_zero, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        | succ e ih =>
          have h2 : ((w * h * w⁻¹ : GL n k) : Matrix n n k) - 1 = (w : Matrix n n k) * ((h : Matrix n n k) - 1) * ((w⁻¹ : GL n k) : Matrix n n k) := by
            rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          have h3 : ((w⁻¹ : GL n k) : Matrix n n k) * (w : Matrix n n k) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [pow_succ, ih, h2, pow_succ]
          simp only [mul_assoc]
          rw [← mul_assoc ((w⁻¹ : GL n k) : Matrix n n k) (w : Matrix n n k), h3, one_mul]
      rw [h1, hpow htop hh.2, mul_zero, zero_mul]
  -- the chain of stable subspaces
  have hstep (U : {U : Submodule k (n → k) // Γ ≤ U.stabilizerGL}) : ∃ U' : {U : Submodule k (n → k) // Γ ≤ U.stabilizerGL},
      U.1 ≤ U'.1 ∧ (U.1 ≠ ⊤ → U.1 < U'.1) ∧ ∀ h ∈ H, ∀ v ∈ U'.1, (h : Matrix n n k) *ᵥ v - v ∈ U.1 := by
    by_cases hU : U.1 = ⊤
    · refine ⟨U, le_rfl, fun h ↦ (h hU).elim, fun h _ v _ ↦ ?_⟩
      rw [hU]
      trivial
    · obtain ⟨U', h1, h2, h3⟩ := exists_stable_step hΓ hirr hτ hτΓ hmax (H := H) inf_le_left hHi (fun h hh ↦ ⟨_, hpow htop hh.2⟩)
        (fun w hw _ hw2 h hh ↦ hHn w hw hw2 h hh) U.2 hU
      exact ⟨⟨U', h2⟩, h1.le, fun _ ↦ h1, h3⟩
  choose F hF1 hF2 hF3 using hstep
  let W₀ : ℕ → {U : Submodule k (n → k) // Γ ≤ U.stabilizerGL} := fun i ↦ F^[i] ⟨⊥, fun g _ v hv ↦ by
    rw [(Submodule.mem_bot k).mp hv, mulVec_zero]
    exact zero_mem _⟩
  have hW₀ (i : ℕ) : W₀ (i + 1) = F (W₀ i) := Function.iterate_succ_apply' F i _
  let W (i : ℕ) : Submodule k (n → k) := (W₀ i).1
  have hWle (i : ℕ) : W i ≤ W (i + 1) := by
    change (W₀ i).1 ≤ (W₀ (i + 1)).1
    rw [hW₀]
    exact hF1 _
  have hWH (i : ℕ) (h : GL n k) (hh : h ∈ H) (v : n → k) (hv : v ∈ W (i + 1)) : (h : Matrix n n k) *ᵥ v - v ∈ W i := by
    change v ∈ (W₀ (i + 1)).1 at hv
    rw [hW₀] at hv
    exact hF3 _ h hh v hv
  have hWdim (i : ℕ) : W i = ⊤ ∨ i ≤ Module.finrank k (W i) := by
    induction i with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ i ih =>
      rcases ih with h | h
      · exact Or.inl (top_unique (h ▸ hWle i))
      · by_cases htopi : W i = ⊤
        · exact Or.inl (top_unique (htopi ▸ hWle i))
        · right
          have hlt : W i < W (i + 1) := by
            change (W₀ i).1 < (W₀ (i + 1)).1
            rw [hW₀]
            exact hF2 _ htopi
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h (Submodule.finrank_lt_finrank_of_lt hlt))
  have hWtop : W (Fintype.card n) = ⊤ := by
    rcases hWdim (Fintype.card n) with h | h
    · exact h
    · refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      rwa [Module.finrank_fintype_fun_eq_card]
  -- the normal subgroup of the elements which act trivially on the quotients
  let M : Subgroup (GL n k) :=
    { carrier := {g | g ∈ Γ ∧ ∀ i, ∀ v ∈ W (i + 1), (g : Matrix n n k) *ᵥ v - v ∈ W i}
      mul_mem' := fun {g h} hg hh ↦ ⟨mul_mem hg.1 hh.1, fun i v hv ↦ by
        have h1 : ((g * h : GL n k) : Matrix n n k) *ᵥ v - v = (g : Matrix n n k) *ᵥ ((h : Matrix n n k) *ᵥ v - v) + ((g : Matrix n n k) *ᵥ v - v) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub, sub_add_sub_cancel]
        rw [h1]
        exact add_mem ((W₀ i).2 hg.1 _ (hh.2 i v hv)) (hg.2 i v hv)⟩
      one_mem' := ⟨one_mem _, fun i v _ ↦ by
        rw [Units.val_one, one_mulVec, sub_self]
        exact zero_mem _⟩
      inv_mem' := fun {g} hg ↦ ⟨inv_mem hg.1, fun i v hv ↦ by
        have h1 : ((g⁻¹ : GL n k) : Matrix n n k) *ᵥ v - v = -(((g⁻¹ : GL n k) : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ v - v)) := by
          rw [mulVec_sub, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec, neg_sub]
        rw [h1]
        exact neg_mem ((W₀ i).2 (inv_mem hg.1) _ (hg.2 i v hv))⟩ }
  have hMc : M.IsZariskiClosed := by
    refine hΓ.of_forall (fun p : Σ i : ℕ, (W i).dualAnnihilator × W (i + 1) ↦ linearCondition p.2.1.1 p.2.2.1 - C (p.2.1.1 p.2.2.1)) fun g ↦ ?_
    refine and_congr_right fun _ ↦ ⟨fun h p ↦ ?_, fun h i v hv ↦ ?_⟩
    · rw [map_sub, eval_linearCondition, eval_C, ← map_sub]
      exact (Submodule.mem_dualAnnihilator _).mp p.2.1.2 _ (h p.1 _ p.2.2.2)
    · rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro l hl
      have h1 := h ⟨i, ⟨l, hl⟩, ⟨v, hv⟩⟩
      rw [map_sub, eval_linearCondition, eval_C, ← map_sub] at h1
      exact h1
  have hMn (γ : GL n k) (hγ : γ ∈ Γ) (g : GL n k) (hg : g ∈ M) : γ * g * γ⁻¹ ∈ M := by
    refine ⟨mul_mem (mul_mem hγ hg.1) (inv_mem hγ), fun i v hv ↦ ?_⟩
    have h1 : ((γ * g * γ⁻¹ : GL n k) : Matrix n n k) *ᵥ v - v =
        (γ : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ (((γ⁻¹ : GL n k) : Matrix n n k) *ᵥ v) - ((γ⁻¹ : GL n k) : Matrix n n k) *ᵥ v) := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, mul_assoc]
    rw [h1]
    exact (W₀ i).2 hγ _ (hg.2 i _ ((W₀ (i + 1)).2 (inv_mem hγ) v hv))
  have hHM : H ≤ M := fun h hh ↦ ⟨hh.1.1, fun i v hv ↦ hWH i h hh v hv⟩
  obtain ⟨N, hNM, hNc, hNi, hNf, hNn⟩ := exists_normal_irreducible (Γ := Γ) hMc hMn
  have hHN : H ≤ N := hHi.le_of_relIndex_ne_zero hNc fun h ↦ hNf (relIndex_eq_zero_of_le_right hHM h)
  -- the elements of `M` are unipotent
  have hMu (g : GL n k) (hg : g ∈ M) : ((g : Matrix n n k) - 1) ^ Fintype.card n = 0 := by
    have key (e : ℕ) (i : ℕ) (v : n → k) (hv : v ∈ W i) : ((g : Matrix n n k) - 1) ^ e *ᵥ v ∈ W (i - e) := by
      induction e with
      | zero =>
        rw [pow_zero, one_mulVec]
        exact hv
      | succ e ih =>
        rw [pow_succ', ← mulVec_mulVec, sub_mulVec, one_mulVec]
        rcases hie : i - e with _ | j
        · rw [hie] at ih
          have h0 : ((g : Matrix n n k) - 1) ^ e *ᵥ v = 0 := (Submodule.mem_bot k).mp ih
          rw [h0, mulVec_zero, sub_zero]
          exact zero_mem _
        · rw [hie] at ih
          have h1 : i - (e + 1) = j := by lia
          rw [h1]
          exact hg.2 j _ ih
    refine Matrix.ext_of_mulVec_single fun i ↦ ?_
    have h1 := key (Fintype.card n) (Fintype.card n) (Pi.single i 1) (by rw [hWtop]; trivial)
    rw [Nat.sub_self] at h1
    rw [show ((g : Matrix n n k) - 1) ^ Fintype.card n *ᵥ Pi.single i 1 = 0 from (Submodule.mem_bot k).mp h1, zero_mulVec]
  obtain ⟨y, hNy, hytop⟩ := exists_unipotent_flag hNc hNi fun {r} τ' hτ' hτ'N t ↦ by
    obtain ⟨b, χ, hb⟩ := hτ'
    have hpw (e : ℕ) (i : n) : ((τ' t : Matrix n n k) - 1) ^ e *ᵥ b i = ((torusWeight t (χ i) : k) - 1) ^ e • b i := by
      induction e with
      | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
      | succ e ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, hb, one_mulVec, pow_succ, mul_smul, sub_smul _ _ (b i), one_smul]
    refine Units.ext ?_
    have h3 : mulVecLin (τ' t : Matrix n n k) = mulVecLin ((1 : GL n k) : Matrix n n k) := b.ext fun i ↦ by
      have h4 := hpw (Fintype.card n) i
      rw [hMu _ (hNM (hτ'N t)), zero_mulVec] at h4
      have h5 := (smul_eq_zero.mp h4.symm).resolve_right (b.ne_zero i)
      rw [mulVecLin_apply, mulVecLin_apply, hb, Units.val_one, one_mulVec, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h5), one_smul]
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h3 v)
  refine ⟨N, y, hNM.trans fun g hg ↦ hg.1, hNc, hNi, hNn, hNy, hytop, fun g hg hgτ ↦ ?_⟩
  have hgΛ : g ∈ Λ := ⟨hg, mem_centralizer_iff.mpr (by rintro _ ⟨t, rfl⟩; exact (hgτ t).eq.symm)⟩
  obtain ⟨t, ht⟩ := hdec' g hgΛ
  exact ⟨t, hHN (Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem (hτΛ t)) hgΛ, ht⟩)⟩

end Subgroup
