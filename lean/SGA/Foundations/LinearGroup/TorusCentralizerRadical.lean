/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.TorusCentralizerFixedPoints

/-!
# The unipotent radical of the centralizer of a torus

Let `Γ` be a closed irreducible group of matrices over an algebraically closed field, and `S` a torus in a maximal torus `T` of `Γ`. Let `R` be a closed irreducible solvable group of unipotent
elements that commute with `S`, which is normal in the centralizer of `S`.

* `Subgroup.exists_stable_step_of_centralizer`: for every stable subspace `U ≠ k ^ n` there is a larger stable subspace `U'`, such that `R` acts trivially on `U' / U`.
* `Subgroup.exists_normal_unipotent_of_centralizer`: `R` is contained in a closed irreducible normal subgroup of `Γ` whose elements are unipotent.

This is the main step of XIX 1.3.1 in SGA 3: the unipotent radical of the centralizer of a torus is contained in the unipotent radical of the group. SGA quotes it from the Chevalley seminar
(Exp. 12, § 3). The proof here does not use Borel subgroups; see `TorusCentralizerFixedPoints`.
-/

open MvPolynomial Matrix

universe u

namespace Subgroup

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- Irreducibility does not change under an isomorphism of groups. -/
lemma _root_.IsIrreducibleFor.of_mulEquiv {Δ Δ' : Type*} [Group Δ] [Group Δ'] {ρ : Δ →* GL n k} (e : Δ' ≃* Δ) (h : IsIrreducibleFor ρ (Set.univ : Set Δ)) :
    IsIrreducibleFor (ρ.comp e.toMonoidHom) (Set.univ : Set Δ') := by
  have hρ : (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := MonoidHom.ext fun g ↦ by simp
  intro f hf f' hf' x _ y _ hx hy
  have h1 := comp_mem_regularFunctions hf e.symm.toMonoidHom
  have h2 := comp_mem_regularFunctions hf' e.symm.toMonoidHom
  rw [hρ] at h1 h2
  obtain ⟨z, -, hz, hz'⟩ := h _ h1 _ h2 (e x) trivial (e y) trivial (by simpa using hx) (by simpa using hy)
  exact ⟨e.symm z, trivial, hz, hz'⟩

/-- A conjugate of a rational representation is rational. -/
lemma IsRational.conj {Γ : Subgroup (GL n k)} {m : ℕ} {ρ : Γ →* GL (Fin m) k} (hρ : IsRational ρ) (P : GL (Fin m) k) : IsRational ((MulAut.conj P⁻¹).toMonoidHom.comp ρ) := by
  intro i j
  have h1 : (fun g ↦ (((MulAut.conj P⁻¹).toMonoidHom.comp ρ) g : Matrix (Fin m) (Fin m) k) i j) =
      ∑ a, ∑ b, (((P⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) i a * (P : Matrix (Fin m) (Fin m) k) b j) • fun g ↦ (ρ g : Matrix (Fin m) (Fin m) k) a b := by
    funext g
    change ((P⁻¹ * ρ g * P⁻¹⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) i j = _
    rw [inv_inv, Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [h1]
  exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ Subalgebra.smul_mem _ (hρ a b) _

variable [IsAlgClosed k] {Γ : Subgroup (GL n k)}

/-- The main step: for every stable subspace `U ≠ k ^ n` there is a larger stable subspace `U'`, such that `R` acts trivially on `U' / U`. -/
theorem exists_stable_step_of_centralizer (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ)
    (hτΓ : ∀ t, τ t ∈ Γ) (hmax : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ)
    {q : ℕ} {S : (Fin q → kˣ) →* GL n k} (hS : IsTorusHom S) (hSτ : ∀ s, S s ∈ Set.range τ) {R : Subgroup (GL n k)} (hRΓ : R ≤ Γ) (hRc : ∀ h ∈ R, ∀ s, Commute h (S s))
    (hRn : ∀ c ∈ Γ, (∀ s, Commute c (S s)) → ∀ h ∈ R, c * h * c⁻¹ ∈ R) (hRi : R.IsIrreducibleGroup) (hRs : Group.IsSolvable R)
    (hRu : ∀ h ∈ R, ∃ N : ℕ, ((h : Matrix n n k) - 1) ^ N = 0) {U : Submodule k (n → k)} (hU : Γ ≤ U.stabilizerGL) (hUt : U ≠ ⊤) :
    ∃ U' : Submodule k (n → k), U < U' ∧ Γ ≤ U'.stabilizerGL ∧ ∀ h ∈ R, ∀ v ∈ U', (h : Matrix n n k) *ᵥ v - v ∈ U := by
  classical
  have hinf := IsAlgClosed.instInfinite (K := k)
  -- a smallest stable subspace above `U`
  have hex : ∃ d, ∃ U' : Submodule k (n → k), U < U' ∧ Γ ≤ U'.stabilizerGL ∧ Module.finrank k U' = d :=
    ⟨_, ⊤, lt_top_iff_ne_top.mpr hUt, fun g _ u _ ↦ trivial, rfl⟩
  obtain ⟨U', hUU', hU', hd⟩ := Nat.find_spec hex
  have hmin (U'' : Submodule k (n → k)) (h1 : U < U'') (h2 : Γ ≤ U''.stabilizerGL) (h3 : U'' ≤ U') : U'' = U' := by
    refine Submodule.eq_of_le_of_finrank_le h3 ?_
    rw [hd]
    exact Nat.find_min' hex ⟨U'', h1, h2, rfl⟩
  refine ⟨U', hUU', hU', ?_⟩
  obtain ⟨m, p, ρ, hps, hp, hρ, hρp⟩ := exists_subquotientRep hU hU'
  -- the torus is diagonal after a change of basis
  let τ₀ : (Fin r → kˣ) →* Γ := τ.codRestrict Γ hτΓ
  obtain ⟨P, χ, hP⟩ := exists_basisMatrix (hρ.isTorusHom (τ := τ₀) hτ)
  let ρ' : Γ →* GL (Fin m) k := (MulAut.conj P⁻¹).toMonoidHom.comp ρ
  have hρ'apply (g : Γ) : ρ' g = P⁻¹ * ρ g * P := by
    change P⁻¹ * ρ g * P⁻¹⁻¹ = _
    rw [inv_inv]
  let p' : U' →ₗ[k] (Fin m → k) := mulVecLin ((P⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) ∘ₗ p
  have hρ'p (g : Γ) (v : U') : (ρ' g : Matrix (Fin m) (Fin m) k) *ᵥ p' v = p' ⟨((g : GL n k) : Matrix n n k) *ᵥ (v : n → k), hU' g.2 v v.2⟩ := by
    change (ρ' g : Matrix (Fin m) (Fin m) k) *ᵥ (((P⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *ᵥ p v) = ((P⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) *ᵥ p _
    rw [← hρp, hρ'apply, mulVec_mulVec, mulVec_mulVec, Units.val_mul, Units.val_mul, mul_assoc, ← Units.val_mul P, mul_inv_cancel, Units.val_one, mul_one]
  have hp's : Function.Surjective p' := (P⁻¹ : GL (Fin m) k).mulVecEquiv.surjective.comp hps
  have hp'0 (v : U') : p' v = 0 ↔ (v : n → k) ∈ U := by
    rw [← hp]
    exact (P⁻¹ : GL (Fin m) k).mulVecEquiv.map_eq_zero_iff
  have hm : Nonempty (Fin m) := by
    obtain ⟨v, hv, hvU⟩ := SetLike.exists_of_lt hUU'
    by_contra h0
    rw [not_nonempty_iff] at h0
    exact hvU ((hp'0 ⟨v, hv⟩).mp (funext fun i ↦ (h0.false i).elim))
  obtain ⟨Z, hZ, hZc, hZs, hZ0, hZo⟩ := (hρ.conj P).exists_closed_orbit hΓ hm
  let D : OrbitData Γ :=
    { isZariskiClosed := hΓ
      isIrreducibleGroup := hirr
      r := r
      τ := τ
      isTorusHom := hτ
      τ_mem := hτΓ
      maximal := hmax
      m := m
      ρ := ρ'
      isRational := hρ.conj P
      χ := χ
      ρ_τ := fun t ↦ by rw [hρ'apply]; exact hP t
      Z := Z
      closed := hZ
      smul_mem := hZc
      mulVec_mem := hZs
      exists_ne := hZ0
      orbit := hZo }
  -- the data of the centralizer
  have hSΓ (s : Fin q → kˣ) : S s ∈ Γ := by
    obtain ⟨t, ht⟩ := hSτ s
    rw [← ht]
    exact hτΓ t
  let e : R.subgroupOf Γ ≃* R := subgroupOfEquivOfLe hRΓ
  have hsolv : Group.IsSolvable (R.subgroupOf Γ) := Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hirr' : IsIrreducibleFor (Γ.subtype.comp (R.subgroupOf Γ).subtype) (Set.univ : Set (R.subgroupOf Γ)) := by
    have h1 : Γ.subtype.comp (R.subgroupOf Γ).subtype = R.subtype.comp e.toMonoidHom := MonoidHom.ext fun g ↦ rfl
    rw [h1]
    exact hRi.of_mulEquiv e
  have hnil (h : Γ) (hN : ∃ N : ℕ, (((h : GL n k) : Matrix n n k) - 1) ^ N = 0) : ∃ N : ℕ, ((ρ' h : Matrix (Fin m) (Fin m) k) - 1) ^ N = 0 := by
    obtain ⟨N, hN⟩ := hN
    let A : Matrix n n k := ((h : GL n k) : Matrix n n k) - 1
    have hA (v : n → k) (hv : v ∈ U') : A *ᵥ v ∈ U' := by
      change (((h : GL n k) : Matrix n n k) - 1) *ᵥ v ∈ U'
      rw [sub_mulVec, one_mulVec]
      exact sub_mem (hU' h.2 v hv) hv
    let f : U' →ₗ[k] U' := (mulVecLin A).restrict hA
    have hfv (e : ℕ) (v : U') : (((f ^ e) v : U') : n → k) = A ^ e *ᵥ (v : n → k) := by
      induction e with
      | zero => rw [pow_zero, pow_zero, one_mulVec]; rfl
      | succ e ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', ← mulVec_mulVec, ← ih]
        rfl
    have hf (v : U') : ((ρ' h : Matrix (Fin m) (Fin m) k) - 1) *ᵥ p' v = p' (f v) := by
      rw [sub_mulVec, one_mulVec, hρ'p, ← map_sub]
      congr 1
      refine Subtype.ext ?_
      change ((h : GL n k) : Matrix n n k) *ᵥ (v : n → k) - (v : n → k) = A *ᵥ (v : n → k)
      rw [sub_mulVec, one_mulVec]
    have hfe (e : ℕ) (v : U') : ((ρ' h : Matrix (Fin m) (Fin m) k) - 1) ^ e *ᵥ p' v = p' ((f ^ e) v) := by
      induction e generalizing v with
      | zero => rw [pow_zero, pow_zero, one_mulVec]; rfl
      | succ e ih => rw [pow_succ', ← mulVec_mulVec, ih, hf, ← Module.End.mul_apply, ← pow_succ']
    refine ⟨N, Matrix.mulVec_injective (funext fun w ↦ ?_)⟩
    obtain ⟨v, rfl⟩ := hp's w
    rw [hfe, zero_mulVec]
    have h1 : (f ^ N) v = 0 := Subtype.ext (by
      rw [hfv]
      change A ^ N *ᵥ (v : n → k) = 0
      rw [show A ^ N = 0 from hN, zero_mulVec])
    rw [h1, map_zero]
  let E : CentralizerData D :=
    { q := q
      S := S.codRestrict Γ hSΓ
      isTorusHom := hS
      mem_range := fun s ↦ by
        obtain ⟨t, ht⟩ := hSτ s
        exact ⟨t, Subtype.ext ht.symm⟩
      R := R.subgroupOf Γ
      isSolvable := hsolv
      isIrreducible := hirr'
      commute := fun h hh s ↦ Subtype.ext (hRc _ hh s).eq
      conj_mem := fun c hc h hh ↦ hRn c c.2 (fun s ↦ congrArg Subtype.val (hc s).eq) _ hh
      isNilpotent := fun h hh ↦ hnil h (hRu _ hh) }
  -- the representation is simple
  have hsimple (V : Submodule k (Fin m → k)) (hV : ∀ g : Γ, ∀ v ∈ V, D.act g v ∈ V) : V = ⊥ ∨ V = ⊤ := by
    let W : Submodule k (n → k) := (V.comap p').map U'.subtype
    have hUW : U ≤ W := fun u hu ↦ ⟨⟨u, hUU'.le hu⟩, by
      change p' ⟨u, _⟩ ∈ V
      rw [(hp'0 ⟨u, hUU'.le hu⟩).mpr hu]
      exact zero_mem _, rfl⟩
    have hWU' : W ≤ U' := by
      rintro _ ⟨v, -, rfl⟩
      exact v.2
    have hWs : Γ ≤ W.stabilizerGL := by
      rintro g hg _ ⟨v, hv, rfl⟩
      refine ⟨⟨_, hU' hg v v.2⟩, ?_, rfl⟩
      change p' _ ∈ V
      rw [← hρ'p ⟨g, hg⟩]
      exact hV ⟨g, hg⟩ _ hv
    rcases hUW.lt_or_eq with hlt | heq
    · right
      have h1 := hmin W hlt hWs hWU'
      refine top_unique fun w _ ↦ ?_
      obtain ⟨v, rfl⟩ := hp's w
      have h2 : (v : n → k) ∈ W := h1.symm ▸ v.2
      obtain ⟨v', hv', hvv'⟩ := h2
      rw [← Subtype.ext hvv']
      exact hv'
    · left
      refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
      obtain ⟨v, rfl⟩ := hp's w
      exact (hp'0 v).mpr (heq ▸ ⟨v, hw, rfl⟩)
  intro h hh v hv
  have h1 := E.act_eq hsimple (h := ⟨h, hRΓ hh⟩) (by exact hh) (p' ⟨v, hv⟩)
  change (ρ' ⟨h, hRΓ hh⟩ : Matrix (Fin m) (Fin m) k) *ᵥ p' ⟨v, hv⟩ = p' ⟨v, hv⟩ at h1
  rw [hρ'p, ← sub_eq_zero, ← map_sub] at h1
  exact (hp'0 _).mp h1

/-- **XIX 1.3.1, for groups of matrices**: let `Γ` be a closed irreducible group of matrices over an algebraically closed field, and `S` a torus contained in a maximal torus. Let `R` be a closed
irreducible solvable group of unipotent elements that commute with `S`, and which is normal in the centralizer of `S`. Then `R` is contained in a closed irreducible normal subgroup of `Γ` whose
elements are unipotent. -/
theorem exists_normal_unipotent_of_centralizer (hΓ : Γ.IsZariskiClosed) (hirr : Γ.IsIrreducibleGroup) {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (hτ : IsTorusHom τ)
    (hτΓ : ∀ t, τ t ∈ Γ) (hmax : ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL n k), IsTorusHom τ' → (∀ t, τ' t ∈ Γ) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ)
    {q : ℕ} {S : (Fin q → kˣ) →* GL n k} (hS : IsTorusHom S) (hSτ : ∀ s, S s ∈ Set.range τ) {R : Subgroup (GL n k)} (hRΓ : R ≤ Γ) (hRc : ∀ h ∈ R, ∀ s, Commute h (S s))
    (hRn : ∀ c ∈ Γ, (∀ s, Commute c (S s)) → ∀ h ∈ R, c * h * c⁻¹ ∈ R) (hRi : R.IsIrreducibleGroup) (hRs : Group.IsSolvable R)
    (hRu : ∀ h ∈ R, ∃ N : ℕ, ((h : Matrix n n k) - 1) ^ N = 0) :
    ∃ (N : Subgroup (GL n k)) (x : ℕ → n → k), N ≤ Γ ∧ N.IsZariskiClosed ∧ N.IsIrreducibleGroup ∧ (∀ γ ∈ Γ, ∀ g ∈ N, γ * g * γ⁻¹ ∈ N) ∧ N ≤ flagUnipotent x 1 ∧
      flagOf x (Fintype.card n) = ⊤ ∧ R ≤ N := by
  classical
  -- the chain of stable subspaces
  have hstep (U : {U : Submodule k (n → k) // Γ ≤ U.stabilizerGL}) : ∃ U' : {U : Submodule k (n → k) // Γ ≤ U.stabilizerGL},
      U.1 ≤ U'.1 ∧ (U.1 ≠ ⊤ → U.1 < U'.1) ∧ ∀ h ∈ R, ∀ v ∈ U'.1, (h : Matrix n n k) *ᵥ v - v ∈ U.1 := by
    by_cases hU : U.1 = ⊤
    · refine ⟨U, le_rfl, fun h ↦ (h hU).elim, fun h _ v _ ↦ ?_⟩
      rw [hU]
      trivial
    · obtain ⟨U', h1, h2, h3⟩ := exists_stable_step_of_centralizer hΓ hirr hτ hτΓ hmax hS hSτ hRΓ hRc hRn hRi hRs hRu U.2 hU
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
  have hWH (i : ℕ) (h : GL n k) (hh : h ∈ R) (v : n → k) (hv : v ∈ W (i + 1)) : (h : Matrix n n k) *ᵥ v - v ∈ W i := by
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
  have hRM : R ≤ M := fun h hh ↦ ⟨hRΓ hh, fun i v hv ↦ hWH i h hh v hv⟩
  obtain ⟨N, hNM, hNc, hNi, hNf, hNn⟩ := exists_normal_irreducible (Γ := Γ) hMc hMn
  have hRN : R ≤ N := hRi.le_of_relIndex_ne_zero hNc fun h ↦ hNf (relIndex_eq_zero_of_le_right hRM h)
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
  exact ⟨N, y, hNM.trans fun g hg ↦ hg.1, hNc, hNi, hNn, hNy, hytop, hRN⟩

end Subgroup
