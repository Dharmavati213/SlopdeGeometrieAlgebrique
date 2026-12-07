/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SGA.Foundations.LinearGroup.UnipotentRoots

/-!
# Two tori of a closed linear group commute after conjugation

Let `k` be an algebraically closed field, and `Γ` a closed subgroup of `GL n k`.

* `Subgroup.exists_commutative_finite_torsion`: let `H` be a closed group which stabilizes a complete flag, and `m` a power of a prime number that is
  invertible in `k`. There is a commutative subgroup `F` of `H` that contains, up to conjugation in `H`, the points of order `m` of every torus of `H`.
* `IsTorusHom.exists_commute_of_torsion`: a matrix which commutes with the points of order `ℓ ^ j` of a torus commutes with the torus, if `j` is large.
* `Subgroup.exists_conj_commute`: for two tori of `Γ` there is an element of `Γ` that conjugates the first torus into one that commutes with the second.

So two maximal tori of `Γ` are conjugate. This is Borel's theorem. The proof uses no quotients of groups, no Borel subgroups and no connectedness.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- If `F` is a complement of `N`, then homomorphisms to a group `E` can be changed modulo `N` to homomorphisms to `F`. -/
lemma Subgroup.exists_hom_of_complement {E Q : Type*} [Group E] [Group Q] {F N : Subgroup E} [N.Normal] (h : F ⊓ N = ⊥) (h' : F ⊔ N = ⊤)
    (ψ : Q →* E) : ∃ φ : Q →* E, (∀ q, φ q ∈ F) ∧ ∀ q, ψ q * (φ q)⁻¹ ∈ N := by
  let ρ : F →* E ⧸ N := (QuotientGroup.mk' N).comp F.subtype
  have hρ : Function.Bijective ρ := by
    constructor
    · refine (injective_iff_map_eq_one ρ).mpr fun f hf ↦ Subtype.ext ?_
      have h1 : (f : E) ∈ F ⊓ N := ⟨f.2, (QuotientGroup.eq_one_iff (f : E)).mp hf⟩
      rw [h] at h1
      exact h1
    · intro y
      obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective N y
      have h1 : e ∈ F ⊔ N := h' ▸ trivial
      obtain ⟨f, hf, a, ha, rfl⟩ := (mem_sup_of_normal_right (t := N)).mp h1
      refine ⟨⟨f, hf⟩, ?_⟩
      change QuotientGroup.mk' N f = _
      rw [map_mul, show QuotientGroup.mk' N a = 1 from (QuotientGroup.eq_one_iff a).mpr ha, mul_one]
  let σ := MulEquiv.ofBijective ρ hρ
  refine ⟨F.subtype.comp (σ.symm.toMonoidHom.comp ((QuotientGroup.mk' N).comp ψ)), fun q ↦ (σ.symm _).2, fun q ↦ ?_⟩
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change QuotientGroup.mk' N _ = 1
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact (σ.apply_symm_apply (QuotientGroup.mk' N (ψ q))).symm

/-- A finite group in which `x ^ (ℓ ^ j) = 1` has an order that is invertible in `k`, if `ℓ` is so. -/
lemma natCast_card_ne_zero {Q : Type*} [Group Q] [Finite Q] {ℓ j : ℕ} (hℓ : ℓ.Prime) (hk : (ℓ : k) ≠ 0) (h : ∀ q : Q, q ^ ℓ ^ j = 1) :
    (Nat.card Q : k) ≠ 0 := by
  have := Fact.mk hℓ
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (fun q ↦ ⟨j, h q⟩ : IsPGroup ℓ Q)
  rw [ha, Nat.cast_pow]
  exact pow_ne_zero _ hk

namespace Subgroup

/-- Let `H` be a closed group which stabilizes a complete flag, and `m` a power of a prime number that is invertible in the field. There is a commutative
subgroup of `GL n k` that contains, up to conjugation in `H`, the points of order `m` of every torus of `H`. -/
theorem exists_commutative_finite_torsion {H : Subgroup (GL n k)} (hH : H.IsZariskiClosed) {x : ℕ → n → k} (hHx : H ≤ flagStabilizer x) {d : ℕ}
    (hd : flagOf x d = ⊤) {ℓ : ℕ} (hℓ : ℓ.Prime) (hk : (ℓ : k) ≠ 0) (j : ℕ) :
    ∃ F : Subgroup (GL n k), (∀ a ∈ F, ∀ b ∈ F, Commute a b) ∧ ∀ {r : ℕ} (τ : (Fin r → kˣ) →* GL n k), (∀ t, τ t ∈ H) →
      ∃ h ∈ H, ∀ t, t ^ ℓ ^ j = 1 → h⁻¹ * τ t * h ∈ F := by
  obtain ⟨e, he⟩ := exists_eigenvalues hd
  let m := ℓ ^ j
  have hm0 : NeZero m := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  let ε : H →* (Fin d → kˣ) := e.comp (inclusion hHx)
  have hε (h : H) : ε h = 1 ↔ (h : GL n k) ∈ flagUnipotent x 1 := he _
  -- the elements whose eigenvalues have order `m`
  let E : Subgroup H := ((powMonoidHom m).comp ε).ker
  have hE (h : H) : h ∈ E ↔ ε h ^ m = 1 := Iff.rfl
  let ι : E →* GL n k := H.subtype.comp E.subtype
  have hιinj : Function.Injective ι := fun a b hab ↦ Subtype.ext (Subtype.ext hab)
  let N (i : ℕ) : Subgroup E := (flagUnipotent x (i + 1)).comap ι
  have hN0 (a : E) : a ∈ N 0 ↔ ε a = 1 := (hε a).symm
  have hchain {m' : ℕ} (hm' : (m' : k) ≠ 0) : IsDivisibleChain N m' := by
    refine isDivisibleChain_flagUnipotent ι (fun a ↦ hHx (a : H).2) hm' fun a ha ↦ ?_
    obtain ⟨y, hyH, hy, hyj⟩ := exists_root_of_mem_flagUnipotent hH hHx hd hm' (a : H).2 ha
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
  refine ⟨F.map ι, ?_, fun {r} τ hτ ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ F ⊓ N 0 := by
      refine mem_inf.mpr ⟨F.mul_mem (F.mul_mem (F.mul_mem ha hb) (F.inv_mem ha)) (F.inv_mem hb), ?_⟩
      rw [← hker, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    rw [hFN, mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    change ι a * ι b = ι b * ι a
    rw [← map_mul, h1, map_mul]
  · -- the points of order `m` of the torus
    let Q := Fin r → rootsOfUnity m k
    let t₀ : Q →* (Fin r → kˣ) := MonoidHom.pi fun i ↦ (rootsOfUnity m k).subtype.comp (Pi.evalMonoidHom _ i)
    have ht₀ (q : Q) : t₀ q ^ m = 1 := funext fun i ↦ (mem_rootsOfUnity m _).mp (q i).2
    let ψ₀ : Q →* H := (τ.codRestrict H hτ).comp t₀
    let ψ : Q →* E := ψ₀.codRestrict E fun q ↦ by
      rw [hE, ← map_pow, ← map_pow]
      have h1 : q ^ m = 1 := funext fun i ↦ Subtype.ext ((mem_rootsOfUnity m _).mp (q i).2)
      rw [h1, map_one, map_one]
    obtain ⟨φ, hφ, hφψ⟩ := exists_hom_of_complement hFN hFN' ψ
    have hQ : (Nat.card Q : k) ≠ 0 := natCast_card_ne_zero hℓ hk (j := j) fun q ↦ funext fun i ↦ Subtype.ext ((mem_rootsOfUnity m _).mp (q i).2)
    obtain ⟨a, -, ha⟩ := exists_conj_eq_of_chain d (hchain hQ) hNr φ ψ hφψ
    refine ⟨ι a, (a : H).2, fun t ht ↦ ?_⟩
    let q : Q := fun i ↦ ⟨t i, (mem_rootsOfUnity m _).mpr (congrFun ht i)⟩
    have h1 : (ι a)⁻¹ * τ t * ι a = ι (φ q) := by
      rw [← ha q, map_mul, map_mul, map_inv]
      rfl
    rw [h1]
    exact ⟨_, hφ q, rfl⟩

end Subgroup

/-- A matrix which commutes with the points of order `ℓ ^ j` of a torus commutes with the torus, if `j` is large. -/
lemma IsTorusHom.exists_commute_of_torsion [IsAlgClosed k] {r : ℕ} {τ : (Fin r → kˣ) →* GL n k} (h : IsTorusHom τ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hk : (ℓ : k) ≠ 0) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ a : GL n k, (∀ t, t ^ ℓ ^ j = 1 → Commute a (τ t)) → ∀ t, Commute a (τ t) := by
  obtain ⟨b, χ, hb⟩ := h
  refine ⟨∑ i, ∑ i', ∑ c, (χ i c - χ i' c).natAbs, fun j hj a ha t ↦ ?_⟩
  have hbound (i i' : n) (c : Fin r) : (χ i c - χ i' c).natAbs < ℓ ^ j := by
    refine lt_of_le_of_lt ?_ (Nat.lt_pow_self hℓ.one_lt)
    refine le_trans ?_ hj
    refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ ∑ i', ∑ c, (χ i c - χ i' c).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i' ↦ ∑ c, (χ i c - χ i' c).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i'))
    exact Finset.single_le_sum (f := fun c ↦ (χ i c - χ i' c).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
  -- the coordinates of `a`
  have hact (t : Fin r → kˣ) (y : n → k) (i : n) : b.repr ((τ t : Matrix n n k) *ᵥ y) i = (torusWeight t (χ i) : k) * b.repr y i := by
    have h1 : (τ t : Matrix n n k) *ᵥ y = ∑ i, (b.repr y i * (torusWeight t (χ i) : k)) • b i := by
      conv_lhs => rw [← b.sum_repr y]
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_smul, hb, smul_smul]
    rw [h1, b.repr_sum_self, mul_comm]
  have hcomm (t : Fin r → kˣ) : Commute a (τ t) ↔ ∀ i i', (torusWeight t (χ i') : k) * b.repr ((a : Matrix n n k) *ᵥ b i') i =
      (torusWeight t (χ i) : k) * b.repr ((a : Matrix n n k) *ᵥ b i') i := by
    have h1 (i i' : n) : b.repr (((a * τ t : GL n k) : Matrix n n k) *ᵥ b i') i = (torusWeight t (χ i') : k) * b.repr ((a : Matrix n n k) *ᵥ b i') i := by
      rw [Units.val_mul, ← mulVec_mulVec, hb, mulVec_smul, map_smul]
      rfl
    have h2 (i i' : n) : b.repr (((τ t * a : GL n k) : Matrix n n k) *ᵥ b i') i = (torusWeight t (χ i) : k) * b.repr ((a : Matrix n n k) *ᵥ b i') i := by
      rw [Units.val_mul, ← mulVec_mulVec, hact]
    constructor
    · intro hc i i'
      rw [← h1, ← h2, hc.eq]
    · intro hc
      refine Units.ext ?_
      have h3 : mulVecLin ((a * τ t : GL n k) : Matrix n n k) = mulVecLin ((τ t * a : GL n k) : Matrix n n k) := by
        refine b.ext fun i' ↦ b.repr.injective (Finsupp.ext fun i ↦ ?_)
        rw [mulVecLin_apply, mulVecLin_apply, h1, h2, hc]
      exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h3 v)
  rw [hcomm]
  intro i i'
  by_cases hχ : χ i = χ i'
  · rw [hχ]
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp hχ
    have hj0 : NeZero ((ℓ ^ j : ℕ) : k) := ⟨by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ hk⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (ℓ ^ j)
    obtain ⟨ζ, rfl⟩ := hζ.isUnit (pow_ne_zero _ hℓ.ne_zero)
    rw [IsPrimitiveRoot.coe_units_iff] at hζ
    have h1 := (hcomm _).mp (ha (Function.update 1 c ζ) (by
      funext c'
      by_cases hc' : c' = c
      · subst hc'
        rw [Pi.pow_apply, Function.update_self, hζ.pow_eq_one]
        rfl
      · rw [Pi.pow_apply, Function.update_of_ne hc', Pi.one_apply, one_pow])) i i'
    rw [torusWeight_update, torusWeight_update] at h1
    have h2 : b.repr ((a : Matrix n n k) *ᵥ b i') i = 0 := by
      by_contra hne
      have h3 : ζ ^ χ i' c = ζ ^ χ i c := Units.ext (mul_right_cancel₀ hne h1)
      have h4 : ζ ^ (χ i c - χ i' c) = 1 := by rw [zpow_sub, h3, mul_inv_cancel]
      rw [hζ.zpow_eq_one_iff_dvd] at h4
      have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hbound i i' c)
      exact hc (sub_eq_zero.mp h5)
    rw [h2, mul_zero, mul_zero]

namespace Subgroup

/-- For two tori of a closed subgroup `Γ` of `GL n k`, over an algebraically closed field, there is an element of `Γ` that conjugates the first torus into
one that commutes with the second torus. -/
theorem exists_conj_commute [IsAlgClosed k] {Γ : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) {r r' : ℕ} {τ : (Fin r → kˣ) →* GL n k}
    {τ' : (Fin r' → kˣ) →* GL n k} (hτ : IsTorusHom τ) (hτ' : IsTorusHom τ') (h : ∀ t, τ t ∈ Γ) (h' : ∀ t, τ' t ∈ Γ) :
    ∃ g ∈ Γ, ∀ t t', Commute (g * τ t * g⁻¹) (τ' t') := by
  obtain ⟨H, x, hHΓ, hH, hst, htop, hcj⟩ := exists_triangular_subgroup hΓ
  have hHx : H ≤ flagStabilizer x := le_iInf hst
  obtain ⟨g, hg, hgt⟩ := hcj τ hτ h
  obtain ⟨g', hg', hgt'⟩ := hcj τ' hτ' h'
  -- a prime number that is invertible in `k`
  obtain ⟨ℓ, hℓ, hk⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
    by_cases h2 : (2 : k) = 0
    · refine ⟨3, Nat.prime_three, fun h3 ↦ one_ne_zero (α := k) ?_⟩
      have h4 : ((3 : ℕ) : k) = 2 + 1 := by norm_num
      rwa [h4, h2, zero_add] at h3
    · exact ⟨2, Nat.prime_two, by exact_mod_cast h2⟩
  let σ : (Fin r → kˣ) →* GL n k := (MulAut.conj g).toMonoidHom.comp τ
  let σ' : (Fin r' → kˣ) →* GL n k := (MulAut.conj g').toMonoidHom.comp τ'
  obtain ⟨j₀, hj₀⟩ := (hτ.conj g).exists_commute_of_torsion hℓ hk
  obtain ⟨j₁, hj₁⟩ := (hτ'.conj g').exists_commute_of_torsion hℓ hk
  let j := max j₀ j₁
  obtain ⟨F, hF, hFt⟩ := exists_commutative_finite_torsion hH hHx htop hℓ hk j
  obtain ⟨a, haH, ha⟩ := hFt σ hgt
  obtain ⟨a', haH', ha'⟩ := hFt σ' hgt'
  -- the points of order `ℓ ^ j` commute
  let c := a' * a⁻¹
  have h0 (t : Fin r → kˣ) (t' : Fin r' → kˣ) : Commute (a⁻¹ * σ t * a) (a'⁻¹ * σ' t' * a') ↔ Commute (c * σ t * c⁻¹) (σ' t') := by
    have e1 : c * σ t * c⁻¹ = MulAut.conj a' (a⁻¹ * σ t * a) := by
      rw [MulAut.conj_apply]
      simp only [c]
      group
    have e2 : σ' t' = MulAut.conj a' (a'⁻¹ * σ' t' * a') := by
      rw [MulAut.conj_apply]
      group
    rw [e1]
    conv_rhs => rw [e2]
    refine ⟨fun h ↦ h.map (MulAut.conj a'), fun h ↦ ?_⟩
    have h5 := h.map (MulAut.conj a').symm
    rwa [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at h5
  have h1 (t : Fin r → kˣ) (ht : t ^ ℓ ^ j = 1) (t' : Fin r' → kˣ) (ht' : t' ^ ℓ ^ j = 1) : Commute (c * σ t * c⁻¹) (σ' t') :=
    (h0 t t').mp (hF _ (ha t ht) _ (ha' t' ht'))
  have h2 (t : Fin r → kˣ) (ht : t ^ ℓ ^ j = 1) (t' : Fin r' → kˣ) : Commute (c * σ t * c⁻¹) (σ' t') :=
    hj₁ j (le_max_right _ _) _ (h1 t ht) t'
  have h3 (t : Fin r → kˣ) (t' : Fin r' → kˣ) : Commute (c * σ t * c⁻¹) (σ' t') := by
    have e1 (t : Fin r → kˣ) : Commute (c⁻¹ * σ' t' * c) (σ t) ↔ Commute (c * σ t * c⁻¹) (σ' t') := by
      constructor
      · intro h
        have h4 := (h.map (MulAut.conj c)).symm
        have e2 : MulAut.conj c (c⁻¹ * σ' t' * c) = σ' t' := by
          rw [MulAut.conj_apply]
          group
        rwa [e2, MulAut.conj_apply] at h4
      · intro h
        have h4 := (h.map (MulAut.conj c⁻¹)).symm
        have e2 : MulAut.conj c⁻¹ (c * σ t * c⁻¹) = σ t := by
          rw [MulAut.conj_apply]
          group
        rwa [e2, MulAut.conj_apply, inv_inv] at h4
    rw [← e1]
    exact hj₀ j (le_max_left _ _) _ (fun t ht ↦ (e1 t).mpr (h2 t ht t')) t
  refine ⟨g'⁻¹ * c * g, mul_mem (mul_mem (inv_mem hg') (mul_mem (hHΓ haH') (inv_mem (hHΓ haH)))) hg, fun t t' ↦ ?_⟩
  have h4 := (h3 t t').map (MulAut.conj g'⁻¹)
  have e1 : MulAut.conj g'⁻¹ (c * σ t * c⁻¹) = g'⁻¹ * c * g * τ t * (g'⁻¹ * c * g)⁻¹ := by
    change g'⁻¹ * (c * (g * τ t * g⁻¹) * c⁻¹) * g'⁻¹⁻¹ = _
    group
  have e2 : MulAut.conj g'⁻¹ (σ' t') = τ' t' := by
    change g'⁻¹ * (g' * τ' t' * g'⁻¹) * g'⁻¹⁻¹ = _
    group
  rwa [e1, e2] at h4

end Subgroup
