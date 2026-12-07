/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import SGA.Foundations.LinearGroup.UnipotentFiltration

/-!
# The theorem of Lie and Kolchin

Let `k` be an algebraically closed field, and `ρ : Γ →* GL n k` a homomorphism from a group.

* `regularFunctions ρ`: the functions on `Γ` that are polynomials in the entries of `ρ(g)` and `ρ(g⁻¹)`.
* `IsIrreducibleFor ρ A`: the product of two regular functions which are not zero on `A` is not zero on `A`. (For a closed group this means "connected".)
* `IsIrreducibleFor.commutator`: if `A` is an irreducible subgroup, `⁅A, A⁆` is irreducible.
* `exists_common_eigenvector`: if `Γ` is solvable and irreducible, every representation of `Γ` with regular coefficients has a common eigenvector.
* `exists_flag_of_isSolvable`: **Lie–Kolchin**. If `Γ` is solvable and irreducible, its image stabilizes a complete flag.
-/

open Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {Γ : Type*} [Group Γ]

/-- The functions on `Γ` which are polynomials in the entries of `ρ(g)` and of `ρ(g⁻¹)`. -/
def regularFunctions (ρ : Γ →* GL n k) : Subalgebra k (Γ → k) :=
  Algebra.adjoin k ((Set.range fun (p : n × n) (g : Γ) ↦ (ρ g : Matrix n n k) p.1 p.2) ∪
    Set.range fun (p : n × n) (g : Γ) ↦ (ρ g⁻¹ : Matrix n n k) p.1 p.2)

section Regular

variable {ρ : Γ →* GL n k}

lemma entry_mem_regularFunctions (i j : n) : (fun g ↦ (ρ g : Matrix n n k) i j) ∈ regularFunctions ρ :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

lemma entry_inv_mem_regularFunctions (i j : n) : (fun g ↦ (ρ g⁻¹ : Matrix n n k) i j) ∈ regularFunctions ρ :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

/-- The composition of a regular function with the inverse. -/
lemma inv_mem_regularFunctions {f : Γ → k} (hf : f ∈ regularFunctions ρ) : (fun g ↦ f g⁻¹) ∈ regularFunctions ρ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact entry_inv_mem_regularFunctions _ _
    · simp only [inv_inv]
      exact entry_mem_regularFunctions _ _
  | algebraMap c => exact (regularFunctions ρ).algebraMap_mem c
  | add f h _ _ hf hh => exact add_mem hf hh
  | mul f h _ _ hf hh => exact mul_mem hf hh

/-- A regular function of a product is a sum of products of regular functions. -/
lemma exists_comul_regularFunctions {f : Γ → k} (hf : f ∈ regularFunctions ρ) : ∃ (N : ℕ) (a b : Fin N → Γ → k), (∀ i, a i ∈ regularFunctions ρ) ∧
    (∀ i, b i ∈ regularFunctions ρ) ∧ ∀ g h, f (g * h) = ∑ i, a i g * b i h := by
  -- it is enough to have a sum over some finite type
  have key {ι : Type} [Fintype ι] {f : Γ → k} (a b : ι → Γ → k) (ha : ∀ i, a i ∈ regularFunctions ρ) (hb : ∀ i, b i ∈ regularFunctions ρ)
      (h : ∀ g h, f (g * h) = ∑ i, a i g * b i h) : ∃ (N : ℕ) (a b : Fin N → Γ → k), (∀ i, a i ∈ regularFunctions ρ) ∧
        (∀ i, b i ∈ regularFunctions ρ) ∧ ∀ g h, f (g * h) = ∑ i, a i g * b i h := by
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun i ↦ a (e.symm i), fun i ↦ b (e.symm i), fun i ↦ ha _, fun i ↦ hb _, fun g g' ↦ (h g g').trans ?_⟩
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine key (ι := n) (f := fun g ↦ (ρ g : Matrix n n k) p.1 p.2) (fun l g ↦ (ρ g : Matrix n n k) p.1 l) (fun l g ↦ (ρ g : Matrix n n k) l p.2) (fun l ↦ entry_mem_regularFunctions _ _)
        (fun l ↦ entry_mem_regularFunctions _ _) fun g h ↦ ?_
      rw [map_mul, Units.val_mul, Matrix.mul_apply]
    · refine key (ι := n) (f := fun g ↦ (ρ g⁻¹ : Matrix n n k) p.1 p.2) (fun l g ↦ (ρ g⁻¹ : Matrix n n k) l p.2) (fun l g ↦ (ρ g⁻¹ : Matrix n n k) p.1 l) (fun l ↦ entry_inv_mem_regularFunctions _ _)
        (fun l ↦ entry_inv_mem_regularFunctions _ _) fun g h ↦ ?_
      rw [_root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  | algebraMap c =>
    exact key (ι := Unit) (fun _ _ ↦ c) (fun _ _ ↦ 1) (fun _ ↦ (regularFunctions ρ).algebraMap_mem c) (fun _ ↦ one_mem _) fun g h ↦ by
      rw [Finset.univ_unique, Finset.sum_singleton, mul_one]
      rfl
  | add f h _ _ hf hh =>
    obtain ⟨N, a, b, ha, hb, hab⟩ := hf
    obtain ⟨N', a', b', ha', hb', hab'⟩ := hh
    refine key (ι := Fin N ⊕ Fin N') (Sum.elim a a') (Sum.elim b b') (Sum.rec ha ha') (Sum.rec hb hb') fun g g' ↦ ?_
    rw [Pi.add_apply, hab, hab', Fintype.sum_sum_type]
    rfl
  | mul f h _ _ hf hh =>
    obtain ⟨N, a, b, ha, hb, hab⟩ := hf
    obtain ⟨N', a', b', ha', hb', hab'⟩ := hh
    refine key (ι := Fin N × Fin N') (fun p ↦ a p.1 * a' p.2) (fun p ↦ b p.1 * b' p.2) (fun p ↦ mul_mem (ha _) (ha' _))
      (fun p ↦ mul_mem (hb _) (hb' _)) fun g g' ↦ ?_
    rw [Pi.mul_apply, hab, hab', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.mul_apply]
    ring

lemma mul_right_mem_regularFunctions {f : Γ → k} (hf : f ∈ regularFunctions ρ) (h : Γ) : (fun g ↦ f (g * h)) ∈ regularFunctions ρ := by
  obtain ⟨N, a, b, ha, hb, hab⟩ := exists_comul_regularFunctions hf
  have h1 : (fun g ↦ f (g * h)) = ∑ i, b i h • a i := by
    funext g
    rw [hab, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1]
  exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (ha i) _

lemma mul_left_mem_regularFunctions {f : Γ → k} (hf : f ∈ regularFunctions ρ) (g : Γ) : (fun h ↦ f (g * h)) ∈ regularFunctions ρ := by
  obtain ⟨N, a, b, ha, hb, hab⟩ := exists_comul_regularFunctions hf
  have h1 : (fun h ↦ f (g * h)) = ∑ i, a i g • b i := by
    funext h
    rw [hab, Finset.sum_apply]
    rfl
  rw [h1]
  exact sum_mem fun i _ ↦ Subalgebra.smul_mem _ (hb i) _

/-- The function `g ↦ f(g h g⁻¹ h')` is regular. -/
lemma conj_mem_regularFunctions {f : Γ → k} (hf : f ∈ regularFunctions ρ) (h h' : Γ) : (fun g ↦ f (g * h * (g⁻¹ * h'))) ∈ regularFunctions ρ := by
  obtain ⟨N, a, b, ha, hb, hab⟩ := exists_comul_regularFunctions hf
  have h1 : (fun g ↦ f (g * h * (g⁻¹ * h'))) = ∑ i, (fun g ↦ a i (g * h)) * fun g ↦ b i (g⁻¹ * h') := by
    funext g
    rw [hab, Finset.sum_apply]
    rfl
  rw [h1]
  exact sum_mem fun i _ ↦ mul_mem (mul_right_mem_regularFunctions (ha i) h) (inv_mem_regularFunctions (mul_right_mem_regularFunctions (hb i) h'))

/-- A set is irreducible if the product of two regular functions which are not zero on the set is not zero on the set. -/
def IsIrreducibleFor (ρ : Γ →* GL n k) (A : Set Γ) : Prop :=
  ∀ f ∈ regularFunctions ρ, ∀ h ∈ regularFunctions ρ, ∀ x ∈ A, ∀ y ∈ A, f x ≠ 0 → h y ≠ 0 → ∃ z ∈ A, f z ≠ 0 ∧ h z ≠ 0

/-- The product of two irreducible sets is irreducible. -/
lemma IsIrreducibleFor.mul {A B : Set Γ} (hA : IsIrreducibleFor ρ A) (hB : IsIrreducibleFor ρ B) :
    IsIrreducibleFor ρ {z | ∃ a ∈ A, ∃ b ∈ B, z = a * b} := by
  rintro f hf h hh _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ hfx hhy
  obtain ⟨c, hc, hfc, hhc⟩ := hA _ (mul_right_mem_regularFunctions hf b) _ (mul_right_mem_regularFunctions hh b') a ha a' ha' hfx hhy
  obtain ⟨d, hd, hfd, hhd⟩ := hB _ (mul_left_mem_regularFunctions hf c) _ (mul_left_mem_regularFunctions hh c) b hb b' hb' hfc hhc
  exact ⟨_, ⟨c, hc, d, hd, rfl⟩, hfd, hhd⟩

/-- The set of the commutators of elements of an irreducible set is irreducible. -/
lemma IsIrreducibleFor.commutators {A : Set Γ} (hA : IsIrreducibleFor ρ A) : IsIrreducibleFor ρ {z | ∃ a ∈ A, ∃ b ∈ A, z = a * b * a⁻¹ * b⁻¹} := by
  rintro f hf h hh _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ hfx hhy
  have e (x y : Γ) : x * y * x⁻¹ * y⁻¹ = x * y * (x⁻¹ * y⁻¹) := by group
  rw [e] at hfx hhy
  obtain ⟨c, hc, hfc, hhc⟩ := hA _ (conj_mem_regularFunctions hf b b⁻¹) _ (conj_mem_regularFunctions hh b' b'⁻¹) a ha a' ha' hfx hhy
  -- for fixed `c`, as a function of the second variable
  have key {f : Γ → k} (hf : f ∈ regularFunctions ρ) : (fun y ↦ f (c * y * (c⁻¹ * y⁻¹))) ∈ regularFunctions ρ := by
    obtain ⟨N, p, q, hp, hq, hpq⟩ := exists_comul_regularFunctions hf
    have h1 : (fun y ↦ f (c * y * (c⁻¹ * y⁻¹))) = ∑ i, (fun y ↦ p i (c * y)) * fun y ↦ q i (c⁻¹ * y⁻¹) := by
      funext y
      rw [hpq, Finset.sum_apply]
      rfl
    rw [h1]
    exact sum_mem fun i _ ↦ mul_mem (mul_left_mem_regularFunctions (hp i) c) (inv_mem_regularFunctions (mul_left_mem_regularFunctions (hq i) c⁻¹))
  obtain ⟨d, hd, hfd, hhd⟩ := hA _ (key hf) _ (key hh) b hb b' hb' hfc hhc
  refine ⟨_, ⟨c, hc, d, hd, rfl⟩, ?_, ?_⟩
  · rw [e]
    exact hfd
  · rw [e]
    exact hhd

/-- If `A` is an irreducible subgroup, the subgroup `⁅A, A⁆` is irreducible. -/
theorem IsIrreducibleFor.commutator {A : Subgroup Γ} (hA : IsIrreducibleFor ρ (A : Set Γ)) : IsIrreducibleFor ρ (⁅A, A⁆ : Subgroup Γ) := by
  let C : Set Γ := {z | ∃ a ∈ A, ∃ b ∈ A, z = a * b * a⁻¹ * b⁻¹}
  have hC : IsIrreducibleFor ρ C := hA.commutators
  have hC1 : (1 : Γ) ∈ C := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  have hCinv (z : Γ) (hz : z ∈ C) : z⁻¹ ∈ C := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact ⟨b, hb, a, ha, by group⟩
  -- products of commutators
  let P : ℕ → Set Γ := fun l ↦ Nat.rec {1} (fun _ D ↦ {z | ∃ a ∈ D, ∃ b ∈ C, z = a * b}) l
  have hP0 : P 0 = {1} := rfl
  have hPs (l : ℕ) : P (l + 1) = {z | ∃ a ∈ P l, ∃ b ∈ C, z = a * b} := rfl
  have hPi (l : ℕ) : IsIrreducibleFor ρ (P l) := by
    induction l with
    | zero =>
      rintro f hf h hh x rfl y rfl hfx hhy
      exact ⟨1, rfl, hfx, hhy⟩
    | succ l ih =>
      rw [hPs]
      exact ih.mul hC
  have hPmono : Monotone P := monotone_nat_of_le_succ fun l z hz ↦ by
    rw [hPs]
    exact ⟨z, hz, 1, hC1, (mul_one z).symm⟩
  have hPle (l : ℕ) (z : Γ) (hz : z ∈ P l) : z ∈ ⁅A, A⁆ := by
    induction l generalizing z with
    | zero =>
      rw [show z = 1 from hz]
      exact one_mem _
    | succ l ih =>
      rw [hPs] at hz
      obtain ⟨a, ha, b, ⟨c, hc, d, hd, rfl⟩, rfl⟩ := hz
      exact mul_mem (ih a ha) (Subgroup.commutator_mem_commutator hc hd)
  have hPge (z : Γ) (hz : z ∈ ⁅A, A⁆) : ∃ l, z ∈ P l := by
    rw [Subgroup.commutator_def] at hz
    induction hz using Subgroup.closure_induction_right with
    | one => exact ⟨0, rfl⟩
    | mul_right z _ w hw ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      exact ⟨l + 1, z, hl, _, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    | mul_inv_cancel z _ w hw ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      exact ⟨l + 1, z, hl, _, hCinv _ ⟨a, ha, b, hb, rfl⟩, rfl⟩
  intro f hf h hh x hx y hy hfx hhy
  obtain ⟨l, hl⟩ := hPge x hx
  obtain ⟨l', hl'⟩ := hPge y hy
  obtain ⟨z, hz, hfz, hhz⟩ := hPi (max l l') f hf h hh x (hPmono (le_max_left _ _) hl) y (hPmono (le_max_right _ _) hl') hfx hhy
  exact ⟨z, hPle _ z hz, hfz, hhz⟩

/-- A regular function with finitely many values on an irreducible set is constant on this set. -/
lemma IsIrreducibleFor.eq_of_finite {A : Set Γ} (hA : IsIrreducibleFor ρ A) {f : Γ → k} (hf : f ∈ regularFunctions ρ) (hfin : (f '' A).Finite)
    {x y : Γ} (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  classical
  by_contra hne
  -- the product of `f - c` over the other values `c`
  let s := hfin.toFinset
  let F (c : k) : Γ → k := ∏ d ∈ s.erase c, (f - algebraMap k (Γ → k) d)
  have hF (c : k) : F c ∈ regularFunctions ρ := prod_mem fun d _ ↦ sub_mem hf ((regularFunctions ρ).algebraMap_mem d)
  have hval (c : k) (z : Γ) : F c z = ∏ d ∈ s.erase c, (f z - d) := by
    change (∏ d ∈ s.erase c, (f - algebraMap k (Γ → k) d)) z = _
    rw [Finset.prod_apply]
    rfl
  have hne0 (c : k) (z : Γ) (hz : z ∈ A) : F c z ≠ 0 ↔ f z = c := by
    rw [hval, Finset.prod_ne_zero_iff]
    constructor
    · intro h
      by_contra hzc
      exact h (f z) (Finset.mem_erase.mpr ⟨hzc, hfin.mem_toFinset.mpr ⟨z, hz, rfl⟩⟩) (sub_self _)
    · rintro rfl d hd
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
  obtain ⟨z, hz, h1, h2⟩ := hA _ (hF (f x)) _ (hF (f y)) x hx y hy ((hne0 _ x hx).mpr rfl) ((hne0 _ y hy).mpr rfl)
  exact hne (((hne0 _ z hz).mp h1).symm.trans ((hne0 _ z hz).mp h2))

end Regular

section Eigenvector

variable [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A family of operators that commute with each other on a stable subspace `W ≠ 0` has a common eigenvector in `W`. -/
lemma exists_common_eigenvector_of_commute {ι : Type*} (a : ι → Module.End k V) (W : Submodule k V) (hW : W ≠ ⊥) (hst : ∀ i, ∀ w ∈ W, a i w ∈ W)
    (hc : ∀ i j, ∀ w ∈ W, a i (a j w) = a j (a i w)) : ∃ w ∈ W, w ≠ 0 ∧ ∀ i, ∃ c : k, a i w = c • w := by
  induction hd : Module.finrank k W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    by_cases hs : ∀ i, ∃ c : k, ∀ w ∈ W, a i w = c • w
    · obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hW
      refine ⟨w, hw, hw0, fun i ↦ ?_⟩
      obtain ⟨c, hc⟩ := hs i
      exact ⟨c, hc w hw⟩
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      let b : Module.End k W := (a i).restrict (hst i)
      have hnt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
      obtain ⟨c, hbc⟩ := Module.End.exists_eigenvalue b
      let W' : Submodule k V := W ⊓ LinearMap.ker (a i - algebraMap k (Module.End k V) c)
      have hmem (w : V) : w ∈ W' ↔ w ∈ W ∧ a i w = c • w := by
        rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        rfl
      obtain ⟨w, hw⟩ := hbc.exists_hasEigenvector
      have hW' : W' ≠ ⊥ := by
        refine W'.ne_bot_iff.mpr ⟨w, (hmem _).mpr ⟨w.2, congrArg Subtype.val hw.apply_eq_smul⟩, fun h ↦ hw.2 (Subtype.ext h)⟩
      obtain ⟨v, hv, hvc⟩ := hi c
      have hlt : W' < W := lt_of_le_of_ne inf_le_left fun h ↦ hvc ((hmem v).mp (h ▸ hv)).2
      obtain ⟨u, hu, hu0, huc⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' hW' (fun j u hu ↦ by
        obtain ⟨h1, h2⟩ := (hmem u).mp hu
        refine (hmem _).mpr ⟨hst j u h1, ?_⟩
        rw [hc i j u h1, h2, map_smul]) (fun j l u hu ↦ hc j l u ((hmem u).mp hu).1) rfl
      exact ⟨u, ((hmem u).mp hu).1, hu0, huc⟩

/-- Let `Γ` be a solvable group that is irreducible with respect to the functions given by `ρ`. Every representation of `Γ` whose coefficients are regular
functions has a common eigenvector. -/
theorem exists_common_eigenvector {ρ : Γ →* GL n k} [Group.IsSolvable Γ] (hΓ : IsIrreducibleFor ρ (Set.univ : Set Γ)) (σ : Γ →* Module.End k V)
    (hσ : ∀ (φ : Module.Dual k V) (v : V), (fun g ↦ φ (σ g v)) ∈ regularFunctions ρ) [Nontrivial V] : ∃ v : V, v ≠ 0 ∧ ∀ g, ∃ c : k, σ g v = c • v := by
  classical
  have hσinv (g : Γ) (v : V) : σ g⁻¹ (σ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hσinj (g : Γ) : Function.Injective (σ g) := fun v w h ↦ by rw [← hσinv g v, h, hσinv]
  -- the steps of the derived series are irreducible
  have hirr (j : ℕ) : IsIrreducibleFor ρ (derivedSeries Γ j : Set Γ) := by
    induction j with
    | zero =>
      rw [derivedSeries_zero, Subgroup.coe_top]
      exact hΓ
    | succ j ih =>
      rw [derivedSeries_succ]
      exact ih.commutator
  have step (j : ℕ) (h : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ derivedSeries Γ (j + 1), ∃ c : k, σ g v = c • v) :
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ derivedSeries Γ j, ∃ c : k, σ g v = c • v := by
    let A := derivedSeries Γ j
    let B := derivedSeries Γ (j + 1)
    have hBA : B = ⁅A, A⁆ := derivedSeries_succ Γ j
    have hnormal : B.Normal := derivedSeries_normal Γ (j + 1)
    obtain ⟨v, hv0, hv⟩ := h
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ v = 1 := by
      obtain ⟨φ, hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff k v).not.mpr hv0)
      exact ⟨(φ v)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩
    -- the eigenvalue
    let χ (g : Γ) : k := φ (σ g v)
    have hχ (g : Γ) (hg : g ∈ B) : σ g v = χ g • v := by
      obtain ⟨c, hc⟩ := hv g hg
      have h1 : χ g = c := by
        change φ (σ g v) = c
        rw [hc, map_smul, hφ, smul_eq_mul, mul_one]
      rw [h1, hc]
    have hχreg : χ ∈ regularFunctions ρ := hσ φ v
    -- the eigenvalue is stable under conjugation by `A`
    have hconj (g : Γ) (hg : g ∈ B) (x : Γ) (hx : x ∈ A) : χ (x⁻¹ * g * x) = χ g := by
      have hreg : (fun x ↦ χ (x⁻¹ * g * x)) ∈ regularFunctions ρ := by
        have h1 := inv_mem_regularFunctions (conj_mem_regularFunctions hχreg g 1)
        simpa only [inv_inv, mul_one] using h1
      have hfin : ((fun x ↦ χ (x⁻¹ * g * x)) '' (A : Set Γ)).Finite := by
        refine (Module.End.finite_spectrum (σ g)).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        have hgx : x⁻¹ * g * x ∈ B := by
          have h1 := hnormal.conj_mem g hg x⁻¹
          rwa [inv_inv] at h1
        refine Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector (x := σ x v) ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 ↦ hv0 (hσinj x (h0.trans (map_zero _).symm))⟩)
        have h2 : σ g (σ x v) = σ x (σ (x⁻¹ * g * x) v) := by
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
          congr 2
          group
        rw [h2, hχ _ hgx, map_smul]
      have h1 : χ (x⁻¹ * g * x) = χ (1⁻¹ * g * 1) := (hirr j).eq_of_finite hreg hfin hx (one_mem A)
      rw [h1, inv_one, one_mul, mul_one]
    -- the space of the vectors with this eigenvalue
    let V₁ : Submodule k V :=
      { carrier := {w | ∀ g ∈ B, σ g w = χ g • w}
        add_mem' := fun {a b} ha hb g hg ↦ by rw [map_add, ha g hg, hb g hg, smul_add]
        zero_mem' := fun g _ ↦ by rw [map_zero, smul_zero]
        smul_mem' := fun c a ha g hg ↦ by rw [map_smul, ha g hg, smul_comm] }
    have hV₁ (w : V) : w ∈ V₁ ↔ ∀ g ∈ B, σ g w = χ g • w := Iff.rfl
    have hvV₁ : v ∈ V₁ := (hV₁ v).mpr hχ
    have hne : V₁ ≠ ⊥ := V₁.ne_bot_iff.mpr ⟨v, hvV₁, hv0⟩
    have hst (x : Γ) (hx : x ∈ A) (w : V) (hw : w ∈ V₁) : σ x w ∈ V₁ := (hV₁ _).mpr fun g hg ↦ by
      have hgx : x⁻¹ * g * x ∈ B := by
        have h1 := hnormal.conj_mem g hg x⁻¹
        rwa [inv_inv] at h1
      have h2 : σ g (σ x w) = σ x (σ (x⁻¹ * g * x) w) := by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        congr 2
        group
      rw [h2, hw _ hgx, hconj g hg x hx, map_smul]
    -- the determinant on this space
    let θ : A →* Module.End k V₁ :=
      { toFun := fun x ↦ (σ x).restrict (hst x x.2)
        map_one' := by
          ext w
          change σ ((1 : A) : Γ) w = w
          rw [Subgroup.coe_one, map_one, Module.End.one_apply]
        map_mul' := fun x y ↦ by
          ext w
          change σ ((x * y : A) : Γ) w = σ x (σ y w)
          rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply] }
    let δ : A →* kˣ := (LinearMap.det.comp θ).toHomUnits
    have hdet (g : Γ) (hg : g ∈ B) : χ g ^ Module.finrank k V₁ = 1 := by
      have hgA : g ∈ A := by
        have h1 : B ≤ A := derivedSeries_antitone Γ (Nat.le_succ j)
        exact h1 hg
      have hker : ⁅A, A⁆ ≤ δ.ker.map A.subtype := Subgroup.commutator_le.mpr fun x hx y hy ↦
        ⟨⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹, by
          change δ _ = 1
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel], rfl⟩
      obtain ⟨y, hy, hyg⟩ := hker (hBA ▸ hg)
      have h1 : y = ⟨g, hgA⟩ := Subtype.ext hyg
      subst h1
      have h2 : LinearMap.det (θ ⟨g, hgA⟩) = 1 := congrArg Units.val (show δ _ = 1 from hy)
      have h3 : θ ⟨g, hgA⟩ = χ g • (LinearMap.id : V₁ →ₗ[k] V₁) := by
        ext w
        exact (hV₁ w).mp w.2 g hg
      rw [h3, LinearMap.det_smul, LinearMap.det_id, mul_one] at h2
      exact h2
    -- so the eigenvalue is `1`
    have hpos : 0 < Module.finrank k V₁ := by
      have hnt : Nontrivial V₁ := Submodule.nontrivial_iff_ne_bot.mpr hne
      exact Module.finrank_pos
    have hχ1 (g : Γ) (hg : g ∈ B) : χ g = 1 := by
      have hfin : (χ '' (B : Set Γ)).Finite := by
        refine (Polynomial.finite_setOfPred_isRoot (p := (Polynomial.X ^ Module.finrank k V₁ - 1 : Polynomial k))
          (Polynomial.X_pow_sub_C_ne_zero (R := k) hpos 1)).subset ?_
        rintro _ ⟨g, hg, rfl⟩
        change Polynomial.eval _ _ = 0
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hdet g hg, sub_self]
      rw [(hirr (j + 1)).eq_of_finite hχreg hfin hg (one_mem B)]
      change φ (σ 1 v) = 1
      rw [map_one, Module.End.one_apply, hφ]
    -- the operators commute on this space
    obtain ⟨w, hw, hw0, hwc⟩ := exists_common_eigenvector_of_commute (fun x : A ↦ σ x) V₁ hne (fun x w hw ↦ hst x x.2 w hw) fun x y w hw ↦ by
      have hyx : (y : Γ) * x ∈ A := mul_mem y.2 x.2
      have hcomm : (x : Γ) * y * (x : Γ)⁻¹ * (y : Γ)⁻¹ ∈ B := by
        rw [hBA]
        exact Subgroup.commutator_mem_commutator x.2 y.2
      have h1 : σ x (σ y w) = σ ((x : Γ) * y * (x : Γ)⁻¹ * (y : Γ)⁻¹) (σ (y * x) w) := by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        congr 2
        group
      rw [h1, (hV₁ _).mp (hst _ hyx w hw) _ hcomm, hχ1 _ hcomm, one_smul, map_mul, Module.End.mul_apply]
    exact ⟨w, hw0, fun g hg ↦ hwc ⟨g, hg⟩⟩
  obtain ⟨m, hm⟩ := Group.IsSolvable.solvable (G := Γ)
  have hdown (i : ℕ) (hi : i ≤ m) : ∃ v : V, v ≠ 0 ∧ ∀ g ∈ derivedSeries Γ (m - i), ∃ c : k, σ g v = c • v := by
    induction i with
    | zero =>
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun g hg ↦ ⟨1, ?_⟩⟩
      rw [Nat.sub_zero, hm] at hg
      rw [show g = 1 from hg, map_one, one_smul, Module.End.one_apply]
    | succ i ih =>
      refine step (m - (i + 1)) ?_
      have h1 : m - (i + 1) + 1 = m - i := by lia
      rw [h1]
      exact ih (by lia)
  obtain ⟨v, hv, hvg⟩ := hdown m le_rfl
  refine ⟨v, hv, fun g ↦ hvg g ?_⟩
  rw [Nat.sub_self, derivedSeries_zero]
  trivial

end Eigenvector

namespace Subgroup

/-- A group of matrices which has an eigenvector modulo every proper stable subspace stabilizes a complete flag. -/
lemma exists_flag_of_step {Γ : Subgroup (GL n k)}
    (hstep : ∀ U : Submodule k (n → k), Γ ≤ U.stabilizerGL → U ≠ ⊤ → ∃ x ∉ U, Γ ≤ (U ⊔ Submodule.span k {x}).stabilizerGL) :
    ∃ x : ℕ → n → k, Γ ≤ flagStabilizer x ∧ flagOf x (Fintype.card n) = ⊤ := by
  have key (m : ℕ) : ∃ x : ℕ → n → k, (∀ i ≤ m, Γ ≤ (flagOf x i).stabilizerGL) ∧ ∀ i < m, flagOf x i ≠ ⊤ → x i ∉ flagOf x i := by
    induction m with
    | zero =>
      refine ⟨0, fun i hi g hg u hu ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      obtain rfl := Nat.le_zero.mp hi
      rw [show u = 0 from hu, mulVec_zero]
      exact zero_mem _
    | succ m ih =>
      obtain ⟨x, hst, hx⟩ := ih
      by_cases hU : flagOf x m = ⊤
      · refine ⟨x, fun i hi ↦ ?_, fun i hi hi' ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hi with hi | rfl
          · exact hst i hi
          · have h1 : flagOf x (m + 1) = ⊤ := top_le_iff.mp (hU ▸ flagOf_mono x m.le_succ)
            rw [h1]
            exact fun g _ u _ ↦ trivial
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact hx i hi hi'
          · exact (hi' hU).elim
      · obtain ⟨v, hv, hvst⟩ := hstep _ (hst m le_rfl) hU
        let y : ℕ → n → k := Function.update x m v
        have hy (i : ℕ) (hi : i ≤ m) : flagOf y i = flagOf x i := flagOf_congr fun j hj ↦ Function.update_of_ne (hj.trans_le hi).ne _ _
        have hym : flagOf y (m + 1) = flagOf x m ⊔ Submodule.span k {v} := by
          rw [flagOf_succ, hy m le_rfl, show y m = v from Function.update_self _ _ _]
        refine ⟨y, fun i hi ↦ ?_, fun i hi hi' ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hi with hi | rfl
          · rw [hy i hi]
            exact hst i hi
          · rw [hym]
            exact hvst
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · rw [hy i hi.le] at hi' ⊢
            rw [show y i = x i from Function.update_of_ne hi.ne _ _]
            exact hx i hi hi'
          · rw [hy i le_rfl]
            rw [show y i = v from Function.update_self _ _ _]
            exact hv
  obtain ⟨x, hst, hx⟩ := key (Fintype.card n)
  have htop : flagOf x (Fintype.card n) = ⊤ := by
    by_contra hne
    have h1 : Fintype.card n ≤ Module.finrank k (flagOf x (Fintype.card n)) :=
      le_finrank_flagOf fun i hi ↦ hx i hi fun h ↦ hne (top_le_iff.mp (h ▸ flagOf_mono x hi.le))
    refine hne (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_))
    rwa [Module.finrank_fintype_fun_eq_card]
  refine ⟨x, le_iInf fun i ↦ ?_, htop⟩
  rcases le_total i (Fintype.card n) with hi | hi
  · exact hst i hi
  · have h1 : flagOf x i = ⊤ := top_le_iff.mp (htop ▸ flagOf_mono x hi)
    rw [h1]
    exact fun g _ u _ ↦ trivial

end Subgroup

/-- **Lie–Kolchin**: over an algebraically closed field, let `ρ : Γ →* GL n k` be a homomorphism from a solvable group which is irreducible (connected).
The image of `ρ` stabilizes a complete flag. -/
theorem exists_flag_of_isSolvable [IsAlgClosed k] [Group.IsSolvable Γ] {ρ : Γ →* GL n k} (hΓ : IsIrreducibleFor ρ (Set.univ : Set Γ)) :
    ∃ x : ℕ → n → k, ρ.range ≤ flagStabilizer x ∧ flagOf x (Fintype.card n) = ⊤ := by
  refine Subgroup.exists_flag_of_step fun U hU hUt ↦ ?_
  -- the representation on the quotient by `U`
  have hst (g : Γ) : U ≤ U.comap (mulVecLin (ρ g : Matrix n n k)) := fun u hu ↦ hU ⟨g, rfl⟩ u hu
  let σ : Γ →* Module.End k ((n → k) ⧸ U) :=
    { toFun := fun g ↦ U.mapQ U (mulVecLin (ρ g : Matrix n n k)) (hst g)
      map_one' := by
        refine Submodule.linearMap_qext U (LinearMap.ext fun v ↦ ?_)
        change Submodule.Quotient.mk ((ρ 1 : Matrix n n k) *ᵥ v) = Submodule.Quotient.mk v
        rw [map_one, Units.val_one, one_mulVec]
      map_mul' := fun g h ↦ by
        refine Submodule.linearMap_qext U (LinearMap.ext fun v ↦ ?_)
        change Submodule.Quotient.mk ((ρ (g * h) : Matrix n n k) *ᵥ v) = Submodule.Quotient.mk ((ρ g : Matrix n n k) *ᵥ ((ρ h : Matrix n n k) *ᵥ v))
        rw [map_mul, Units.val_mul, mulVec_mulVec] }
  have hσ (φ : Module.Dual k ((n → k) ⧸ U)) (v : (n → k) ⧸ U) : (fun g ↦ φ (σ g v)) ∈ regularFunctions ρ := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U v
    have h1 : (fun g ↦ φ (σ g (Submodule.Quotient.mk v))) =
        ∑ i, ∑ j, (φ (Submodule.Quotient.mk (Pi.single i 1)) * v j) • fun g ↦ (ρ g : Matrix n n k) i j := by
      funext g
      have h2 : (ρ g : Matrix n n k) *ᵥ v = ∑ i, (∑ j, (ρ g : Matrix n n k) i j * v j) • (Pi.single i 1 : n → k) := by
        refine (pi_eq_sum_univ' _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rfl
      have h3 : φ (Submodule.Quotient.mk ((ρ g : Matrix n n k) *ᵥ v)) = ∑ i, (∑ j, (ρ g : Matrix n n k) i j * v j) * φ (Submodule.Quotient.mk (Pi.single i 1)) := by
        change (φ ∘ₗ U.mkQ) _ = _
        rw [h2, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        rfl
      refine h3.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ Subalgebra.smul_mem _ (entry_mem_regularFunctions i j) _
  have hnt : Nontrivial ((n → k) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hUt
  obtain ⟨v, hv0, hv⟩ := exists_common_eigenvector hΓ σ hσ
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U v
  refine ⟨x, fun hx ↦ hv0 ((Submodule.Quotient.mk_eq_zero U).mpr hx), ?_⟩
  rintro _ ⟨g, rfl⟩ w hw
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨c, hc⟩ := hv g
  have h1 : (ρ g : Matrix n n k) *ᵥ x - c • x ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact hc
  rw [mulVec_add, mulVec_smul]
  refine add_mem (Submodule.mem_sup_left (hst g hu)) (Submodule.smul_mem _ _ ?_)
  rw [← sub_add_cancel ((ρ g : Matrix n n k) *ᵥ x) (c • x)]
  exact Submodule.add_mem_sup h1 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
