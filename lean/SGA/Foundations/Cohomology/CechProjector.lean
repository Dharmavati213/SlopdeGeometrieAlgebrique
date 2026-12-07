/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechMonomial
import SGA.Foundations.Cohomology.CechPullback

/-!
# Comparing Čech complexes with commuting projectors

Let `f : X ⟶ Y` be continuous, `U : Fin k → Opens Y`, `P` and `Q` presheaves of abelian groups on
`Y` and `X`, and `φ : P ⟶ f_* Q`. Suppose that the groups of sections of `P` over the finite
intersections `U_x` and of `Q` over the `f⁻¹ U_x` embed compatibly (`Φ`, `Ψ`) into a fixed abelian
group `T`, with images `A I` and `B I` depending only on the set `I` of indices of `x`. This file
gives a criterion for the map of Čech complexes `Č(U, P) → Č(f⁻¹ U, Q)` to induce bijections in
cohomology: endomorphisms `π j` of `T` (`j : Fin k`), idempotent and commuting on `B univ`, with

* `π j` maps `A I` into `A (I \ {j})` and `B I` into `B (I \ {j})`, and fixes `B I` for `j ∉ I`;
* an element of `B univ` killed by every `π j` lies in `A univ`;
* `B ∅ ≤ A ∅`.

This is the combinatorial core of Serre's comparison of the algebraic and analytic Čech
cohomology of `𝒪(d)` on `ℙⁿ` (Serre, *GAGA*, no. 12; SGA 1 XII.4.3): there `T` is the group of
functions on the torus `(ℂ*)ⁿ⁺¹`, `A I` the Laurent polynomials and `B I` the holomorphic functions
on the cone `{zᵢ ≠ 0, i ∈ I}` (homogeneous of degree `d`), and `π j` the projection onto the part
with nonnegative exponents in `z_j`.

The proof uses `R m = (1 - π 0) ∘ ⋯ ∘ (1 - π (m - 1))` and the telescoping identity
`1 = R k + ∑ⱼ R j ∘ π j` (`cechProjectorProd_add_sum`). The operator `R k` kills `B I` for
`I ≠ univ` and maps `B univ` into `A univ`; on cocycles, `R j ∘ π j` is the coboundary of the cone
on `j` (`cechDConst_cons`), and it preserves both families of cochains.

## Main results

* `HomologicalComplex.bijective_homologyMap_of_ab`: an element-wise criterion for a morphism of
  complexes of abelian groups to induce a bijection in homology.
* `TopCat.Presheaf.exists_cechDConst_add_of_projectors`,
  `TopCat.Presheaf.mem_of_cechDConst_zero_of_projectors`,
  `TopCat.Presheaf.exists_cechDConst_eq_of_projectors`: surjectivity and injectivity in
  cohomology for the complexes of `T`-valued cochains with values in `A` and in `B`.
* `TopCat.Presheaf.bijective_homologyMap_cechPullbackComplexMap_zero_of_embedding`,
  `TopCat.Presheaf.bijective_homologyMap_cechPullbackComplexMap_succ_of_embedding`: reduction
  from Čech complexes to `T`-valued cochains, through the embeddings `Φ` and `Ψ`.
* `TopCat.Presheaf.bijective_homologyMap_cechPullbackComplexMap_of_projectors`: the criterion.
-/

universe v u

open CategoryTheory Limits TopologicalSpace Opposite

/-! ### Homology of complexes of abelian groups, element-wise -/

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex AddCommGrpCat.{v} c}

/-- A cocycle of a complex of abelian groups lifts to the cycles. -/
lemma exists_iCycles_eq_of_ab (K : HomologicalComplex AddCommGrpCat.{v} c) {j k : ι}
    (hk : c.next j = k) (x : K.X j) (hx : K.d j k x = 0) :
    ∃ w : K.cycles j, K.iCycles j w = x := by
  subst hk
  exact ⟨(K.sc j).abCyclesIso.inv ⟨x, hx⟩, (K.sc j).abCyclesIso_inv_apply_iCycles _⟩

/-- A cycle whose homology class vanishes is a boundary. -/
lemma exists_toCycles_eq_of_ab (K : HomologicalComplex AddCommGrpCat.{v} c) {i j : ι}
    (hi : c.prev j = i) (z : K.cycles j) (hz : K.homologyπ j z = 0) :
    ∃ b : K.X i, K.toCycles i j b = z := by
  have hS := (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ i j)).exact_of_g_is_cokernel
    (K.homologyIsCokernel i j hi)
  rw [ShortComplex.ab_exact_iff] at hS
  exact hS z hz

/-- An element-wise criterion for a morphism `φ : K ⟶ L` of complexes of abelian groups to induce
a bijection `Hʲ(K) → Hʲ(L)`: every cocycle of `L` is cohomologous to the image of a cocycle of
`K`, and a cocycle of `K` whose image is a coboundary is a coboundary. -/
theorem bijective_homologyMap_of_ab (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k)
    (hsurj : ∀ y : L.X j, L.d j k y = 0 →
      ∃ x : K.X j, K.d j k x = 0 ∧ ∃ b : L.X i, y = φ.f j x + L.d i j b)
    (hinj : ∀ x : K.X j, K.d j k x = 0 → ∀ b : L.X i, φ.f j x = L.d i j b →
      ∃ a : K.X i, K.d i j a = x) :
    Function.Bijective (homologyMap φ j) := by
  have hπK : Function.Surjective (K.homologyπ j) :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  have hπL : Function.Surjective (L.homologyπ j) :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  have hiL : Function.Injective (L.iCycles j) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hiK : Function.Injective (K.iCycles j) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hdK (w : K.cycles j) : K.d j k (K.iCycles j w) = 0 := by
    rw [← ConcreteCategory.comp_apply, K.iCycles_d]
    rfl
  have hdL (w : L.cycles j) : L.d j k (L.iCycles j w) = 0 := by
    rw [← ConcreteCategory.comp_apply, L.iCycles_d]
    rfl
  have hcyc (w : K.cycles j) : L.iCycles j (cyclesMap φ j w) = φ.f j (K.iCycles j w) := by
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply]
  have hnat (w : K.cycles j) :
      homologyMap φ j (K.homologyπ j w) = L.homologyπ j (cyclesMap φ j w) := by
    rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]
  have htoπ {M : HomologicalComplex AddCommGrpCat.{v} c} (b : M.X i) :
      M.homologyπ j (M.toCycles i j b) = 0 := by
    rw [← ConcreteCategory.comp_apply, M.toCycles_comp_homologyπ]
    rfl
  have hto {M : HomologicalComplex AddCommGrpCat.{v} c} (b : M.X i) :
      M.iCycles j (M.toCycles i j b) = M.d i j b := by
    rw [← ConcreteCategory.comp_apply, M.toCycles_i]
  refine ⟨(injective_iff_map_eq_zero (homologyMap φ j).hom).mpr fun h hh ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hπK h
    have hh' : homologyMap φ j (K.homologyπ j w) = 0 := hh
    rw [hnat] at hh'
    obtain ⟨b, hb⟩ := exists_toCycles_eq_of_ab L hi _ hh'
    obtain ⟨a, ha⟩ := hinj _ (hdK w) b (by rw [← hcyc, ← hb, hto])
    have : K.toCycles i j a = w := hiK (by rw [hto, ha])
    rw [← this, htoπ]
  · obtain ⟨z, rfl⟩ := hπL h
    obtain ⟨x, hx, b, hb⟩ := hsurj _ (hdL z)
    obtain ⟨w, rfl⟩ := exists_iCycles_eq_of_ab K hk x hx
    refine ⟨K.homologyπ j w, ?_⟩
    have : cyclesMap φ j w = z - L.toCycles i j b :=
      hiL (by rw [hcyc, map_sub, hto, hb, add_sub_cancel_right])
    rw [hnat, this, map_sub, htoπ, sub_zero]

end HomologicalComplex

namespace TopCat.Presheaf

/-! ### The projectors -/

section Projector

variable {T : Type*} [AddCommGroup T] {k : ℕ} (π : Fin k → T →+ T)

/-- The `m`-th projector `π m` for `m < k`, extended by `0` for `m ≥ k`. -/
def cechProjectorNat (m : ℕ) : T →+ T :=
  if h : m < k then π ⟨m, h⟩ else 0

/-- The composite `R m = (1 - π 0) ∘ ⋯ ∘ (1 - π (m - 1))`; `R k` kills every `π j`. -/
def cechProjectorProd : ℕ → T →+ T
  | 0 => AddMonoidHom.id T
  | m + 1 => (cechProjectorProd m).comp (AddMonoidHom.id T - cechProjectorNat π m)

lemma cechProjectorNat_val (j : Fin k) : cechProjectorNat π j = π j := by
  simp only [cechProjectorNat, j.isLt, ↓reduceDIte]

@[simp]
lemma cechProjectorProd_zero_apply (t : T) : cechProjectorProd π 0 t = t :=
  rfl

lemma cechProjectorProd_succ_apply (m : ℕ) (t : T) :
    cechProjectorProd π (m + 1) t = cechProjectorProd π m (t - cechProjectorNat π m t) :=
  rfl

/-- Telescoping: `R m t + ∑_{l < m} R l (π l t) = t`. -/
lemma cechProjectorProd_add_sum_range (m : ℕ) (t : T) :
    cechProjectorProd π m t +
      ∑ l ∈ Finset.range m, cechProjectorProd π l (cechProjectorNat π l t) = t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, cechProjectorProd_succ_apply, map_sub]
    conv_rhs => rw [← ih]
    abel

/-- `R k t + ∑ⱼ R j (π j t) = t`. -/
lemma cechProjectorProd_add_sum (t : T) :
    cechProjectorProd π k t + ∑ j : Fin k, cechProjectorProd π j (π j t) = t := by
  conv_rhs => rw [← cechProjectorProd_add_sum_range π k t]
  rw [Finset.sum_range]
  simp only [cechProjectorNat_val]

variable {π}

section Subgroup

variable (S : Finset (Fin k) → AddSubgroup T) (hS : Monotone S)
  (hπS : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ S I, π j t ∈ S (I.erase j))
include hS hπS

/-- The `π j`, hence the `R m`, preserve each `S I` (for `S = A` or `B`). -/
lemma cechProjectorNat_mem (m : ℕ) {I : Finset (Fin k)} {t : T} (ht : t ∈ S I) :
    cechProjectorNat π m t ∈ S I := by
  unfold cechProjectorNat
  split_ifs with h
  · exact hS (Finset.erase_subset _ _) (hπS _ _ t ht)
  · exact zero_mem _

lemma cechProjectorProd_mem (m : ℕ) {I : Finset (Fin k)} {t : T} (ht : t ∈ S I) :
    cechProjectorProd π m t ∈ S I := by
  induction m generalizing t with
  | zero => exact ht
  | succ m ih => exact ih (sub_mem ht (cechProjectorNat_mem S hS hπS m ht))

end Subgroup

section Kill

variable (B : Finset (Fin k) → AddSubgroup T) (hB : Monotone B)
  (hπB : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ B I, π j t ∈ B (I.erase j))
include hB hπB

/-- `1 - π j` kills `B I` for `j ∉ I`, hence so does `R m` for `m > j`. -/
lemma cechProjectorProd_eq_zero
    (hπfix : ∀ (j : Fin k) (I : Finset (Fin k)), j ∉ I → ∀ t ∈ B I, π j t = t)
    {I : Finset (Fin k)} {j : Fin k} (hj : j ∉ I) :
    ∀ m : ℕ, (j : ℕ) < m → ∀ t ∈ B I, cechProjectorProd π m t = 0
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, h, t, ht => by
    rw [cechProjectorProd_succ_apply]
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h' | h'
    · rw [← h', cechProjectorNat_val, hπfix j I hj t ht, sub_self, map_zero]
    · exact cechProjectorProd_eq_zero hπfix hj m h' _
        (sub_mem ht (cechProjectorNat_mem B hB hπB m ht))

/-- The `π i` commute with `R m` on `B univ`. -/
lemma cechProjectorProd_comm
    (hcomm : ∀ i j : Fin k, ∀ t ∈ B Finset.univ, π i (π j t) = π j (π i t)) (i : Fin k)
    (m : ℕ) :
    ∀ t ∈ B Finset.univ, π i (cechProjectorProd π m t) = cechProjectorProd π m (π i t) := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    intro t ht
    rw [cechProjectorProd_succ_apply, ih _ (sub_mem ht (cechProjectorNat_mem B hB hπB m ht)),
      cechProjectorProd_succ_apply, map_sub]
    congr 2
    unfold cechProjectorNat
    split_ifs with h
    · exact hcomm _ _ t ht
    · simp

/-- `π j ∘ R m = 0` on `B univ` for `j < m`. -/
lemma map_cechProjectorProd_eq_zero
    (hidem : ∀ j : Fin k, ∀ t ∈ B Finset.univ, π j (π j t) = π j t)
    (hcomm : ∀ i j : Fin k, ∀ t ∈ B Finset.univ, π i (π j t) = π j (π i t)) (j : Fin k) :
    ∀ m : ℕ, (j : ℕ) < m → ∀ t ∈ B Finset.univ, π j (cechProjectorProd π m t) = 0
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, h, t, ht => by
    rw [cechProjectorProd_succ_apply]
    have ht' := sub_mem ht (cechProjectorNat_mem B hB hπB m ht)
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h' | h'
    · rw [cechProjectorProd_comm B hB hπB hcomm j m _ ht', ← h', cechProjectorNat_val, map_sub,
        hidem j t ht, sub_self, map_zero]
    · exact map_cechProjectorProd_eq_zero hidem hcomm j m h' _ ht'

/-- `Q = R k` maps `B I` into `A I`: it kills `B I` for `I ≠ univ`, and maps `B univ` into the
elements killed by all `π j`. -/
lemma cechProjectorProd_mem_of_mem (A : Finset (Fin k) → AddSubgroup T)
    (hidem : ∀ j : Fin k, ∀ t ∈ B Finset.univ, π j (π j t) = π j t)
    (hcomm : ∀ i j : Fin k, ∀ t ∈ B Finset.univ, π i (π j t) = π j (π i t))
    (hπfix : ∀ (j : Fin k) (I : Finset (Fin k)), j ∉ I → ∀ t ∈ B I, π j t = t)
    (hneg : ∀ t ∈ B Finset.univ, (∀ j, π j t = 0) → t ∈ A Finset.univ)
    {I : Finset (Fin k)} {t : T} (ht : t ∈ B I) : cechProjectorProd π k t ∈ A I := by
  by_cases hI : I = Finset.univ
  · subst hI
    exact hneg _ (cechProjectorProd_mem B hB hπB k ht) fun j ↦
      map_cechProjectorProd_eq_zero B hB hπB hidem hcomm j k j.isLt t ht
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra h
      push Not at h
      exact hI (Finset.eq_univ_iff_forall.mpr h)
    rw [cechProjectorProd_eq_zero B hB hπB hπfix hj k j.isLt t ht]
    exact zero_mem _

end Kill

end Projector

/-! ### Cochains with values in `T` -/

section Cochain

variable {T : Type*} [AddCommGroup T] {k : ℕ} {π : Fin k → T →+ T}

lemma cechDConst_finsetSum_apply {ι : Type*} {L : Type*} [AddCommGroup L] {α : Type*}
    (s : Finset α) {n : ℕ} (b : α → (Fin (n + 1) → ι) → L) (x : Fin (n + 2) → ι) :
    cechDConst n (fun y ↦ ∑ a ∈ s, b a y) x = ∑ a ∈ s, cechDConst n (b a) x := by
  simp only [cechDConst, Finset.smul_sum]
  exact Finset.sum_comm

lemma image_cons_erase_subset {n : ℕ} (j : Fin k) (y : Fin (n + 1) → Fin k) :
    (Finset.univ.image (Fin.cons j y : Fin (n + 2) → Fin k)).erase j ⊆ Finset.univ.image y := by
  intro z hz
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
  obtain ⟨hzj, a, rfl⟩ := hz
  induction a using Fin.cases with
  | zero => exact absurd rfl hzj
  | succ a => exact ⟨a, rfl⟩

variable (π) in
/-- The cone part of the decomposition of a cocycle: `y ↦ ∑ⱼ R j (π j (c (j, y)))`. -/
def cechProjectorCone {n : ℕ} (c : (Fin (n + 2) → Fin k) → T) (y : Fin (n + 1) → Fin k) : T :=
  ∑ j : Fin k, cechProjectorProd π j (π j (c (Fin.cons j y)))

variable (π) in
/-- Every cocycle `c` of positive degree decomposes as `c = Q ∘ c + d (cone c)`. -/
lemma eq_add_cechDConst_cechProjectorCone {p : ℕ} (c : (Fin (p + 2) → Fin k) → T)
    (hc : cechDConst (p + 1) c = 0) :
    c = (fun x ↦ cechProjectorProd π k (c x)) + cechDConst p (cechProjectorCone π c) := by
  funext x
  have hj (j : Fin k) : c x = cechDConst p (fun y ↦ c (Fin.cons j y)) x := by
    have h := congrFun hc (Fin.cons j x)
    rw [cechDConst_cons, Pi.zero_apply, sub_eq_zero] at h
    rw [h, cechDConst]
  have hj' (j : Fin k) : cechProjectorProd π j (π j (c x)) =
      cechDConst p (fun y ↦ cechProjectorProd π j (π j (c (Fin.cons j y)))) x := by
    rw [hj j]
    exact (congrFun (cechDConst_map ((cechProjectorProd π j).comp (π j)) p _) x).symm
  rw [Pi.add_apply, show cechProjectorCone π c = fun y ↦
    ∑ j : Fin k, cechProjectorProd π j (π j (c (Fin.cons j y))) from rfl,
    cechDConst_finsetSum_apply]
  simp only [← hj']
  exact (cechProjectorProd_add_sum π (c x)).symm

lemma cechProjectorCone_mem (S : Finset (Fin k) → AddSubgroup T) (hS : Monotone S)
    (hπS : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ S I, π j t ∈ S (I.erase j)) {n : ℕ}
    (c : (Fin (n + 2) → Fin k) → T) (hc : ∀ x, c x ∈ S (Finset.univ.image x))
    (y : Fin (n + 1) → Fin k) : cechProjectorCone π c y ∈ S (Finset.univ.image y) :=
  sum_mem fun j _ ↦ cechProjectorProd_mem S hS hπS j
    (hS (image_cons_erase_subset j y) (hπS j _ _ (hc _)))

variable (A B : Finset (Fin k) → AddSubgroup T) (hAmono : Monotone A) (hBmono : Monotone B)
  (hπA : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ A I, π j t ∈ A (I.erase j))
  (hπB : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ B I, π j t ∈ B (I.erase j))
  (hidem : ∀ j : Fin k, ∀ t ∈ B Finset.univ, π j (π j t) = π j t)
  (hcomm : ∀ i j : Fin k, ∀ t ∈ B Finset.univ, π i (π j t) = π j (π i t))
  (hπfix : ∀ (j : Fin k) (I : Finset (Fin k)), j ∉ I → ∀ t ∈ B I, π j t = t)
  (hneg : ∀ t ∈ B Finset.univ, (∀ j, π j t = 0) → t ∈ A Finset.univ)
  (hempty : B ∅ ≤ A ∅)

include hBmono hπB hidem hcomm hπfix hneg in
/-- Surjectivity in positive degree: a cocycle with values in `B` is the sum of a cochain with
values in `A` and of the coboundary of a cochain with values in `B`. -/
theorem exists_cechDConst_add_of_projectors {p : ℕ} (c : (Fin (p + 2) → Fin k) → T)
    (hc : ∀ x, c x ∈ B (Finset.univ.image x)) (hdc : cechDConst (p + 1) c = 0) :
    ∃ a : (Fin (p + 2) → Fin k) → T, (∀ x, a x ∈ A (Finset.univ.image x)) ∧
      ∃ b : (Fin (p + 1) → Fin k) → T, (∀ y, b y ∈ B (Finset.univ.image y)) ∧
        c = a + cechDConst p b :=
  ⟨_, fun x ↦ cechProjectorProd_mem_of_mem B hBmono hπB A hidem hcomm hπfix hneg (hc x), _,
    cechProjectorCone_mem B hBmono hπB c hc, eq_add_cechDConst_cechProjectorCone π c hdc⟩

include hAmono hπA hBmono hπB hidem hcomm hπfix hneg hempty in
/-- Surjectivity in degree `0`: a cocycle of degree `0` with values in `B` has values in `A`. -/
theorem mem_of_cechDConst_zero_of_projectors (c : (Fin 1 → Fin k) → T)
    (hc : ∀ x, c x ∈ B (Finset.univ.image x)) (hdc : cechDConst 0 c = 0) (x : Fin 1 → Fin k) :
    c x ∈ A (Finset.univ.image x) := by
  -- `c` is constant
  have hconst (j : Fin k) : c x = c (fun _ ↦ j) := by
    have h := congrFun hdc (Fin.cons j x)
    rw [cechDConst, Fin.sum_univ_two, Pi.zero_apply] at h
    have h₀ : (Fin.cons j x : Fin 2 → Fin k) ∘ Fin.succAbove 0 = x := by
      funext a
      fin_cases a
      rfl
    have h₁ : (Fin.cons j x : Fin 2 → Fin k) ∘ Fin.succAbove 1 = fun _ ↦ j := by
      funext a
      fin_cases a
      rfl
    rw [h₀, h₁] at h
    simpa [neg_add_eq_zero, sub_eq_zero, ← sub_eq_add_neg] using h
  rw [← cechProjectorProd_add_sum π (c x)]
  refine add_mem (cechProjectorProd_mem_of_mem B hBmono hπB A hidem hcomm hπfix hneg (hc x))
    (sum_mem fun j _ ↦ hAmono (Finset.empty_subset _) ?_)
  rw [hconst j]
  refine cechProjectorProd_mem A hAmono hπA j (hempty (hBmono ?_ (hπB j _ _ (hc _))))
  intro z hz
  simp at hz

include hAmono hπA hBmono hπB hidem hcomm hπfix hneg in
/-- Injectivity in positive degree: a cochain with values in `A` which is the coboundary of a
cochain with values in `B` is the coboundary of a cochain with values in `A`. -/
theorem exists_cechDConst_eq_of_projectors {p : ℕ} (a : (Fin (p + 2) → Fin k) → T)
    (ha : ∀ x, a x ∈ A (Finset.univ.image x)) (b : (Fin (p + 1) → Fin k) → T)
    (hb : ∀ y, b y ∈ B (Finset.univ.image y)) (hab : cechDConst p b = a) :
    ∃ a' : (Fin (p + 1) → Fin k) → T, (∀ y, a' y ∈ A (Finset.univ.image y)) ∧
      cechDConst p a' = a := by
  have hda : cechDConst (p + 1) a = 0 := by
    rw [← hab]
    exact cechDConst_cechDConst p b
  refine ⟨(fun y ↦ cechProjectorProd π k (b y)) + cechProjectorCone π a, fun y ↦ add_mem
    (cechProjectorProd_mem_of_mem B hBmono hπB A hidem hcomm hπfix hneg (hb y))
    (cechProjectorCone_mem A hAmono hπA a ha y), ?_⟩
  conv_rhs => rw [eq_add_cechDConst_cechProjectorCone π a hda]
  rw [cechDConst_add, cechDConst_map, hab]

end Cochain

/-! ### Transfer to Čech complexes -/

section Transfer

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {k : ℕ} (U : Fin k → Opens Y)
  {P : TopCat.Presheaf AddCommGrpCat.{u} Y} {Q : TopCat.Presheaf AddCommGrpCat.{u} X}
  (φ : P ⟶ (Presheaf.pushforward _ f).obj Q) {T : Type*} [AddCommGroup T]

/-- Degree `0` of the reduction of `bijective_homologyMap_cechPullbackComplexMap_of_projectors`
to `T`-valued cochains: if every `0`-cocycle with values in the images of `Ψ` has values in the
images of `Φ`, the map `Ȟ⁰(U, P) → Ȟ⁰(f⁻¹ U, Q)` is bijective. -/
theorem bijective_homologyMap_cechPullbackComplexMap_zero_of_embedding
    (Φ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), P.obj (op (cechOpen U x)) →+ T)
    (Ψ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k),
      Q.obj (op (cechOpen (fun i ↦ (Opens.map f).obj (U i)) x)) →+ T)
    (hΦ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin k) (y : Fin (m' + 1) → Fin k)
      (h : cechOpen U x ≤ cechOpen U y) (s : P.obj (op (cechOpen U y))),
      Φ x (P.map (homOfLE h).op s) = Φ y s)
    (hΨ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin k) (y : Fin (m' + 1) → Fin k)
      (h : cechOpen (fun i ↦ (Opens.map f).obj (U i)) x ≤
        cechOpen (fun i ↦ (Opens.map f).obj (U i)) y)
      (s : Q.obj (op (cechOpen (fun i ↦ (Opens.map f).obj (U i)) y))),
      Ψ x (Q.map (homOfLE h).op s) = Ψ y s)
    (hΦinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Function.Injective (Φ x))
    (hΨinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Function.Injective (Ψ x))
    (hφ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k) (s : P.obj (op (cechOpen U x))),
      Ψ x (Q.map (homOfLE (cechOpen_map f U x).le).op (φ.app (op (cechOpen U x)) s)) = Φ x s)
    (hsurj : ∀ c : (Fin 1 → Fin k) → T, (∀ x, c x ∈ Set.range (Ψ x)) → cechDConst 0 c = 0 →
      ∀ x, c x ∈ Set.range (Φ x)) :
    Function.Bijective (HomologicalComplex.homologyMap (cechPullbackComplexMap f U φ) 0) := by
  have hmap {n : ℕ} (c : CechCochain U P n) (x : Fin (n + 1) → Fin k) :
      Ψ x (cechPullbackCochainMap f U φ n c x) = Φ x (c x) := by
    rw [cechPullbackCochainMap_apply]
    exact hφ x (c x)
  refine HomologicalComplex.bijective_homologyMap_of_ab _ 0 0 1 CochainComplex.prev_nat_zero
    (CochainComplex.next ℕ 0) (fun y hy ↦ ?_) (fun x _ b hxb ↦ ?_)
  · change CechCochain _ Q 0 at y
    rw [cechComplex_d_apply] at hy
    have hc := hsurj (fun x ↦ Ψ x (y x)) (fun x ↦ ⟨y x, rfl⟩) (funext fun x ↦ by
      rw [← cechD_embedding _ Q Ψ hΨ, hy]
      exact map_zero _)
    choose a ha using hc
    refine ⟨a, ?_, 0, ?_⟩
    · change (cechComplex U P).d 0 1 a = 0
      rw [cechComplex_d_apply]
      funext x
      apply hΦinj x
      rw [cechD_embedding U P Φ hΦ]
      simp only [ha]
      rw [← cechD_embedding _ Q Ψ hΨ, hy]
      exact (map_zero (Ψ x)).trans (map_zero (Φ x)).symm
    · rw [map_zero, add_zero]
      funext x
      apply hΨinj x
      change Ψ x (y x) = Ψ x (cechPullbackCochainMap f U φ 0 a x)
      rw [hmap, ha]
  · change CechCochain U P 0 at x
    have hd : (cechComplex (fun i ↦ (Opens.map f).obj (U i)) Q).d 0 0 = 0 :=
      HomologicalComplex.shape _ 0 0 (by simp)
    rw [hd] at hxb
    refine ⟨0, ?_⟩
    rw [HomologicalComplex.shape _ 0 0 (by simp)]
    change (0 : CechCochain U P 0) = x
    funext z
    apply hΦinj z
    rw [← hmap x z]
    change Φ z 0 = Ψ z ((cechPullbackComplexMap f U φ).f 0 x z)
    rw [hxb]
    exact (map_zero _).trans (map_zero _).symm

/-- Positive degrees of the reduction of
`bijective_homologyMap_cechPullbackComplexMap_of_projectors` to `T`-valued cochains: if
surjectivity and injectivity hold for the complexes of `T`-valued cochains with values in the
images of `Φ` and `Ψ`, the map `Ȟᵖ⁺¹(U, P) → Ȟᵖ⁺¹(f⁻¹ U, Q)` is bijective. -/
theorem bijective_homologyMap_cechPullbackComplexMap_succ_of_embedding
    (Φ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), P.obj (op (cechOpen U x)) →+ T)
    (Ψ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k),
      Q.obj (op (cechOpen (fun i ↦ (Opens.map f).obj (U i)) x)) →+ T)
    (hΦ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin k) (y : Fin (m' + 1) → Fin k)
      (h : cechOpen U x ≤ cechOpen U y) (s : P.obj (op (cechOpen U y))),
      Φ x (P.map (homOfLE h).op s) = Φ y s)
    (hΨ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin k) (y : Fin (m' + 1) → Fin k)
      (h : cechOpen (fun i ↦ (Opens.map f).obj (U i)) x ≤
        cechOpen (fun i ↦ (Opens.map f).obj (U i)) y)
      (s : Q.obj (op (cechOpen (fun i ↦ (Opens.map f).obj (U i)) y))),
      Ψ x (Q.map (homOfLE h).op s) = Ψ y s)
    (hΦinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Function.Injective (Φ x))
    (hΨinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Function.Injective (Ψ x))
    (hφ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k) (s : P.obj (op (cechOpen U x))),
      Ψ x (Q.map (homOfLE (cechOpen_map f U x).le).op (φ.app (op (cechOpen U x)) s)) = Φ x s)
    (p : ℕ)
    (hsurj : ∀ c : (Fin (p + 2) → Fin k) → T, (∀ x, c x ∈ Set.range (Ψ x)) →
      cechDConst (p + 1) c = 0 →
      ∃ a : (Fin (p + 2) → Fin k) → T, (∀ x, a x ∈ Set.range (Φ x)) ∧
        ∃ b : (Fin (p + 1) → Fin k) → T, (∀ y, b y ∈ Set.range (Ψ y)) ∧ c = a + cechDConst p b)
    (hinj : ∀ a : (Fin (p + 2) → Fin k) → T, (∀ x, a x ∈ Set.range (Φ x)) →
      ∀ b : (Fin (p + 1) → Fin k) → T, (∀ y, b y ∈ Set.range (Ψ y)) → cechDConst p b = a →
      ∃ a' : (Fin (p + 1) → Fin k) → T, (∀ y, a' y ∈ Set.range (Φ y)) ∧ cechDConst p a' = a) :
    Function.Bijective (HomologicalComplex.homologyMap (cechPullbackComplexMap f U φ) (p + 1)) := by
  have hmap {n : ℕ} (c : CechCochain U P n) (x : Fin (n + 1) → Fin k) :
      Ψ x (cechPullbackCochainMap f U φ n c x) = Φ x (c x) := by
    rw [cechPullbackCochainMap_apply]
    exact hφ x (c x)
  refine HomologicalComplex.bijective_homologyMap_of_ab _ p (p + 1) (p + 2)
    (CochainComplex.prev_nat_succ p) (CochainComplex.next ℕ (p + 1)) (fun y hy ↦ ?_)
    (fun x _ b hxb ↦ ?_)
  · change CechCochain _ Q (p + 1) at y
    rw [cechComplex_d_apply] at hy
    obtain ⟨a, ha, b, hb, hcab⟩ := hsurj (fun x ↦ Ψ x (y x)) (fun x ↦ ⟨y x, rfl⟩)
      (funext fun x ↦ by
        rw [← cechD_embedding _ Q Ψ hΨ, hy]
        exact map_zero _)
    choose a' ha' using ha
    choose b' hb' using hb
    have hda : cechDConst (p + 1) a = 0 := by
      rw [show a = (fun x ↦ Ψ x (y x)) - cechDConst p b from (eq_sub_of_add_eq hcab.symm),
        cechDConst_sub, cechDConst_cechDConst, sub_zero]
      funext x
      rw [← cechD_embedding _ Q Ψ hΨ, hy]
      exact map_zero _
    refine ⟨a', ?_, b', ?_⟩
    · change (cechComplex U P).d (p + 1) (p + 2) a' = 0
      rw [cechComplex_d_apply]
      funext x
      apply hΦinj x
      rw [cechD_embedding U P Φ hΦ]
      simp only [ha']
      rw [hda]
      exact (map_zero _).symm
    · funext x
      apply hΨinj x
      change Ψ x (y x) = Ψ x (cechPullbackCochainMap f U φ (p + 1) a' x +
        (cechComplex _ Q).d p (p + 1) b' x)
      rw [cechComplex_d_apply, map_add, hmap, cechD_embedding _ Q Ψ hΨ, ha']
      simp only [hb']
      exact congrFun hcab x
  · change CechCochain U P (p + 1) at x
    change CechCochain _ Q p at b
    obtain ⟨a', ha', hda'⟩ := hinj (fun z ↦ Φ z (x z)) (fun z ↦ ⟨x z, rfl⟩)
      (fun y ↦ Ψ y (b y)) (fun y ↦ ⟨b y, rfl⟩) (funext fun z ↦ by
        rw [← cechD_embedding _ Q Ψ hΨ, ← cechComplex_d_apply, ← hxb]
        exact hmap x z)
    choose a'' ha'' using ha'
    refine ⟨a'', ?_⟩
    change (cechComplex U P).d p (p + 1) a'' = x
    rw [cechComplex_d_apply]
    funext z
    apply hΦinj z
    rw [cechD_embedding U P Φ hΦ]
    simp only [ha'']
    rw [hda']

/-- **Čech complexes compared through commuting projectors.** Let `φ : P ⟶ f_* Q`, and let the
sections of `P` over the finite intersections `U_x` and those of `Q` over the `f⁻¹ U_x` embed
compatibly (`Φ`, `Ψ`, compatible with `φ`) into an abelian group `T`, with images `A I` and
`B I`, `I` the set of indices of `x`. Let `π j` (`j : Fin k`) be endomorphisms of `T`, idempotent
and commuting with each other on `B univ`, such that `π j` maps `A I` into `A (I \ {j})` and
`B I` into `B (I \ {j})` and fixes `B I` for `j ∉ I`, such that an element of `B univ` killed by
every `π j` lies in `A univ`, and such that `B ∅ ≤ A ∅`. Then the map of Čech cohomology
`Ȟᵖ(U, P) → Ȟᵖ(f⁻¹ U, Q)` is bijective for every `p`.

This is the comparison of the algebraic and analytic Čech complexes of `𝒪(d)` on `ℙⁿ` in Serre's
proof of GAGA (SGA 1 XII.4.3; Serre, *GAGA*, no. 12). -/
theorem bijective_homologyMap_cechPullbackComplexMap_of_projectors
    (Φ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), P.obj (op (cechOpen U x)) →+ T)
    (Ψ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k),
      Q.obj (op (cechOpen (fun i ↦ (Opens.map f).obj (U i)) x)) →+ T)
    (hΦ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin k) (y : Fin (m' + 1) → Fin k)
      (h : cechOpen U x ≤ cechOpen U y) (s : P.obj (op (cechOpen U y))),
      Φ x (P.map (homOfLE h).op s) = Φ y s)
    (hΨ : ∀ {m m' : ℕ} (x : Fin (m + 1) → Fin k) (y : Fin (m' + 1) → Fin k)
      (h : cechOpen (fun i ↦ (Opens.map f).obj (U i)) x ≤
        cechOpen (fun i ↦ (Opens.map f).obj (U i)) y)
      (s : Q.obj (op (cechOpen (fun i ↦ (Opens.map f).obj (U i)) y))),
      Ψ x (Q.map (homOfLE h).op s) = Ψ y s)
    (hΦinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Function.Injective (Φ x))
    (hΨinj : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Function.Injective (Ψ x))
    (hφ : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k) (s : P.obj (op (cechOpen U x))),
      Ψ x (Q.map (homOfLE (cechOpen_map f U x).le).op (φ.app (op (cechOpen U x)) s)) = Φ x s)
    (A B : Finset (Fin k) → AddSubgroup T)
    (hA : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Set.range (Φ x) = A (Finset.univ.image x))
    (hB : ∀ {m : ℕ} (x : Fin (m + 1) → Fin k), Set.range (Ψ x) = B (Finset.univ.image x))
    (π : Fin k → T →+ T)
    (hidem : ∀ j : Fin k, ∀ t ∈ B Finset.univ, π j (π j t) = π j t)
    (hcomm : ∀ i j : Fin k, ∀ t ∈ B Finset.univ, π i (π j t) = π j (π i t))
    (hAmono : Monotone A) (hBmono : Monotone B)
    (hπA : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ A I, π j t ∈ A (I.erase j))
    (hπB : ∀ (j : Fin k) (I : Finset (Fin k)), ∀ t ∈ B I, π j t ∈ B (I.erase j))
    (hπfix : ∀ (j : Fin k) (I : Finset (Fin k)), j ∉ I → ∀ t ∈ B I, π j t = t)
    (hneg : ∀ t ∈ B Finset.univ, (∀ j, π j t = 0) → t ∈ A Finset.univ)
    (hempty : B ∅ ≤ A ∅) (p : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (cechPullbackComplexMap f U φ) p) := by
  have hA' {m : ℕ} (x : Fin (m + 1) → Fin k) (t : T) :
      t ∈ Set.range (Φ x) ↔ t ∈ A (Finset.univ.image x) := by
    rw [hA x, SetLike.mem_coe]
  have hB' {m : ℕ} (x : Fin (m + 1) → Fin k) (t : T) :
      t ∈ Set.range (Ψ x) ↔ t ∈ B (Finset.univ.image x) := by
    rw [hB x, SetLike.mem_coe]
  cases p with
  | zero =>
    refine bijective_homologyMap_cechPullbackComplexMap_zero_of_embedding f U φ Φ Ψ hΦ hΨ hΦinj
      hΨinj hφ fun c hc hdc x ↦ ?_
    rw [hA']
    exact mem_of_cechDConst_zero_of_projectors A B hAmono hBmono hπA hπB hidem hcomm hπfix hneg
      hempty c (fun x ↦ (hB' x _).mp (hc x)) hdc x
  | succ p =>
    refine bijective_homologyMap_cechPullbackComplexMap_succ_of_embedding f U φ Φ Ψ hΦ hΨ hΦinj
      hΨinj hφ p (fun c hc hdc ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · obtain ⟨a, ha, b, hb, hcab⟩ := exists_cechDConst_add_of_projectors A B hBmono hπB hidem
        hcomm hπfix hneg c (fun x ↦ (hB' x _).mp (hc x)) hdc
      exact ⟨a, fun x ↦ (hA' x _).mpr (ha x), b, fun y ↦ (hB' y _).mpr (hb y), hcab⟩
    · obtain ⟨a', ha', hda'⟩ := exists_cechDConst_eq_of_projectors A B hAmono hBmono hπA hπB
        hidem hcomm hπfix hneg a (fun x ↦ (hA' x _).mp (ha x)) b (fun y ↦ (hB' y _).mp (hb y))
        hab
      exact ⟨a', fun y ↦ (hA' y _).mpr (ha' y), hda'⟩

end Transfer

end TopCat.Presheaf
