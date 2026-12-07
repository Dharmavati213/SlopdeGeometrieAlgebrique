/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Torsors under a diagonalizable group, as graded algebras

Let `R` be a commutative ring, `ι` a commutative group (written additively) and `A = ⨁ Aₘ` a
commutative `R`-algebra graded by `ι`. The spectrum of `A` is an affine scheme over `Spec R` with an
action of the diagonalizable group `D(ι)`. We study when it is a torsor.

* `GradedTorsor.IsUnitGraded`: the condition `1 ∈ Aₘ A₋ₘ` for all `m`, together with `R ≃ A₀`.
* `GradedTorsor.IsUnitGraded.mulEquiv`, `IsUnitGraded.invertible`: then the modules `Aₘ` are
  invertible, and the products `Aₘ ⊗ Aₙ → Aₘ₊ₙ` are isomorphisms.
* `GradedTorsor.isUnitGraded_iff`: these two properties characterize the condition
  (SGA 3 VIII 4.6).
* `GradedTorsor.torsorMap`: the map `A ⊗ A → A ⊗ R[ι]`, `x ⊗ y ↦ ∑ₙ x yₙ ⊗ n`. It is the map on
  functions of `P × G → P × P`, `(x, g) ↦ (x, x g)`, for `P = Spec A`.
* `GradedTorsor.isUnitGraded_iff_torsor`: the condition holds iff `A` is faithfully flat over `R`
  and `torsorMap` is bijective (SGA 3 VIII 4.1, over an affine base).

## References

* SGA 3, Exposé VIII, §4.
-/

open TensorProduct DirectSum

namespace GradedTorsor

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι] [AddCommGroup ι]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- The grading is such that `R → A₀` is bijective and `1 ∈ Aₘ A₋ₘ` for every `m`. -/
structure IsUnitGraded : Prop where
  algebraMap_injective : Function.Injective (algebraMap R A)
  exists_algebraMap_eq {z : A} (hz : z ∈ 𝒜 0) : ∃ r : R, algebraMap R A r = z
  one_mem (m : ι) : (1 : A) ∈ 𝒜 m * 𝒜 (-m)

/-- The product `Aₘ ⊗ Aₙ → Aₘ₊ₙ`. -/
noncomputable def mulMap (m n : ι) : 𝒜 m ⊗[R] 𝒜 n →ₗ[R] 𝒜 (m + n) :=
  TensorProduct.lift
    { toFun x :=
        { toFun y := ⟨(x : A) * y, SetLike.mul_mem_graded x.2 y.2⟩
          map_add' _ _ := Subtype.ext (mul_add _ _ _)
          map_smul' r _ := Subtype.ext (mul_smul_comm r _ _) }
      map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (add_mul _ _ _)
      map_smul' r _ := LinearMap.ext fun _ ↦ Subtype.ext (smul_mul_assoc r _ _) }

@[simp]
lemma coe_mulMap_tmul {m n : ι} (x : 𝒜 m) (y : 𝒜 n) : (mulMap 𝒜 m n (x ⊗ₜ y) : A) = x * y := rfl

variable {𝒜}

lemma mem_mul_iff_exists {N P : Submodule R A} {z : A} (hz : z ∈ N * P) :
    ∃ (s : Finset ℕ) (f : ℕ → N) (g : ℕ → P), ∑ i ∈ s, (f i : A) * g i = z := by
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem n hn p hp => exact ⟨{0}, fun _ ↦ ⟨n, hn⟩, fun _ ↦ ⟨p, hp⟩, by simp⟩
  | add x _ y _ hx hy =>
    obtain ⟨s, f, g, rfl⟩ := hx
    obtain ⟨s', f', g', rfl⟩ := hy
    obtain ⟨k, hk⟩ : ∃ k, ∀ i ∈ s, i < k := ⟨s.sup id + 1, fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    refine ⟨s ∪ s'.map (addLeftEmbedding k), fun i ↦ if i < k then f i else f' (i - k),
      fun i ↦ if i < k then g i else g' (i - k), ?_⟩
    rw [Finset.sum_union, Finset.sum_map]
    · congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hk i hi]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi'
      have := hk _ hi
      simp at this

namespace IsUnitGraded

variable (h : IsUnitGraded 𝒜)

include h

omit [DecidableEq ι] [GradedAlgebra 𝒜] in
/-- The elements `fᵢ ∈ Aₘ` and `gᵢ ∈ A₋ₘ` with `∑ fᵢ gᵢ = 1`. -/
lemma exists_sum_eq_one (m : ι) : ∃ (s : Finset ℕ) (f : ℕ → 𝒜 m) (g : ℕ → 𝒜 (-m)),
    ∑ i ∈ s, (f i : A) * g i = 1 := mem_mul_iff_exists (h.one_mem m)

/-- The products `Aₘ ⊗ Aₙ → Aₘ₊ₙ` are bijective (SGA 3 VIII 4.6). -/
theorem bijective_mulMap (m n : ι) : Function.Bijective (mulMap 𝒜 m n) := by
  obtain ⟨s, f, g, hfg⟩ := h.exists_sum_eq_one m
  have hmem (i : ℕ) (x : 𝒜 (m + n)) : (g i : A) * x ∈ 𝒜 n := by
    have := SetLike.mul_mem_graded (g i).2 x.2
    rwa [neg_add_cancel_left] at this
  let ψ : 𝒜 (m + n) → 𝒜 m ⊗[R] 𝒜 n := fun x ↦ ∑ i ∈ s, f i ⊗ₜ ⟨g i * x, hmem i x⟩
  have h₁ : ∀ x, mulMap 𝒜 m n (ψ x) = x := by
    intro x
    refine Subtype.ext ?_
    simp only [ψ, map_sum, AddSubmonoidClass.coe_finsetSum, coe_mulMap_tmul]
    conv_rhs => rw [← one_mul (x : A), ← hfg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  have hψ (x y : 𝒜 (m + n)) : ψ (x + y) = ψ x + ψ y := by
    simp only [ψ, ← Finset.sum_add_distrib, ← tmul_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact Subtype.ext (mul_add _ _ _)
  have h₂ : ∀ t, ψ (mulMap 𝒜 m n t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      have := hψ 0 0
      rw [add_zero] at this
      exact left_eq_add.mp this
    | add x y hx hy => rw [map_add, hψ, hx, hy]
    | tmul x y =>
      have hr (i : ℕ) : ∃ r : R, algebraMap R A r = g i * x := by
        refine h.exists_algebraMap_eq ?_
        have := SetLike.mul_mem_graded (g i).2 x.2
        rwa [neg_add_cancel] at this
      choose r hr using hr
      have e (i : ℕ) : f i ⊗ₜ[R] (⟨(g i : A) * mulMap 𝒜 m n (x ⊗ₜ y), hmem i _⟩ : 𝒜 n) =
          (r i • f i) ⊗ₜ[R] y := by
        rw [smul_tmul]
        congr 1
        refine Subtype.ext ?_
        change (g i : A) * (x * y) = r i • (y : A)
        rw [Algebra.smul_def, hr, mul_assoc]
      simp only [ψ, e]
      rw [← sum_tmul]
      congr 1
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      conv_rhs => rw [← one_mul (x : A), ← hfg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change r i • (f i : A) = _
      rw [Algebra.smul_def, hr]
      ring
  exact ⟨fun x y hxy ↦ by rw [← h₂ x, hxy, h₂], fun x ↦ ⟨ψ x, h₁ x⟩⟩

/-- `R` is isomorphic to `A₀`. -/
noncomputable def equivZero : R ≃ₗ[R] 𝒜 0 :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap R A).codRestrict (𝒜 0) fun r ↦ SetLike.algebraMap_mem_graded 𝒜 r)
    ⟨fun _ _ hxy ↦ h.algebraMap_injective congr(($hxy : A)), fun z ↦ by
      obtain ⟨r, hr⟩ := h.exists_algebraMap_eq z.2
      exact ⟨r, Subtype.ext hr⟩⟩

/-- The modules `Aₘ` are invertible (SGA 3 VIII 4.6). -/
theorem invertible (m : ι) : Module.Invertible R (𝒜 m) :=
  Module.Invertible.left (N := 𝒜 (-m))
    (((LinearEquiv.ofBijective _ (h.bijective_mulMap m (-m))).trans
      (LinearEquiv.ofEq _ _ (by rw [add_neg_cancel]))).trans h.equivZero.symm)

/-- `A` is flat over `R`. -/
theorem flat : Module.Flat R A := by
  have (m : ι) : Module.Invertible R (𝒜 m) := h.invertible m
  have : Module.Flat R (⨁ m, 𝒜 m) := inferInstance
  exact Module.Flat.of_linearEquiv (DirectSum.decomposeLinearEquiv 𝒜)

/-- `A` is faithfully flat over `R`. -/
theorem faithfullyFlat : Module.FaithfullyFlat R A := by
  have := h.flat
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R A).mpr ⟨this, fun I hI hIA ↦ hI ?_⟩
  -- the component of degree `0`, as a linear map to `R`
  let π : A →ₗ[R] R := h.equivZero.symm.toLinearMap ∘ₗ
    ((GradedAlgebra.proj 𝒜 0).codRestrict (𝒜 0) fun x ↦ SetLike.coe_mem _)
  have hπ : π 1 = 1 := by
    refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
    change GradedAlgebra.proj 𝒜 0 1 = algebraMap R A 1
    rw [GradedAlgebra.proj_apply]
    exact (DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem).trans (map_one _).symm
  rw [Ideal.eq_top_iff_one, ← hπ]
  have hx : ∀ x ∈ I • (⊤ : Submodule R A), π x ∈ I := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun r hr a _ ↦ ?_) fun x y hx hy ↦ ?_
    · rw [map_smul, smul_eq_mul]
      exact I.mul_mem_right _ hr
    · rw [map_add]
      exact add_mem hx hy
  exact hx 1 (by rw [hIA]; exact Submodule.mem_top)

end IsUnitGraded

/-- The condition of SGA 3 VIII 4.6 is equivalent to the conditions of SGA 3 VIII 4.1: the modules
`Aₘ` are invertible and the products `Aₘ ⊗ Aₙ → Aₘ₊ₙ` are isomorphisms. -/
theorem isUnitGraded_iff : IsUnitGraded 𝒜 ↔
    (∀ m, Module.Invertible R (𝒜 m)) ∧ ∀ m n, Function.Bijective (mulMap 𝒜 m n) := by
  refine ⟨fun h ↦ ⟨h.invertible, h.bijective_mulMap⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have := h₁ 0
  have hinj : Function.Injective (algebraMap R A) := by
    refine (injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_
    refine FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := 𝒜 0) fun z ↦ Subtype.ext ?_
    change r • (z : A) = (0 : R) • (z : A)
    rw [Algebra.smul_def, hr, zero_mul, zero_smul]
  refine ⟨hinj, fun {z} hz ↦ ?_, fun m ↦ ?_⟩
  · -- multiplication by `z` on `A₀` is the multiplication by an element of `R`
    let μ : Module.End R (𝒜 0) :=
      { toFun y := ⟨z * y, by simpa using SetLike.mul_mem_graded hz y.2⟩
        map_add' _ _ := Subtype.ext (mul_add _ _ _)
        map_smul' r _ := Subtype.ext (mul_smul_comm r _ _) }
    obtain ⟨r, hr⟩ := (Module.Invertible.toModuleEnd_bijective R (𝒜 0)).2 μ
    refine ⟨r, ?_⟩
    have e := congr((($hr) (⟨1, SetLike.GradedOne.one_mem⟩ : 𝒜 0) : A))
    change r • (1 : A) = z * 1 at e
    rw [mul_one] at e
    rw [← e, Algebra.smul_def, mul_one]
  · obtain ⟨t, ht⟩ := (h₂ m (-m)).2 ⟨1, by rw [add_neg_cancel]; exact SetLike.GradedOne.one_mem⟩
    have e : (1 : A) = mulMap 𝒜 m (-m) t := by rw [ht]
    rw [e]
    clear e ht
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => exact Submodule.mul_mem_mul x.2 y.2

section TorsorMap

variable (𝒜)

open scoped Classical in
/-- The coaction `A → A ⊗ R[ι]`, `y ↦ ∑ₙ yₙ ⊗ n`, with its values written as finitely supported
families of elements of `A`. -/
noncomputable def components : A →ₗ[R] ι →₀ A where
  toFun y := Finsupp.onFinset (DFinsupp.support (decompose 𝒜 y)) (fun n ↦ (decompose 𝒜 y n : A))
    fun n hn ↦ DFinsupp.mem_support_iff.mpr fun h0 ↦ hn (by rw [h0]; rfl)
  map_add' y y' := Finsupp.ext fun n ↦ by
    change (decompose 𝒜 (y + y') n : A) = decompose 𝒜 y n + decompose 𝒜 y' n
    rw [decompose_add]
    rfl
  map_smul' r y := Finsupp.ext fun n ↦ by
    change (decompose 𝒜 (r • y) n : A) = r • (decompose 𝒜 y n : A)
    rw [decompose_smul]
    rfl

lemma components_apply (y : A) (n : ι) : components 𝒜 y n = decompose 𝒜 y n := rfl

variable {𝒜} in
lemma components_of_mem {y : A} {n : ι} (hy : y ∈ 𝒜 n) : components 𝒜 y = Finsupp.single n y := by
  ext k
  rw [components_apply, Finsupp.single_apply]
  split_ifs with hk
  · subst hk
    exact decompose_of_mem_same 𝒜 hy
  · exact decompose_of_mem_ne 𝒜 hy hk

/-- The map `A ⊗ A → A ⊗ R[ι]`, `x ⊗ y ↦ ∑ₙ x yₙ ⊗ n`, with values in the finitely supported
families of elements of `A` (which are the elements of `A ⊗ R[ι]`). -/
noncomputable def torsorMap : A ⊗[R] A →ₗ[R] ι →₀ A :=
  TensorProduct.lift
    { toFun x :=
        { toFun y := x • components 𝒜 y
          map_add' y y' := by rw [map_add, smul_add]
          map_smul' r y := by rw [map_smul, smul_comm, RingHom.id_apply] }
      map_add' x x' := LinearMap.ext fun y ↦ add_smul x x' (components 𝒜 y)
      map_smul' r x := LinearMap.ext fun y ↦ smul_assoc r x (components 𝒜 y) }

lemma torsorMap_tmul (x y : A) : torsorMap 𝒜 (x ⊗ₜ y) = x • components 𝒜 y := rfl

variable {𝒜}

lemma torsorMap_tmul_of_mem (x : A) {y : A} {n : ι} (hy : y ∈ 𝒜 n) :
    torsorMap 𝒜 (x ⊗ₜ y) = Finsupp.single n (x * y) := by
  rw [torsorMap_tmul, components_of_mem hy, Finsupp.smul_single, smul_eq_mul]

/-- If the condition of SGA 3 VIII 4.6 holds, the map `A ⊗ A → A ⊗ R[ι]` is bijective. -/
theorem IsUnitGraded.bijective_torsorMap (h : IsUnitGraded 𝒜) :
    Function.Bijective (torsorMap 𝒜) := by
  classical
  choose s f g hfg using fun n ↦ h.exists_sum_eq_one (-n)
  have hg (n : ι) (i : ℕ) : (g n i : A) ∈ 𝒜 n := by simpa using (g n i).2
  -- the inverse map
  let ψ : (ι →₀ A) →+ A ⊗[R] A := Finsupp.liftAddHom fun n ↦
    { toFun a := ∑ i ∈ s n, (a * f n i) ⊗ₜ[R] (g n i : A)
      map_zero' := by simp
      map_add' a b := by simp only [add_mul, add_tmul, Finset.sum_add_distrib] }
  have hψ (n : ι) (a : A) : ψ (Finsupp.single n a) = ∑ i ∈ s n, (a * f n i) ⊗ₜ[R] (g n i : A) := by
    simp [ψ]
  have h₁ (t : ι →₀ A) : torsorMap 𝒜 (ψ t) = t := by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single n a =>
      rw [hψ, map_sum]
      simp only [torsorMap_tmul_of_mem _ (hg n _), mul_assoc]
      rw [← Finsupp.single_finsetSum, ← Finset.mul_sum, hfg, mul_one]
  have h₂ (t : A ⊗[R] A) : ψ (torsorMap 𝒜 t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      induction y using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [tmul_zero, map_zero, map_zero]
      | add y z hy hz => rw [tmul_add, map_add, map_add, hy, hz]
      | @homogeneous n y =>
        rw [torsorMap_tmul_of_mem x y.2, hψ]
        have hr (i : ℕ) : ∃ r : R, algebraMap R A r = y * f n i := by
          refine h.exists_algebraMap_eq ?_
          have := SetLike.mul_mem_graded y.2 (f n i).2
          rwa [add_neg_cancel] at this
        choose r hr using hr
        have e (i : ℕ) : (x * y * f n i) ⊗ₜ[R] (g n i : A) =
            x ⊗ₜ[R] ((y : A) * ((f n i : A) * (g n i : A))) := by
          rw [mul_assoc, ← hr, mul_comm, ← Algebra.smul_def, smul_tmul, Algebra.smul_def, hr,
            mul_assoc]
        simp only [e]
        rw [← tmul_sum, ← Finset.mul_sum, hfg, mul_one]
  exact ⟨fun x y hxy ↦ by rw [← h₂ x, hxy, h₂], fun t ↦ ⟨ψ t, h₁ t⟩⟩

/-- If `A` is faithfully flat over `R` and the map `A ⊗ A → A ⊗ R[ι]` is bijective, then `R → A₀` is
bijective and `1 ∈ Aₘ A₋ₘ` for every `m` (SGA 3 VIII 4.1, 4.2). -/
theorem isUnitGraded_of_torsor [Module.FaithfullyFlat R A]
    (h : Function.Bijective (torsorMap 𝒜)) : IsUnitGraded 𝒜 := by
  refine ⟨FaithfulSMul.algebraMap_injective R A, fun {z} hz ↦ ?_, fun m ↦ ?_⟩
  · -- `z ⊗ 1 = 1 ⊗ z`, and faithfully flat descent
    have e : z ⊗ₜ[R] (1 : A) = (1 : A) ⊗ₜ[R] z := by
      refine h.1 ?_
      rw [torsorMap_tmul_of_mem z (SetLike.GradedOne.one_mem (A := 𝒜)), torsorMap_tmul_of_mem 1 hz,
        mul_one, one_mul]
    let q : A →ₗ[R] A ⧸ LinearMap.range (Algebra.linearMap R A) := Submodule.mkQ _
    have hq1 : q 1 = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨1, map_one (algebraMap R A)⟩
    have e' : (1 : A) ⊗ₜ[R] q z = 0 := by
      have := congrArg (q.lTensor A) e
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hq1, tmul_zero] at this
      exact this.symm
    have hz0 : q z = 0 := by
      refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := A) _ ?_
      rw [TensorProduct.mk_apply, e', TensorProduct.mk_apply, tmul_zero]
    obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz0
    exact ⟨r, hr⟩
  · obtain ⟨t, ht⟩ := h.2 (Finsupp.single (-m) 1)
    -- the part of degree `0` of the component of index `-m` of `torsorMap t` is in `Aₘ A₋ₘ`
    have key : ∀ t : A ⊗[R] A,
        (decompose 𝒜 (torsorMap 𝒜 t (-m)) 0 : A) ∈ 𝒜 m * 𝒜 (-m) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, Finsupp.zero_apply, decompose_zero]
        exact zero_mem _
      | add x y hx hy =>
        rw [map_add, Finsupp.add_apply, decompose_add, DirectSum.add_apply]
        exact add_mem hx hy
      | tmul x y =>
        rw [torsorMap_tmul, Finsupp.smul_apply, smul_eq_mul, components_apply]
        have e := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (a := x) (i := m)
          (decompose 𝒜 y (-m)).2
        rw [add_neg_cancel] at e
        rw [e]
        exact Submodule.mul_mem_mul (SetLike.coe_mem _) (SetLike.coe_mem _)
    have := key t
    rw [ht, Finsupp.single_eq_same,
      decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))] at this
    exact this

/-- The graded algebra `A` satisfies the condition of SGA 3 VIII 4.6 iff it is faithfully flat over
`R` and the map `A ⊗ A → A ⊗ R[ι]` is bijective. In other words the spectrum of `A`, with its action
of the diagonalizable group `D(ι)`, is a torsor over `Spec R` iff the modules `Aₘ` are invertible
and the products `Aₘ ⊗ Aₙ → Aₘ₊ₙ` are isomorphisms (SGA 3 VIII 4.1, over an affine base). -/
theorem isUnitGraded_iff_torsor : IsUnitGraded 𝒜 ↔
    Module.FaithfullyFlat R A ∧ Function.Bijective (torsorMap 𝒜) :=
  ⟨fun h ↦ ⟨h.faithfullyFlat, h.bijective_torsorMap⟩, fun ⟨_, h⟩ ↦ isUnitGraded_of_torsor h⟩

end TorsorMap

end GradedTorsor
