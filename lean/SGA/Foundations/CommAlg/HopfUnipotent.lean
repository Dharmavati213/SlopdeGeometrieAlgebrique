/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfFlat
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Flat.Basic

/-!
# Unipotent Hopf algebras over a field

Let `k` be a field and `C` a bialgebra over `k` (the functions on a group `G`).

* `HopfUnipotent.IsCounipotent k C`: every subspace `W ≠ 0` of `C` with `Δ(W) ⊆ W ⊗ C` contains `1`. (`W` is a representation of `G`, and the constants are the
  invariant functions.)
* `exists_invariant`: then every finite dimensional representation `V ≠ 0` has an invariant vector `≠ 0`.
* `exists_flag`: every finite dimensional representation has a basis such that the matrix of the representation is unitriangular.
* `isCounipotent_of_primitive`: let `a` be an element with `Δ(a) = a ⊗ 1 + 1 ⊗ a` (a homomorphism from `G` to the additive group). Suppose that the functions on `G`
  which are invariant under the kernel of `a` are the polynomials in `a`. If the kernel has the property, so does `G`.
* `IsCounipotent.of_injective`: sub-bialgebras (quotient groups). `IsCounipotent.eq_one_of_isGroupLikeElem`: `G` has no characters.
-/

open TensorProduct Coalgebra

namespace HopfUnipotent

section Tensor

variable {k : Type*} [Field k] {V W C : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C]

/-- The elements of `U ⊗ C`, for a subspace `U` of `V`. -/
def tensorSub (U : Submodule k V) (C : Type*) [AddCommGroup C] [Module k C] : Submodule k (V ⊗[k] C) := LinearMap.range (U.subtype.rTensor C)

lemma tmul_mem_tensorSub {U : Submodule k V} {u : V} (hu : u ∈ U) (c : C) : u ⊗ₜ[k] c ∈ tensorSub U C := ⟨⟨u, hu⟩ ⊗ₜ c, LinearMap.rTensor_tmul _ _ _ _⟩

/-- A linear form on the second factor maps `U ⊗ C` to `U`. -/
lemma rid_lTensor_mem {U : Submodule k V} {x : V ⊗[k] C} (hx : x ∈ tensorSub U C) (l : C →ₗ[k] k) : TensorProduct.rid k V (l.lTensor V x) ∈ U := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact zero_mem U
  | add y z hy hz =>
    rw [map_add, map_add, map_add]
    exact add_mem hy hz
  | tmul u c =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact U.smul_mem _ u.2

/-- An element of `V ⊗ C` is in `U ⊗ C` if all linear forms on `C` map it to `U`. -/
lemma mem_tensorSub_of_forall {U : Submodule k V} {x : V ⊗[k] C} (h : ∀ l : C →ₗ[k] k, TensorProduct.rid k V (l.lTensor V x) ∈ U) : x ∈ tensorSub U C := by
  classical
  let b := Module.Basis.ofVectorSpace k C
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right b x
  have h1 (i) : c i ∈ U := by
    have h2 := h (b.coord i)
    rw [← hc, map_finsuppSum, map_finsuppSum, Finsupp.sum] at h2
    have h3 : ∑ j ∈ c.support, TensorProduct.rid k V ((b.coord i).lTensor V (c j ⊗ₜ[k] b j)) = c i := by
      have h4 (j) : TensorProduct.rid k V ((b.coord i).lTensor V (c j ⊗ₜ[k] b j)) = if j = i then c j else 0 := by
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
      simp only [h4]
      rw [Finset.sum_ite_eq']
      split_ifs with h5
      · rfl
      · exact (Finsupp.notMem_support_iff.mp h5).symm
    rwa [h3] at h2
  rw [← hc]
  exact sum_mem fun i _ ↦ tmul_mem_tensorSub (h1 i) _

/-- The kernel of `f ⊗ C` is `ker f ⊗ C`. -/
lemma mem_tensorSub_ker {f : V →ₗ[k] W} {x : V ⊗[k] C} (hx : f.rTensor C x = 0) : x ∈ tensorSub (LinearMap.ker f) C := by
  have h : Function.Exact (LinearMap.ker f).subtype f := fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩
  exact (Module.Flat.rTensor_exact C h x).mp hx

end Tensor

variable {k : Type*} [Field k]

/-- Every nonzero subspace `W` with `Δ(W) ⊆ W ⊗ C` contains `1`. For the functions `C` on a group scheme: the group is unipotent (XVII 3.5). -/
def IsCounipotent (k C : Type*) [Field k] [CommRing C] [Bialgebra k C] : Prop :=
  ∀ W : Submodule k C, W ≠ ⊥ → (∀ w ∈ W, comul (R := k) w ∈ tensorSub W C) → (1 : C) ∈ W

section Representations

variable {C : Type*} [CommRing C] [Bialgebra k C] {V : Type*} [AddCommGroup V] [Module k V]

/-- XVII 3.2: a nonzero finite dimensional representation `V` of a unipotent group has a nonzero invariant vector. The representation is given by a map
`ρ : V → V ⊗ C` (a comodule). -/
theorem exists_invariant [FiniteDimensional k V] [Nontrivial V] (hC : IsCounipotent k C) (ρ : V →ₗ[k] V ⊗[k] C)
    (hρ : ∀ v, TensorProduct.assoc k V C C (ρ.rTensor C (ρ v)) = (comul (R := k) (A := C)).lTensor V (ρ v))
    (hε : ∀ v, TensorProduct.rid k V ((counit (R := k) (A := C)).lTensor V (ρ v)) = v) : ∃ v : V, v ≠ 0 ∧ ρ v = v ⊗ₜ[k] 1 := by
  classical
  -- a smallest nonzero subrepresentation
  let P (n : ℕ) : Prop := ∃ U : Submodule k V, U ≠ ⊥ ∧ (∀ u ∈ U, ρ u ∈ tensorSub U C) ∧ Module.finrank k U = n
  have hP : ∃ n, P n := ⟨_, ⊤, top_ne_bot, fun u _ ↦ mem_tensorSub_of_forall fun _ ↦ trivial, rfl⟩
  obtain ⟨U, hU0, hUρ, hUn⟩ := Nat.find_spec hP
  obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  obtain ⟨l, hl⟩ : ∃ l : V →ₗ[k] k, l u₀ ≠ 0 := by
    by_contra! h
    exact hu₀0 ((Module.forall_dual_apply_eq_zero_iff k u₀).mp h)
  -- the map to the functions
  let F : V →ₗ[k] C := (TensorProduct.lid k C).toLinearMap ∘ₗ l.rTensor C ∘ₗ ρ
  have hF (v : V) : F v = TensorProduct.lid k C (l.rTensor C (ρ v)) := rfl
  have hFε (v : V) : counit (R := k) (F v) = l v := by
    have h1 (x : V ⊗[k] C) : counit (R := k) (TensorProduct.lid k C (l.rTensor C x)) = l (TensorProduct.rid k V ((counit (R := k) (A := C)).lTensor V x)) := by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
      | tmul v c => rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul, smul_eq_mul,
          mul_comm]
    rw [hF, h1, hε]
  have hFΔ (v : V) : comul (R := k) (F v) = F.rTensor C (ρ v) := by
    have h1 (x : V ⊗[k] C) : comul (R := k) (TensorProduct.lid k C (l.rTensor C x)) =
        TensorProduct.lid k (C ⊗[k] C) (l.rTensor (C ⊗[k] C) ((comul (R := k) (A := C)).lTensor V x)) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v c => rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    have h2 (x : V ⊗[k] C) : TensorProduct.lid k (C ⊗[k] C) (l.rTensor (C ⊗[k] C) (TensorProduct.assoc k V C C (ρ.rTensor C x))) = F.rTensor C x := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v c =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hF]
        generalize ρ v = z
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul w d => rw [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.smul_tmul']
    rw [hF, h1, ← hρ, h2]
  -- it is injective on `U`
  have hinj : ∀ u ∈ U, F u = 0 → u = 0 := by
    let K : Submodule k V := U ⊓ LinearMap.ker F
    have hKρ : ∀ v ∈ K, ρ v ∈ tensorSub K C := by
      rintro v ⟨hvU, hvF⟩
      have h1 : ρ v ∈ tensorSub (LinearMap.ker F) C := mem_tensorSub_ker (by rw [← hFΔ, show F v = 0 from hvF, map_zero])
      exact mem_tensorSub_of_forall fun m ↦ ⟨rid_lTensor_mem (hUρ v hvU) m, rid_lTensor_mem h1 m⟩
    have hKlt : Module.finrank k K < Module.finrank k U := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h ↦ hl ?_)
      have h1 : u₀ ∈ K := h ▸ hu₀
      rw [← hFε, show F u₀ = 0 from h1.2, map_zero]
    have hK0 : K = ⊥ := by
      by_contra hne
      exact Nat.find_min hP (hUn ▸ hKlt) ⟨K, hne, hKρ, rfl⟩
    intro u hu hFu
    have h1 : u ∈ K := ⟨hu, hFu⟩
    rwa [hK0, Submodule.mem_bot] at h1
  -- the image contains the constants
  let W : Submodule k C := U.map F
  have hW0 : W ≠ ⊥ := fun h ↦ hu₀0 (hinj u₀ hu₀ (by
    have h1 : F u₀ ∈ W := ⟨u₀, hu₀, rfl⟩
    rwa [h, Submodule.mem_bot] at h1))
  have hWΔ : ∀ w ∈ W, comul (R := k) w ∈ tensorSub W C := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hFΔ]
    obtain ⟨y, hy⟩ := hUρ u hu
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
    | tmul w c =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      exact tmul_mem_tensorSub (Submodule.mem_map_of_mem w.2) c
  obtain ⟨v, hvU, hv⟩ := hC W hW0 hWΔ
  refine ⟨v, fun h0 ↦ ?_, ?_⟩
  · have h1 := hFε v
    rw [hv, Bialgebra.counit_one, h0, map_zero] at h1
    exact one_ne_zero h1
  · -- `ρ v - v ⊗ 1` is in `U ⊗ C`, and is killed by `F ⊗ C`
    have h1 : ρ v - v ⊗ₜ[k] 1 ∈ tensorSub U C := sub_mem (hUρ v hvU) (tmul_mem_tensorSub hvU 1)
    have h2 : F.rTensor C (ρ v - v ⊗ₜ[k] 1) = 0 := by
      rw [map_sub, ← hFΔ, LinearMap.rTensor_tmul, hv, Bialgebra.comul_one]
      exact sub_self _
    have h3 : ρ v - v ⊗ₜ[k] 1 ∈ tensorSub (⊥ : Submodule k V) C := mem_tensorSub_of_forall fun m ↦ by
      refine (Submodule.mem_bot k).mpr (hinj _ (rid_lTensor_mem h1 m) ?_)
      have h4 := rid_lTensor_mem (mem_tensorSub_ker h2) m
      exact h4
    obtain ⟨y, hy⟩ := h3
    have h4 : (⊥ : Submodule k V).subtype.rTensor C y = 0 := by
      have h5 : (⊥ : Submodule k V).subtype = 0 := LinearMap.ext fun x ↦ (Submodule.mem_bot k).mp x.2
      rw [h5, LinearMap.rTensor_zero, LinearMap.zero_apply]
    rw [h4] at hy
    exact sub_eq_zero.mp hy.symm

/-- XVII 3.4: a finite dimensional representation of a unipotent group has a basis `b` such that `ρ(b_j) - b_j ⊗ 1` is in `V_j ⊗ C`, where `V_j` is generated by the `b_i`
with `i < j`. So the matrix of the representation is unitriangular. -/
theorem exists_flag {k : Type*} [Field k] {C : Type*} [CommRing C] [Bialgebra k C] (hC : IsCounipotent k C) (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : V →ₗ[k] V ⊗[k] C)
    (_ : ∀ v, TensorProduct.assoc k V C C (ρ.rTensor C (ρ v)) = (comul (R := k) (A := C)).lTensor V (ρ v))
    (_ : ∀ v, TensorProduct.rid k V ((counit (R := k) (A := C)).lTensor V (ρ v)) = v) (_ : Module.finrank k V = n),
    ∃ b : Module.Basis (Fin n) k V, ∀ j, ρ (b j) - b j ⊗ₜ[k] 1 ∈ tensorSub (Submodule.span k (b '' {i | i < j})) C := by
  induction n with
  | zero =>
    intro V _ _ _ ρ _ _ hn
    exact ⟨Module.finBasisOfFinrankEq k V hn, fun j ↦ j.elim0⟩
  | succ n ih =>
    intro V _ _ _ ρ hρ hε hn
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨v, hv0, hv⟩ := exists_invariant hC ρ hρ hε
    let U : Submodule k V := Submodule.span k {v}
    have hU : Module.finrank k U = 1 := finrank_span_singleton hv0
    -- the representation on `V / U`
    let ρ' : (V ⧸ U) →ₗ[k] (V ⧸ U) ⊗[k] C := U.liftQ (U.mkQ.rTensor C ∘ₗ ρ) (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply, hv, LinearMap.rTensor_tmul]
      have h1 : U.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.mem_span_singleton_self v)
      rw [h1, TensorProduct.zero_tmul])
    have hρ' (w : V) : ρ' (U.mkQ w) = U.mkQ.rTensor C (ρ w) := rfl
    have hρ'c : ρ' ∘ₗ U.mkQ = U.mkQ.rTensor C ∘ₗ ρ := LinearMap.ext hρ'
    have h1 (w : V ⧸ U) : TensorProduct.assoc k (V ⧸ U) C C (ρ'.rTensor C (ρ' w)) = (comul (R := k) (A := C)).lTensor (V ⧸ U) (ρ' w) := by
      obtain ⟨w, rfl⟩ := U.mkQ_surjective w
      have h2 : TensorProduct.assoc k (V ⧸ U) C C ((U.mkQ.rTensor C ∘ₗ ρ).rTensor C (ρ w)) =
          U.mkQ.rTensor (C ⊗[k] C) (TensorProduct.assoc k V C C (ρ.rTensor C (ρ w))) := by
        generalize ρ w = x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul u c =>
          rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, show (U.mkQ.rTensor C ∘ₗ ρ) u = U.mkQ.rTensor C (ρ u) from rfl]
          generalize ρ u = y
          induction y using TensorProduct.induction_on with
          | zero => simp only [map_zero, TensorProduct.zero_tmul]
          | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
          | tmul u c' => rw [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul]
      have h3 : ρ'.rTensor C (U.mkQ.rTensor C (ρ w)) = (ρ' ∘ₗ U.mkQ).rTensor C (ρ w) := by rw [LinearMap.rTensor_comp, LinearMap.comp_apply]
      have h4 : U.mkQ.rTensor (C ⊗[k] C) ∘ₗ (comul (R := k) (A := C)).lTensor V = (comul (R := k) (A := C)).lTensor (V ⧸ U) ∘ₗ U.mkQ.rTensor C := by
        rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
      rw [hρ', h3, hρ'c, h2, hρ]
      exact LinearMap.congr_fun h4 (ρ w)
    have h2 (w : V ⧸ U) : TensorProduct.rid k (V ⧸ U) ((counit (R := k) (A := C)).lTensor (V ⧸ U) (ρ' w)) = w := by
      obtain ⟨w, rfl⟩ := U.mkQ_surjective w
      have h3 : TensorProduct.rid k (V ⧸ U) ((counit (R := k) (A := C)).lTensor (V ⧸ U) (U.mkQ.rTensor C (ρ w))) =
          U.mkQ (TensorProduct.rid k V ((counit (R := k) (A := C)).lTensor V (ρ w))) := by
        generalize ρ w = x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul u c => rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
      rw [hρ', h3, hε]
    have hdim : Module.finrank k (V ⧸ U) = n := by
      have h3 := Submodule.finrank_quotient_add_finrank U
      omega
    obtain ⟨b', hb'⟩ := ih ρ' h1 h2 hdim
    choose e he using fun i ↦ U.mkQ_surjective (b' i)
    let c : Fin (n + 1) → V := Fin.cons v e
    have hc0 : c 0 = v := rfl
    have hcs (i : Fin n) : c i.succ = e i := rfl
    have hli : LinearIndependent k c := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_succ] at hg
      have h3 : ∑ i : Fin n, g i.succ • b' i = 0 := by
        have h4 := congrArg U.mkQ hg
        rw [map_add, map_smul, map_sum, map_zero, hc0, show U.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.mem_span_singleton_self v), smul_zero,
          zero_add] at h4
        rw [← h4]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hcs, he]
      have h5 (i : Fin n) : g i.succ = 0 := Fintype.linearIndependent_iff.mp b'.linearIndependent _ h3 i
      have h6 : g 0 = 0 := by
        rw [Finset.sum_eq_zero fun i _ ↦ by rw [h5, zero_smul], add_zero, hc0] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv0
      exact Fin.cases h6 h5
    let b : Module.Basis (Fin (n + 1)) k V := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hn])
    have hb (i) : b i = c i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
    refine ⟨b, fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero =>
      rw [hb, hc0, hv, sub_self]
      exact zero_mem _
    | succ j =>
      refine mem_tensorSub_of_forall fun l ↦ ?_
      let S : Submodule k V := Submodule.span k (b '' {i | i < j.succ})
      have h3 : U.mkQ (TensorProduct.rid k V (l.lTensor V (ρ (b j.succ) - b j.succ ⊗ₜ[k] 1))) ∈ Submodule.span k (b' '' {i | i < j}) := by
        have h4 (x : V ⊗[k] C) : U.mkQ (TensorProduct.rid k V (l.lTensor V x)) = TensorProduct.rid k (V ⧸ U) (l.lTensor (V ⧸ U) (U.mkQ.rTensor C x)) := by
          induction x using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul u c => rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
        rw [h4, map_sub, LinearMap.rTensor_tmul, ← hρ', hb, hcs, he]
        exact rid_lTensor_mem (hb' j) l
      have h5 : Submodule.span k (b' '' {i | i < j}) ≤ S.map U.mkQ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨b i.succ, Submodule.subset_span ⟨i.succ, Fin.succ_lt_succ_iff.mpr hi, rfl⟩, ?_⟩
        rw [hb, hcs, he]
      obtain ⟨y, hy, hyx⟩ := h5 h3
      have h6 : TensorProduct.rid k V (l.lTensor V (ρ (b j.succ) - b j.succ ⊗ₜ[k] 1)) - y ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change U.mkQ _ = 0
        rw [map_sub, hyx, sub_self]
      have h7 : U ≤ S := by
        refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
        have h8 : b 0 = v := (hb 0).trans hc0
        rw [← h8]
        exact Submodule.subset_span ⟨0, Fin.succ_pos j, rfl⟩
      have h8 := S.add_mem (h7 h6) hy
      rwa [sub_add_cancel] at h8

end Representations

section Primitive

variable {C : Type*} [CommRing C] [Bialgebra k C]

/-- A nonzero subspace of the functions which is stable under translations contains `1`, if it contains a nonzero polynomial in an element `a` with
`Δ(a) = a ⊗ 1 + 1 ⊗ a`. -/
lemma one_mem_of_polynomial {a : C} (ha : comul (R := k) a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) (W : Submodule k C) (hW : ∀ w ∈ W, comul (R := k) w ∈ tensorSub W C) {v : C}
    (hv0 : v ≠ 0) (hvW : v ∈ W) (hv : v ∈ Algebra.adjoin k {a}) : (1 : C) ∈ W := by
  classical
  -- a polynomial of minimal degree
  have hex : ∃ n, ∃ q : Polynomial k, Polynomial.aeval a q = v ∧ q.natDegree = n := by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hv
    obtain ⟨q, hq⟩ := hv
    exact ⟨_, q, hq, rfl⟩
  obtain ⟨q, hqv, hqn⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hq0 : q ≠ 0 := fun h ↦ hv0 (by rw [← hqv, h, map_zero])
  -- the powers of `a` up to the degree are independent
  have hli : ∀ r : Polynomial k, r.natDegree ≤ n → Polynomial.aeval a r = 0 → r = 0 := by
    intro r hr hra
    by_contra hr0
    have hlead : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
    let q' : Polynomial k := q - Polynomial.C (q.leadingCoeff / r.leadingCoeff) * Polynomial.X ^ (n - r.natDegree) * r
    have hq'v : Polynomial.aeval a q' = v := by
      rw [map_sub, map_mul, hra, mul_zero, sub_zero, hqv]
    by_cases hdeg : q'.natDegree < n
    · exact Nat.find_min hex hdeg ⟨q', hq'v, rfl⟩
    · -- the leading terms cancel, so the degree is smaller
      have hc0 : q.leadingCoeff / r.leadingCoeff ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) hlead
      let t : Polynomial k := Polynomial.C (q.leadingCoeff / r.leadingCoeff) * Polynomial.X ^ (n - r.natDegree) * r
      have ht0 : Polynomial.C (q.leadingCoeff / r.leadingCoeff) * Polynomial.X ^ (n - r.natDegree) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) (pow_ne_zero _ Polynomial.X_ne_zero)
      have htd : t.natDegree = n := by
        rw [Polynomial.natDegree_mul ht0 hr0, Polynomial.natDegree_C_mul_X_pow _ _ hc0]
        omega
      have htl : t.leadingCoeff = q.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C_mul_X_pow, div_mul_cancel₀ _ hlead]
      have ht : t ≠ 0 := mul_ne_zero ht0 hr0
      have hlt : q'.degree < q.degree := Polynomial.degree_sub_lt_left (by
        rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree ht, htd, hqn]) hq0 htl.symm
      by_cases hq'0 : q' = 0
      · exact hv0 (by rw [← hq'v, hq'0, map_zero])
      · have h1 := (Polynomial.natDegree_lt_natDegree_iff hq'0).mpr hlt
        omega
  -- a linear form which is `1` on `a ^ n` and `0` on the smaller powers
  obtain ⟨l, hl⟩ : ∃ l : C →ₗ[k] k, ∀ i ≤ n, l (a ^ i) = if i = n then 1 else 0 := by
    have hind : LinearIndependent k fun i : Fin (n + 1) ↦ a ^ i.val := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      let r : Polynomial k := ∑ j : Fin (n + 1), Polynomial.C (g j) * Polynomial.X ^ j.val
      have hr : r = 0 := by
        refine hli r ?_ ?_
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)
        · change Polynomial.aeval a (∑ j : Fin (n + 1), Polynomial.C (g j) * Polynomial.X ^ j.val) = 0
          rw [map_sum, ← hg]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.smul_def]
      have h1 : r.coeff i.val = g i := by
        change (∑ j : Fin (n + 1), Polynomial.C (g j) * Polynomial.X ^ j.val).coeff i.val = g i
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro j _ hj
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h ↦ hj (Fin.ext h.symm)]
      rw [← h1, hr, Polynomial.coeff_zero]
    let b := Module.Basis.span hind
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (b.coord (Fin.last n))
    refine ⟨l, fun i hi ↦ ?_⟩
    have h1 := LinearMap.congr_fun hl (b ⟨i, Nat.lt_succ_of_le hi⟩)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.span_apply] at h1
    refine Eq.trans h1 ?_
    exact if_congr (by rw [Fin.ext_iff]; rfl) rfl rfl
  -- apply it to `Δ(v)`
  have h1 : TensorProduct.rid k C (l.lTensor C (comul (R := k) v)) = algebraMap k C (q.coeff n) := by
    have h2 : comul (R := k) v = ∑ i ∈ Finset.range (n + 1), q.coeff i • ∑ j ∈ Finset.range (i + 1), (i.choose j) • ((a ^ j) ⊗ₜ[k] (a ^ (i - j))) := by
      have h3 : v = ∑ i ∈ Finset.range (n + 1), q.coeff i • a ^ i := by
        rw [← hqv, Polynomial.aeval_eq_sum_range, hqn]
      have h4 (i : ℕ) : comul (R := k) (a ^ i) = ∑ j ∈ Finset.range (i + 1), (i.choose j) • ((a ^ j) ⊗ₜ[k] (a ^ (i - j))) := by
        have h5 : comul (R := k) (a ^ i) = (a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) ^ i := by
          rw [← ha]
          exact map_pow (Bialgebra.comulAlgHom k C) a i
        rw [h5, (Commute.all _ _).add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, nsmul_eq_mul,
          mul_comm]
      conv_lhs => rw [h3, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, h4]
    rw [h2, map_sum, map_sum, Finset.sum_eq_single n]
    · rw [map_smul, map_smul, map_sum, map_sum, Finset.sum_eq_single 0]
      · rw [map_nsmul, map_nsmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Nat.sub_zero, hl n le_rfl, ite_eq_left rfl, Nat.choose_zero_right, one_smul, one_smul,
          pow_zero, Algebra.algebraMap_eq_smul_one]
      · intro j hj hj0
        have hjn := Finset.mem_range.mp hj
        rw [map_nsmul, map_nsmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hl _ (Nat.sub_le _ _), ite_eq_right (by omega), zero_smul, smul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    · intro i hi hin
      have hi' := Finset.mem_range.mp hi
      rw [map_smul, map_smul, map_sum, map_sum, Finset.sum_eq_zero fun j hj ↦ ?_, smul_zero]
      have hj' := Finset.mem_range.mp hj
      rw [map_nsmul, map_nsmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hl _ (by omega), ite_eq_right (by omega), zero_smul, smul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  have h2 : algebraMap k C (q.coeff n) ∈ W := by
    rw [← h1]
    exact rid_lTensor_mem (hW v hvW) l
  have h3 : q.coeff n ≠ 0 := by
    rw [← hqn]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq0
  have h4 : (1 : C) = (q.coeff n)⁻¹ • algebraMap k C (q.coeff n) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ h3, one_smul]
  rw [h4]
  exact W.smul_mem _ h2

/-- A nonzero subspace which is stable under translations contains a nonzero finite dimensional one. -/
lemma exists_finite_sub (W : Submodule k C) (hW0 : W ≠ ⊥) (hW : ∀ w ∈ W, comul (R := k) w ∈ tensorSub W C) :
    ∃ V ≤ W, V ≠ ⊥ ∧ FiniteDimensional k V ∧ ∀ v ∈ V, comul (R := k) v ∈ tensorSub V C := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨E, hEfin, hwE, hE⟩ := Coalgebra.exists_finiteDimensional_subcoalgebra_mem (k := k) w
  refine ⟨E ⊓ W, inf_le_right, fun h ↦ hw0 ?_, inferInstance, fun v hv ↦ ?_⟩
  · have h1 : w ∈ E ⊓ W := ⟨hwE, hw⟩
    rwa [h, Submodule.mem_bot] at h1
  · refine mem_tensorSub_of_forall fun l ↦ ⟨?_, rid_lTensor_mem (hW v hv.2) l⟩
    obtain ⟨u, hu⟩ := hE v hv.1
    refine rid_lTensor_mem ⟨E.subtype.lTensor E u, ?_⟩ l
    rw [← hu, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

/-- Let `a` be an element with `Δ(a) = a ⊗ 1 + 1 ⊗ a` and `π : C → D` a surjective homomorphism of bialgebras with kernel `(a)`: so `D` is the algebra of functions on the
kernel of the homomorphism `a` to the additive group. Suppose that the functions which are invariant under this kernel are polynomials in `a`. If `D` is
counipotent, so is `C`. -/
theorem isCounipotent_of_primitive {D : Type*} [CommRing D] [Bialgebra k D] {a : C} (ha : comul (R := k) a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a) (π : C →ₐc[k] D)
    (hD : IsCounipotent k D)
    (hinv : ∀ c : C, Algebra.TensorProduct.map (AlgHom.id k C) (π : C →ₐ[k] D) (comul (R := k) c) = c ⊗ₜ[k] 1 → c ∈ Algebra.adjoin k {a}) :
    IsCounipotent k C := by
  intro W hW0 hW
  obtain ⟨V, hVW, hV0, hVfin, hV⟩ := exists_finite_sub W hW0 hW
  have hVnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV0
  -- the representation of the kernel on `V`
  have hex (v : V) : ∃ y : V ⊗[k] C, V.subtype.rTensor C y = comul (R := k) (v : C) := hV v v.2
  have hinj : Function.Injective (V.subtype.rTensor C) := Module.Flat.rTensor_preserves_injective_linearMap _ V.injective_subtype
  have hinj' : Function.Injective (V.subtype.rTensor (D ⊗[k] D)) := Module.Flat.rTensor_preserves_injective_linearMap _ V.injective_subtype
  let ρC : V →ₗ[k] V ⊗[k] C :=
    { toFun := fun v ↦ (hex v).choose
      map_add' := fun v w ↦ hinj (by rw [(hex (v + w)).choose_spec, map_add, (hex v).choose_spec, (hex w).choose_spec, Submodule.coe_add, map_add])
      map_smul' := fun c v ↦ hinj (by rw [(hex (c • v)).choose_spec, map_smul, (hex v).choose_spec, Submodule.coe_smul, map_smul, RingHom.id_apply]) }
  have hρC (v : V) : V.subtype.rTensor C (ρC v) = comul (R := k) (v : C) := (hex v).choose_spec
  let p : C →ₗ[k] D := (π : C →ₐ[k] D).toLinearMap
  let ρ : V →ₗ[k] V ⊗[k] D := p.lTensor V ∘ₗ ρC
  have hρ (v : V) : V.subtype.rTensor D (ρ v) = p.lTensor C (comul (R := k) (v : C)) := by
    rw [← hρC]
    have h1 : V.subtype.rTensor D ∘ₗ p.lTensor V = p.lTensor C ∘ₗ V.subtype.rTensor C := by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    exact LinearMap.congr_fun h1 (ρC v)
  have hcoassoc (v : V) : TensorProduct.assoc k V D D (ρ.rTensor D (ρ v)) = (comul (R := k) (A := D)).lTensor V (ρ v) := by
    -- checked in `C ⊗ D ⊗ D`
    refine hinj' ?_
    have h1 : V.subtype.rTensor (D ⊗[k] D) (TensorProduct.assoc k V D D (ρ.rTensor D (ρ v))) =
        TensorProduct.assoc k C D D ((V.subtype.rTensor D ∘ₗ ρ).rTensor D (ρ v)) := by
      generalize ρ v = x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul w d =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, show (V.subtype.rTensor D ∘ₗ ρ) w = V.subtype.rTensor D (ρ w) from rfl]
        generalize ρ w = x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul u d' => rw [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul]
    have h2 : V.subtype.rTensor D ∘ₗ ρ = p.lTensor C ∘ₗ (comul (R := k) (A := C)) ∘ₗ V.subtype := LinearMap.ext hρ
    have h3 : (p.lTensor C ∘ₗ (comul (R := k) (A := C)) ∘ₗ V.subtype).rTensor D (ρ v) =
        (p.lTensor C ∘ₗ (comul (R := k) (A := C))).rTensor D (p.lTensor C (comul (R := k) (v : C))) := by
      rw [← hρ, ← LinearMap.comp_assoc, LinearMap.rTensor_comp, LinearMap.comp_apply]
    have h4 : V.subtype.rTensor (D ⊗[k] D) ((comul (R := k) (A := D)).lTensor V (ρ v)) =
        (comul (R := k) (A := D)).lTensor C (p.lTensor C (comul (R := k) (v : C))) := by
      rw [← hρ]
      have h5 : V.subtype.rTensor (D ⊗[k] D) ∘ₗ (comul (R := k) (A := D)).lTensor V = (comul (R := k) (A := D)).lTensor C ∘ₗ V.subtype.rTensor D := by
        rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
      exact LinearMap.congr_fun h5 (ρ v)
    rw [h1, h2, h3, h4]
    -- both sides are the image of `Δ²(v)`
    have h5 (x : C ⊗[k] C) : TensorProduct.assoc k C D D ((p.lTensor C ∘ₗ (comul (R := k) (A := C))).rTensor D (p.lTensor C x)) =
        (TensorProduct.map p p).lTensor C (TensorProduct.assoc k C C C ((comul (R := k) (A := C)).rTensor C x)) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c c' =>
        rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize comul (R := k) c = y
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul d d' => rw [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    have h6 : (comul (R := k) (A := D)) ∘ₗ p = TensorProduct.map p p ∘ₗ (comul (R := k) (A := C)) := (CoalgHomClass.map_comp_comul π).symm
    have h7 : (comul (R := k) (A := D)).lTensor C ∘ₗ p.lTensor C = (TensorProduct.map p p).lTensor C ∘ₗ (comul (R := k) (A := C)).lTensor C := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, h6]
    rw [h5, Coalgebra.coassoc_apply]
    exact (LinearMap.congr_fun h7 _).symm
  have hcounit (v : V) : TensorProduct.rid k V ((counit (R := k) (A := D)).lTensor V (ρ v)) = v := by
    refine Subtype.ext ?_
    have h1 : ((TensorProduct.rid k V ((counit (R := k) (A := D)).lTensor V (ρ v)) : V) : C) =
        TensorProduct.rid k C ((counit (R := k) (A := D)).lTensor C (V.subtype.rTensor D (ρ v))) := by
      generalize ρ v = x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, ZeroMemClass.coe_zero]
      | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
      | tmul w d => rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]; rfl
    have h2 : (counit (R := k) (A := D)) ∘ₗ p = counit (R := k) (A := C) := CoalgHomClass.counit_comp π
    rw [h1, hρ, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h2, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  obtain ⟨v, hv0, hv⟩ := exists_invariant hD ρ hcoassoc hcounit
  refine one_mem_of_polynomial ha W hW (v := (v : C)) (fun h ↦ hv0 (Subtype.ext h)) (hVW v.2) (hinv v ?_)
  have h1 := congrArg (V.subtype.rTensor D) hv
  rw [hρ, LinearMap.rTensor_tmul] at h1
  exact h1

/-- The trivial group is unipotent. -/
lemma isCounipotent_of_trivial (h : ∀ c : C, c = algebraMap k C (counit (R := k) c)) : IsCounipotent k C := by
  intro W hW0 _
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have h1 : counit (R := k) w ≠ 0 := fun h0 ↦ hw0 (by rw [h w, h0, map_zero])
  have h2 : (1 : C) = (counit (R := k) w)⁻¹ • w := by
    conv_rhs => rw [h w, Algebra.algebraMap_eq_smul_one, smul_smul, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, inv_mul_cancel₀ h1, one_smul]
  rw [h2]
  exact W.smul_mem _ hw

/-- XVII 2.2 (iii): a quotient of a unipotent group is unipotent. Here the functions on the quotient are a sub-bialgebra. -/
theorem IsCounipotent.of_injective {B : Type*} [CommRing B] [Bialgebra k B] (hC : IsCounipotent k C) (f : B →ₐc[k] C) (hf : Function.Injective f) :
    IsCounipotent k B := by
  intro W hW0 hW
  let φ : B →ₗ[k] C := (f : B →ₐ[k] C).toLinearMap
  have h1 : (1 : C) ∈ W.map φ := by
    refine hC _ (fun h ↦ hW0 ?_) ?_
    · refine (Submodule.eq_bot_iff W).mpr fun w hw ↦ hf ?_
      have h3 : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
      rw [h, Submodule.mem_bot] at h3
      exact h3.trans (map_zero f).symm
    · rintro _ ⟨w, hw, rfl⟩
      have h2 : comul (R := k) (φ w) = TensorProduct.map φ φ (comul (R := k) w) := (CoalgHomClass.map_comp_comul_apply f w).symm
      rw [h2]
      obtain ⟨y, hy⟩ := hW w hw
      rw [← hy]
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
      | tmul u b =>
        rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
        exact tmul_mem_tensorSub (Submodule.mem_map_of_mem u.2) _
  obtain ⟨w, hw, hw1⟩ := h1
  have h2 : w = 1 := hf (hw1.trans (map_one f).symm)
  rwa [← h2]

/-- XVII 2.4 (ii): a unipotent group has no characters: every element `g` with `Δ(g) = g ⊗ g` and `ε(g) = 1` is `1`. -/
theorem IsCounipotent.eq_one_of_isGroupLikeElem (hC : IsCounipotent k C) {g : C} (hg : IsGroupLikeElem k g) : g = 1 := by
  have hg0 : g ≠ 0 := fun h ↦ by
    have h1 := hg.counit_eq_one
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have h1 : (1 : C) ∈ Submodule.span k {g} := by
    refine hC _ (fun h ↦ hg0 (Submodule.span_singleton_eq_bot.mp h)) fun w hw ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hg.comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (tmul_mem_tensorSub (Submodule.mem_span_singleton_self g) g)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  have h2 := congrArg (counit (R := k)) hc
  rw [map_smul, hg.counit_eq_one, Bialgebra.counit_one, smul_eq_mul, mul_one] at h2
  rw [h2, one_smul] at hc
  exact hc

end Primitive

end HopfUnipotent
