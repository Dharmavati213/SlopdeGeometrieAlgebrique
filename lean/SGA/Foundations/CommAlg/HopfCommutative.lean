/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import SGA.Foundations.CommAlg.HopfNormal
import SGA.Foundations.CommAlg.HopfUnipotent

/-!
# Commutative affine groups over an algebraically closed field

Let `C` be a commutative and cocommutative bialgebra over an algebraically closed field `k` (the functions on a commutative affine group `G`). A group-like element
`χ` of `C` is a character of `G`. No finiteness is assumed.

* `HopfCommutative.act φ`: a linear form `φ` on `C` acts on `C`. These operators commute, since `C` is cocommutative.
* `HopfCommutative.fil χ n`: the filtration of the functions of type `χ`: `c` is in `fil χ (n + 1)` if `Δ(c) - c ⊗ χ` is in `fil χ n ⊗ C`. The union is `gr χ`.
* `HopfCommutative.isInternal_gr`: `C` is the direct sum of the `gr χ`, for all characters `χ`. This is a grading by the group of characters.
* `HopfCommutative.retraction`: the homomorphism of bialgebras `C → k[X]`, where `X` is the group of characters. It is a retraction of `k[X] → C`. So the group `D(X)` is a
  subgroup of `G`, and `G` is a product.
* `HopfCommutative.isCounipotent_of_gr_one_eq_top`: if all functions are of type `1`, the group is unipotent.
-/

open TensorProduct Coalgebra HopfUnipotent

namespace HopfCommutative

section Act

variable {k C : Type*} [Field k] [CommRing C] [Bialgebra k C]

/-- A linear form acts on the bialgebra: `c ↦ ∑ φ(c₂) c₁`. -/
noncomputable def act (φ : C →ₗ[k] k) : Module.End k C := (TensorProduct.rid k C).toLinearMap ∘ₗ φ.lTensor C ∘ₗ comul

lemma act_apply (φ : C →ₗ[k] k) (c : C) : act φ c = TensorProduct.rid k C (φ.lTensor C (comul (R := k) c)) := rfl

/-- The product of two linear forms. -/
noncomputable def conv (φ ψ : C →ₗ[k] k) : C →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ comul

lemma act_act (φ ψ : C →ₗ[k] k) (c : C) : act φ (act ψ c) = act (conv φ ψ) c := by
  have h1 (t : C ⊗[k] C) : act φ (TensorProduct.rid k C (ψ.lTensor C t)) =
      TensorProduct.rid k C ((LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor C (TensorProduct.assoc k C C C ((comul (R := k) (A := C)).rTensor C t))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, act_apply, LinearMap.rTensor_tmul]
      generalize comul (R := k) a = y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, smul_add, hx, hy]
      | tmul x y =>
        rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, smul_smul, mul_comm]
  rw [act_apply ψ, h1, Coalgebra.coassoc_apply, act_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  rfl

lemma conv_comm [IsCocomm k C] (φ ψ : C →ₗ[k] k) : conv φ ψ = conv ψ φ := by
  refine LinearMap.ext fun c ↦ ?_
  have h1 (t : C ⊗[k] C) : LinearMap.mul' k k (TensorProduct.map φ ψ t) = LinearMap.mul' k k (TensorProduct.map ψ φ (TensorProduct.comm k C C t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]
  change LinearMap.mul' k k (TensorProduct.map φ ψ (comul (R := k) c)) = LinearMap.mul' k k (TensorProduct.map ψ φ (comul (R := k) c))
  rw [h1, Coalgebra.comm_comul]

lemma act_commute [IsCocomm k C] (φ ψ : C →ₗ[k] k) : Commute (act φ) (act ψ) := by
  refine LinearMap.ext fun c ↦ ?_
  change act φ (act ψ c) = act ψ (act φ c)
  rw [act_act, act_act, conv_comm]

/-- A subspace is stable under translations if the linear forms map it to itself. -/
lemma comul_mem_tensorSub {W : Submodule k C} (hW : ∀ (φ : C →ₗ[k] k), ∀ w ∈ W, act φ w ∈ W) {w : C} (hw : w ∈ W) : comul (R := k) w ∈ tensorSub W C :=
  mem_tensorSub_of_forall fun φ ↦ hW φ w hw

lemma act_mem {W : Submodule k C} {w : C} (hw : comul (R := k) w ∈ tensorSub W C) (φ : C →ₗ[k] k) : act φ w ∈ W := rid_lTensor_mem hw φ

lemma tensorSub_mono {W W' : Submodule k C} (h : W ≤ W') : tensorSub W C ≤ tensorSub W' C := by
  rintro _ ⟨y, rfl⟩
  refine ⟨(Submodule.inclusion h).rTensor C y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

lemma mul_mem_tensorSub {W W' P : Submodule k C} (h : ∀ x ∈ W, ∀ y ∈ W', x * y ∈ P) {s t : C ⊗[k] C} (hs : s ∈ tensorSub W C) (ht : t ∈ tensorSub W' C) :
    s * t ∈ tensorSub P C := by
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨y, rfl⟩ := ht
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, zero_mul]
    exact zero_mem _
  | add a b ha hb =>
    rw [map_add, add_mul]
    exact add_mem ha hb
  | tmul a c =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, mul_zero]
      exact zero_mem _
    | add a b ha hb =>
      rw [map_add, mul_add]
      exact add_mem ha hb
    | tmul b d =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_tensorSub (h _ a.2 _ b.2) _

end Act

section Filtration

variable {k C : Type*} [Field k] [CommRing C] [Bialgebra k C]

/-- The filtration of the functions of type `χ`. -/
noncomputable def fil (χ : C) : ℕ → Submodule k C
  | 0 => ⊥
  | n + 1 => (tensorSub (fil χ n) C).comap (comul - (TensorProduct.mk k C C).flip χ)

lemma mem_fil_succ {χ c : C} {n : ℕ} : c ∈ fil (k := k) χ (n + 1) ↔ comul (R := k) c - c ⊗ₜ[k] χ ∈ tensorSub (fil χ n) C := Iff.rfl

lemma fil_le_succ (χ : C) (n : ℕ) : fil (k := k) χ n ≤ fil χ (n + 1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact fun c hc ↦ mem_fil_succ.mpr (tensorSub_mono ih (mem_fil_succ.mp hc))

lemma fil_mono (χ : C) : Monotone (fil (k := k) χ) := monotone_nat_of_le_succ (fil_le_succ χ)

lemma comul_mem_fil {χ c : C} {n : ℕ} (hc : c ∈ fil (k := k) χ n) : comul (R := k) c ∈ tensorSub (fil χ n) C := by
  cases n with
  | zero =>
    rw [show c = 0 from hc, map_zero]
    exact zero_mem _
  | succ n =>
    have h1 := add_mem (tensorSub_mono (fil_le_succ χ n) (mem_fil_succ.mp hc)) (tmul_mem_tensorSub hc χ)
    rwa [sub_add_cancel] at h1

lemma mul_mem_fil (N : ℕ) : ∀ (n m : ℕ), n + m ≤ N → ∀ (χ ψ c d : C), c ∈ fil (k := k) χ n → d ∈ fil (k := k) ψ m → c * d ∈ fil (k := k) (χ * ψ) (n + m) := by
  induction N with
  | zero =>
    intro n m h χ ψ c d hc _
    obtain rfl : n = 0 := by omega
    rw [show c = 0 from hc, zero_mul]
    exact zero_mem _
  | succ N ih =>
    intro n m h χ ψ c d hc hd
    cases n with
    | zero =>
      rw [show c = 0 from hc, zero_mul]
      exact zero_mem _
    | succ n =>
      cases m with
      | zero =>
        rw [show d = 0 from hd, mul_zero]
        exact zero_mem _
      | succ m =>
        have e : n + 1 + (m + 1) = (n + m + 1) + 1 := by omega
        rw [e, mem_fil_succ]
        have h1 : comul (R := k) (c * d) - (c * d) ⊗ₜ[k] (χ * ψ) =
            (comul (R := k) c - c ⊗ₜ[k] χ) * comul (R := k) d + (c ⊗ₜ[k] χ) * (comul (R := k) d - d ⊗ₜ[k] ψ) := by
          rw [Bialgebra.comul_mul, ← Algebra.TensorProduct.tmul_mul_tmul]
          ring
        rw [h1]
        refine add_mem (mul_mem_tensorSub (fun x hx y hy ↦ ?_) (mem_fil_succ.mp hc) (comul_mem_fil hd))
          (mul_mem_tensorSub (fun x hx y hy ↦ ?_) (tmul_mem_tensorSub hc χ) (mem_fil_succ.mp hd))
        · exact ih n (m + 1) (by omega) χ ψ x y hx hy
        · have h2 := ih (n + 1) m (by omega) χ ψ x y hx hy
          rwa [show n + 1 + m = n + m + 1 by omega] at h2

/-- The functions of type `χ`. -/
noncomputable def gr (χ : C) : Submodule k C := ⨆ n, fil χ n

lemma mem_gr {χ c : C} : c ∈ gr (k := k) χ ↔ ∃ n, c ∈ fil (k := k) χ n := Submodule.mem_iSup_of_directed _ (fil_mono χ).directed_le

lemma mul_mem_gr {χ ψ c d : C} (hc : c ∈ gr (k := k) χ) (hd : d ∈ gr (k := k) ψ) : c * d ∈ gr (k := k) (χ * ψ) := by
  obtain ⟨n, hn⟩ := mem_gr.mp hc
  obtain ⟨m, hm⟩ := mem_gr.mp hd
  exact mem_gr.mpr ⟨n + m, mul_mem_fil _ n m le_rfl χ ψ c d hn hm⟩

lemma comul_mem_gr {χ c : C} (hc : c ∈ gr (k := k) χ) : comul (R := k) c ∈ tensorSub (gr χ) C := by
  obtain ⟨n, hn⟩ := mem_gr.mp hc
  exact tensorSub_mono (le_iSup (fil χ) n) (comul_mem_fil hn)

lemma self_mem_gr {χ : C} (h : comul (R := k) χ = χ ⊗ₜ[k] χ) : χ ∈ gr (k := k) χ := mem_gr.mpr ⟨1, by
  rw [mem_fil_succ, h, sub_self]
  exact zero_mem _⟩

lemma exists_mem_tensorSub_fil {χ : C} {t : C ⊗[k] C} (ht : t ∈ tensorSub (gr χ) C) : ∃ n, t ∈ tensorSub (fil (k := k) χ n) C := by
  obtain ⟨y, rfl⟩ := ht
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _⟩
  | add a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨max n m, ?_⟩
    rw [map_add]
    exact add_mem (tensorSub_mono (fil_mono χ (le_max_left n m)) hn) (tensorSub_mono (fil_mono χ (le_max_right n m)) hm)
  | tmul a c =>
    obtain ⟨n, hn⟩ := mem_gr.mp a.2
    exact ⟨n, tmul_mem_tensorSub hn c⟩

lemma act_sub_mem {χ c : C} {n : ℕ} (hc : c ∈ fil (k := k) χ (n + 1)) (φ : C →ₗ[k] k) : act φ c - φ χ • c ∈ fil (k := k) χ n := by
  have h1 := rid_lTensor_mem (mem_fil_succ.mp hc) φ
  rw [map_sub, map_sub, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h1
  exact h1

lemma gr_le (χ : C) : gr (k := k) χ ≤ ⨅ φ : C →ₗ[k] k, (act φ).maxGenEigenspace (φ χ) := by
  refine le_iInf fun φ ↦ iSup_le fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro c hc
    have h1 := ih (act_sub_mem hc φ)
    rw [Module.End.mem_maxGenEigenspace] at h1 ⊢
    obtain ⟨j, hj⟩ := h1
    refine ⟨j + 1, ?_⟩
    rw [pow_succ]
    exact hj

lemma mapsTo_maxGenEigenspace [IsCocomm k C] (φ ψ : C →ₗ[k] k) (μ : k) :
    Set.MapsTo (act φ) ((act ψ).maxGenEigenspace μ) ((act ψ).maxGenEigenspace μ) :=
  Module.End.mapsTo_maxGenEigenspace_of_comm (act_commute ψ φ) μ

variable (k C) in
/-- The spaces `gr χ`, for different characters `χ`, are independent. -/
lemma iSupIndep_gr [IsCocomm k C] : iSupIndep fun χ : GroupLike k C ↦ gr (k := k) (χ : C) := by
  have h1 := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun φ : C →ₗ[k] k ↦ act φ) fun φ ψ μ ↦ mapsTo_maxGenEigenspace φ ψ μ
  have hinj : Function.Injective fun (χ : GroupLike k C) (φ : C →ₗ[k] k) ↦ φ (χ : C) := by
    intro χ ψ h
    refine GroupLike.val_injective (sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k ((χ : C) - (ψ : C))).mp fun φ ↦ ?_))
    rw [map_sub, sub_eq_zero]
    exact congrFun h φ
  exact (h1.comp hinj).mono fun χ ↦ gr_le (χ : C)

end Filtration

/-- A nonzero vector can be cancelled in a tensor product. -/
lemma tmul_cancel {k V A : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A] {w : V} (hw : w ≠ 0) {x y : A} (h : w ⊗ₜ[k] x = w ⊗ₜ[k] y) : x = y := by
  have hli : LinearIndependent k (fun _ : Unit ↦ w) := LinearIndependent.of_subsingleton () hw
  have h3 : ∑ i : Unit, w ⊗ₜ[k] (fun _ : Unit ↦ x) i = ∑ i : Unit, w ⊗ₜ[k] (fun _ : Unit ↦ y) i := by simpa using h
  exact congrFun (HopfNormal.coeff_eq hli h3) ()

section Spanning

variable {k C : Type*} [Field k] [CommRing C] [Bialgebra k C] [IsCocomm k C]

/-- Let `U' < U` be stable subspaces, where `U` is finite dimensional, and suppose that all operators `act φ - μ φ` are nilpotent on `U`. There is an element of `U`, not in
`U'`, which all these operators map to `U'`. -/
lemma exists_eigenvector {U U' : Submodule k C} [FiniteDimensional k U] (hU : ∀ (φ : C →ₗ[k] k), ∀ u ∈ U, act φ u ∈ U) (hU' : ∀ (φ : C →ₗ[k] k), ∀ u ∈ U', act φ u ∈ U')
    (hlt : U' < U) (μ : (C →ₗ[k] k) → k) (hμ : ∀ φ, ∀ u ∈ U, u ∈ (act φ).maxGenEigenspace (μ φ)) :
    ∃ w ∈ U, w ∉ U' ∧ ∀ φ : C →ₗ[k] k, act φ w - μ φ • w ∈ U' := by
  classical
  -- a smallest stable subspace between `U'` and `U`
  let P (n : ℕ) : Prop := ∃ W : Submodule k C, U' < W ∧ W ≤ U ∧ (∀ (φ : C →ₗ[k] k), ∀ u ∈ W, act φ u ∈ W) ∧ Module.finrank k W = n
  have hex : ∃ n, P n := ⟨_, U, hlt, le_rfl, hU, rfl⟩
  obtain ⟨W, hW', hWU, hW, hfin⟩ := Nat.find_spec hex
  have hWfin : FiniteDimensional k W := Submodule.finiteDimensional_of_le hWU
  have hmin (W₁ : Submodule k C) (h1 : U' < W₁) (h2 : W₁ ≤ W) (h3 : ∀ (φ : C →ₗ[k] k), ∀ u ∈ W₁, act φ u ∈ W₁) : W₁ = W := by
    refine Submodule.eq_of_le_of_finrank_le h2 ?_
    rw [hfin]
    exact Nat.find_min' hex ⟨W₁, h1, h2.trans hWU, h3, rfl⟩
  have hall (φ : C →ₗ[k] k) : ∀ w ∈ W, act φ w - μ φ • w ∈ U' := by
    let T : Module.End k C := act φ - algebraMap k (Module.End k C) (μ φ)
    have hT (x : C) : T x = act φ x - μ φ • x := rfl
    let K : Submodule k C := W ⊓ U'.comap T
    have hKle : U' ≤ K := fun x hx ↦ ⟨hW'.le hx, sub_mem (hU' φ x hx) (U'.smul_mem _ hx)⟩
    have hKne : U' < K := by
      refine lt_of_le_of_ne hKle fun he ↦ ?_
      obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hW'
      have hTW (j : ℕ) : (T ^ j) w ∈ W := by
        induction j with
        | zero => exact hw
        | succ j ih =>
          rw [pow_succ']
          change T ((T ^ j) w) ∈ W
          rw [hT]
          exact sub_mem (hW φ _ ih) (W.smul_mem _ ih)
      have hnil : ∃ j, (T ^ j) w ∈ U' := by
        obtain ⟨j, hj⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.mp (hμ φ w (hWU hw))
        refine ⟨j, ?_⟩
        have : (T ^ j) w = 0 := hj
        rw [this]
        exact zero_mem _
      have h0 : Nat.find hnil ≠ 0 := fun h ↦ hw' (by
        have := Nat.find_spec hnil
        rw [h] at this
        exact this)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have h1 : (T ^ j) w ∈ K := ⟨hTW j, by
        have := Nat.find_spec hnil
        rw [hj, Nat.succ_eq_add_one, pow_succ'] at this
        exact this⟩
      rw [← he] at h1
      exact Nat.find_min hnil (by omega) h1
    have hK : K = W := by
      refine hmin K hKne inf_le_left fun ψ x hx ↦ ⟨hW ψ x hx.1, ?_⟩
      have h1 : T (act ψ x) = act ψ (T x) := by
        rw [hT, hT, map_sub, map_smul]
        congr 1
        exact congr($((act_commute φ ψ).eq) x)
      change T (act ψ x) ∈ U'
      rw [h1]
      exact hU' ψ _ hx.2
    intro w hw
    rw [← hK] at hw
    exact hw.2
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hW'
  exact ⟨w, hWU hw, hw', fun φ ↦ hall φ w hw⟩

omit [IsCocomm k C] in
/-- A common eigenvector of all operators `act φ` gives a character. -/
lemma exists_groupLike {w : C} (hw0 : w ≠ 0) {μ : (C →ₗ[k] k) → k} (hw : ∀ φ : C →ₗ[k] k, act φ w = μ φ • w) : ∃ χ : GroupLike k C, ∀ φ : C →ₗ[k] k, μ φ = φ (χ : C) := by
  have h1 : comul (R := k) w ∈ tensorSub (Submodule.span k {w}) C := mem_tensorSub_of_forall fun φ ↦ by
    change act φ w ∈ _
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  have h2 : ∃ χ : C, comul (R := k) w = w ⊗ₜ[k] χ := by
    obtain ⟨y, hy⟩ := h1
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, TensorProduct.tmul_zero]⟩
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add, hx, hy, TensorProduct.tmul_add]⟩
    | tmul a c =>
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp a.2
      refine ⟨r • c, ?_⟩
      rw [LinearMap.rTensor_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hr]
      rfl
  obtain ⟨χ, hχ⟩ := h2
  have hgl : IsGroupLikeElem k χ := by
    constructor
    · have h3 := Coalgebra.lTensor_counit_comul (R := k) w
      rw [hχ, LinearMap.lTensor_tmul] at h3
      exact tmul_cancel hw0 h3
    · have h3 := Coalgebra.coassoc_apply (R := k) w
      rw [hχ, LinearMap.rTensor_tmul, hχ, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] at h3
      exact (tmul_cancel hw0 h3).symm
  refine ⟨⟨χ, hgl⟩, fun φ ↦ ?_⟩
  have h3 := hw φ
  rw [act_apply, hχ, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h3
  exact (smul_left_injective k hw0 h3).symm

variable (k C) in
/-- The functions of type `χ`, for all characters `χ`, span all functions, if the field is algebraically closed. -/
lemma iSup_gr [IsAlgClosed k] : ⨆ χ : GroupLike k C, gr (k := k) (χ : C) = ⊤ := by
  refine top_unique fun c _ ↦ ?_
  obtain ⟨E, hE, hcE, hΔ⟩ := Coalgebra.exists_finiteDimensional_subcoalgebra_mem (k := k) c
  have hEs (φ : C →ₗ[k] k) : ∀ e ∈ E, act φ e ∈ E := fun e he ↦ by
    refine act_mem ?_ φ
    obtain ⟨u, hu⟩ := hΔ e he
    refine ⟨E.subtype.lTensor E u, ?_⟩
    rw [← hu, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  let f (φ : C →ₗ[k] k) : Module.End k E := (act φ).restrict (hEs φ)
  have hf (φ : C →ₗ[k] k) (e : E) : (f φ e : C) = act φ e := rfl
  have hcomm (φ ψ : C →ₗ[k] k) : Commute (f φ) (f ψ) := LinearMap.ext fun e ↦ Subtype.ext congr($((act_commute φ ψ).eq) (e : C))
  have htop : ⨆ μ : (C →ₗ[k] k) → k, ⨅ φ, (f φ).maxGenEigenspace (μ φ) = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f (fun φ ψ _ ↦ hcomm φ ψ) fun φ ↦
      Module.End.iSup_maxGenEigenspace_eq_top (f φ)
  have hle (μ : (C →ₗ[k] k) → k) : (⨅ φ, (f φ).maxGenEigenspace (μ φ)).map E.subtype ≤ ⨆ χ : GroupLike k C, gr (k := k) (χ : C) := by
    let S : Submodule k E := ⨅ φ, (f φ).maxGenEigenspace (μ φ)
    let U : Submodule k C := S.map E.subtype
    change U ≤ _
    have hSfin : FiniteDimensional k U := inferInstance
    have hUs (φ : C →ₗ[k] k) : ∀ u ∈ U, act φ u ∈ U := by
      rintro _ ⟨e, he, rfl⟩
      refine ⟨f φ e, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf] at he ⊢
      exact fun ψ ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm ψ φ) (μ ψ) (he ψ)
    have hUμ (φ : C →ₗ[k] k) : ∀ u ∈ U, u ∈ (act φ).maxGenEigenspace (μ φ) := by
      rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf] at he
      obtain ⟨j, hj⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.mp (he φ)
      refine Module.End.mem_maxGenEigenspace _ _ _ |>.mpr ⟨j, ?_⟩
      have h1 (i : ℕ) (x : E) : (((f φ - μ φ • (1 : Module.End k E)) ^ i) x : C) = ((act φ - μ φ • (1 : Module.End k C)) ^ i) (x : C) := by
        induction i generalizing x with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ, pow_succ]
          exact ih _
      change ((act φ - μ φ • (1 : Module.End k C)) ^ j) (e : C) = 0
      rw [← h1, hj]
      rfl
    by_cases hU0 : U = ⊥
    · rw [hU0]
      exact bot_le
    -- the character
    obtain ⟨w, hwU, hw0, hw⟩ := exists_eigenvector (U' := ⊥) hUs (fun φ u hu ↦ by rw [(Submodule.mem_bot k).mp hu, map_zero]; exact zero_mem _)
      (bot_lt_iff_ne_bot.mpr hU0) μ hUμ
    obtain ⟨χ, hχ⟩ := exists_groupLike (w := w) (fun h ↦ hw0 (by rw [h]; exact zero_mem _)) (μ := μ) fun φ ↦ sub_eq_zero.mp ((Submodule.mem_bot k).mp (hw φ))
    refine le_trans ?_ (le_iSup (fun χ : GroupLike k C ↦ gr (k := k) (χ : C)) χ)
    by_contra hnot
    -- the functions of type `χ` in `U`
    let U' : Submodule k C := U ⊓ gr (k := k) (χ : C)
    have hlt : U' < U := lt_of_le_of_ne inf_le_left fun h ↦ hnot (h ▸ inf_le_right)
    obtain ⟨x, hxU, hx', hx⟩ := exists_eigenvector (U' := U') hUs (fun φ u hu ↦ ⟨hUs φ u hu.1, act_mem (comul_mem_gr hu.2) φ⟩) hlt μ hUμ
    refine hx' ⟨hxU, ?_⟩
    have h1 : comul (R := k) x - x ⊗ₜ[k] (χ : C) ∈ tensorSub (gr (k := k) (χ : C)) C := mem_tensorSub_of_forall fun φ ↦ by
      rw [map_sub, map_sub, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← hχ]
      exact (hx φ).2
    obtain ⟨n, hn⟩ := exists_mem_tensorSub_fil h1
    exact mem_gr.mpr ⟨n + 1, mem_fil_succ.mpr hn⟩
  have h1 : (⊤ : Submodule k E).map E.subtype ≤ ⨆ χ : GroupLike k C, gr (k := k) (χ : C) := by
    rw [← htop, Submodule.map_iSup]
    exact iSup_le hle
  exact h1 ⟨⟨c, hcE⟩, trivial, rfl⟩

variable (k C) in
/-- A commutative and cocommutative bialgebra over an algebraically closed field is graded by its group-like elements. -/
theorem isInternal_gr [IsAlgClosed k] [DecidableEq (GroupLike k C)] : DirectSum.IsInternal fun χ : GroupLike k C ↦ gr (k := k) (χ : C) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨iSupIndep_gr k C, iSup_gr k C⟩

end Spanning

section Retraction

variable {k C : Type*} [Field k] [IsAlgClosed k] [CommRing C] [Bialgebra k C] [IsCocomm k C]

variable (k C) in
/-- The linear map from `C` to the algebra of the monoid of characters: on the functions of type `χ` it is `c ↦ ε(c) χ`. -/
noncomputable def retractionLin : C →ₗ[k] MonoidAlgebra k (GroupLike k C) := by
  classical
  exact (DirectSum.toModule k (GroupLike k C) (MonoidAlgebra k (GroupLike k C)) fun χ ↦ (MonoidAlgebra.lsingle χ : k →ₗ[k] MonoidAlgebra k (GroupLike k C)) ∘ₗ
    (counit (R := k) (A := C)) ∘ₗ (gr (k := k) (χ : C)).subtype) ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_gr k C)).symm.toLinearMap

lemma retractionLin_apply {χ : GroupLike k C} {c : C} (hc : c ∈ gr (k := k) (χ : C)) : retractionLin k C c = MonoidAlgebra.single χ (counit (R := k) c) := by
  classical
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_gr k C)).symm c = DirectSum.lof k (GroupLike k C) (fun χ ↦ gr (k := k) (χ : C)) χ ⟨c, hc⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (fun χ : GroupLike k C ↦ gr (k := k) (χ : C)) χ ⟨c, hc⟩).symm
  rw [retractionLin, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, DirectSum.toModule_lof]
  rfl

/-- To prove something for all elements, one may look at the elements of the `gr χ`. -/
lemma gr_induction {p : C → Prop} (h : ∀ (χ : GroupLike k C), ∀ c ∈ gr (k := k) (χ : C), p c) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (c : C) : p c :=
  Submodule.iSup_induction (fun χ : GroupLike k C ↦ gr (k := k) (χ : C)) (motive := p) (by rw [iSup_gr]; trivial) (fun χ c hc ↦ h χ c hc) h0 hadd

variable (k C) in
/-- The homomorphism of bialgebras from `C` to the algebra of the monoid of characters. (The subgroup `D(X)` of the group.) -/
noncomputable def retraction : C →ₐc[k] MonoidAlgebra k (GroupLike k C) := by
  refine .ofAlgHom (AlgHom.ofLinearMap (retractionLin k C) ?_ ?_) ?_ ?_
  · have h1 : (1 : C) ∈ gr (k := k) ((1 : GroupLike k C) : C) := self_mem_gr (by rw [GroupLike.val_one, Bialgebra.comul_one]; rfl)
    rw [retractionLin_apply h1, Bialgebra.counit_one]
    rfl
  · intro c d
    refine gr_induction (k := k) (p := fun c ↦ retractionLin k C (c * d) = retractionLin k C c * retractionLin k C d) (fun χ c hc ↦ ?_) ?_ (fun x y hx hy ↦ ?_) c
    · refine gr_induction (k := k) (p := fun d ↦ retractionLin k C (c * d) = retractionLin k C c * retractionLin k C d) (fun ψ d hd ↦ ?_) ?_ (fun x y hx hy ↦ ?_) d
      · have h1 : c * d ∈ gr (k := k) ((χ * ψ : GroupLike k C) : C) := by
          rw [GroupLike.val_mul]
          exact mul_mem_gr hc hd
        rw [retractionLin_apply hc, retractionLin_apply hd, retractionLin_apply h1, MonoidAlgebra.single_mul_single, Bialgebra.counit_mul]
      · rw [mul_zero, map_zero, mul_zero]
      · rw [mul_add, map_add, map_add, mul_add, hx, hy]
    · rw [zero_mul, map_zero, zero_mul]
    · rw [add_mul, map_add, map_add, add_mul, hx, hy]
  · refine AlgHom.ext fun c ↦ ?_
    change counit (R := k) (retractionLin k C c) = counit (R := k) c
    refine gr_induction (k := k) (p := fun c ↦ counit (R := k) (retractionLin k C c) = counit (R := k) c) (fun χ c hc ↦ ?_) ?_ (fun x y hx hy ↦ ?_) c
    · rw [retractionLin_apply hc]
      simp
    · simp only [map_zero]
    · simp only [map_add, hx, hy]
  · refine AlgHom.ext fun c ↦ ?_
    change TensorProduct.map (retractionLin k C) (retractionLin k C) (comul (R := k) c) = comul (R := k) (retractionLin k C c)
    refine gr_induction (k := k) (p := fun c ↦ TensorProduct.map (retractionLin k C) (retractionLin k C) (comul (R := k) c) = comul (R := k) (retractionLin k C c))
      (fun χ c hc ↦ ?_) ?_ (fun x y hx hy ↦ ?_) c
    · have h1 : (retractionLin k C).rTensor C (comul (R := k) c) = MonoidAlgebra.single χ 1 ⊗ₜ[k] c := by
        have h2 : (retractionLin k C).rTensor C (comul (R := k) c) =
            MonoidAlgebra.single χ 1 ⊗ₜ[k] TensorProduct.lid k C ((counit (R := k) (A := C)).rTensor C (comul (R := k) c)) := by
          obtain ⟨y, hy⟩ := comul_mem_gr hc
          rw [← hy]
          clear hy
          induction y using TensorProduct.induction_on with
          | zero => simp only [map_zero, TensorProduct.tmul_zero]
          | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
          | tmul a b =>
            rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            change retractionLin k C (a : C) ⊗ₜ[k] b = _
            rw [retractionLin_apply a.2, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rfl
        rw [h2, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
      have h3 : TensorProduct.map (retractionLin k C) (retractionLin k C) (comul (R := k) c) =
          (retractionLin k C).lTensor _ ((retractionLin k C).rTensor C (comul (R := k) c)) := by
        refine Eq.trans ?_ (LinearMap.comp_apply ((retractionLin k C).lTensor _) ((retractionLin k C).rTensor C) (comul (R := k) c))
        rw [LinearMap.lTensor_comp_rTensor]
      rw [h3, h1, LinearMap.lTensor_tmul, retractionLin_apply hc]
      have h4 : (MonoidAlgebra.single χ (counit (R := k) c) : MonoidAlgebra k (GroupLike k C)) = counit (R := k) c • MonoidAlgebra.single χ 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have h5 : IsGroupLikeElem k (MonoidAlgebra.single χ 1 : MonoidAlgebra k (GroupLike k C)) := MonoidAlgebra.isGroupLikeElem_single_one χ
      rw [h4, map_smul, h5.comul_eq_tmul_self, TensorProduct.tmul_smul]
    · simp only [map_zero]
    · simp only [map_add, hx, hy]

lemma retraction_apply {χ : GroupLike k C} {c : C} (hc : c ∈ gr (k := k) (χ : C)) : retraction k C c = MonoidAlgebra.single χ (counit (R := k) c) := retractionLin_apply hc

/-- The retraction maps a character to itself. -/
lemma retraction_groupLike (χ : GroupLike k C) : retraction k C (χ : C) = MonoidAlgebra.single χ 1 := by
  rw [retraction_apply (self_mem_gr χ.2.comul_eq_tmul_self), χ.2.counit_eq_one]

lemma retraction_surjective : Function.Surjective (retraction k C) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single χ r => exact ⟨r • (χ : C), by rw [map_smul, retraction_groupLike, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]⟩

end Retraction

section Unipotent

variable {k C D : Type*} [Field k] [CommRing C] [Bialgebra k C] [CommRing D] [Bialgebra k D]

/-- If all functions are of type `1`, the group is unipotent. -/
theorem isCounipotent_of_gr_one_eq_top (h : gr (k := k) (1 : C) = ⊤) : IsCounipotent k C := by
  classical
  intro W hW0 hW
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hex : ∃ n, ∃ w ∈ W, w ≠ 0 ∧ w ∈ fil (k := k) (1 : C) n := by
    have h1 : w ∈ gr (k := k) (1 : C) := by
      rw [h]
      trivial
    obtain ⟨n, hn⟩ := mem_gr.mp h1
    exact ⟨n, w, hw, hw0, hn⟩
  obtain ⟨w, hw, hw0, hwn⟩ := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero =>
    rw [hn] at hwn
    exact absurd hwn hw0
  | succ m =>
    rw [hn, mem_fil_succ] at hwn
    have hbot : W ⊓ fil (k := k) (1 : C) m = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
      by_contra hx0
      exact Nat.find_min hex (by omega) ⟨x, hx.1, hx0, hx.2⟩
    have h1 : comul (R := k) w - w ⊗ₜ[k] 1 ∈ tensorSub (W ⊓ fil (k := k) (1 : C) m) C := mem_tensorSub_of_forall fun l ↦
      ⟨rid_lTensor_mem (sub_mem (hW w hw) (tmul_mem_tensorSub hw 1)) l, rid_lTensor_mem hwn l⟩
    rw [hbot] at h1
    have h2 : comul (R := k) w = w ⊗ₜ[k] 1 := by
      obtain ⟨y, hy⟩ := h1
      have h3 : (⊥ : Submodule k C).subtype = 0 := LinearMap.ext fun x ↦ (Submodule.mem_bot k).mp x.2
      rw [h3, LinearMap.rTensor_zero, LinearMap.zero_apply] at hy
      exact sub_eq_zero.mp hy.symm
    have h3 := Coalgebra.rTensor_counit_comul (R := k) w
    rw [h2, LinearMap.rTensor_tmul] at h3
    have h4 := congrArg (TensorProduct.lid k C) h3
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h4
    have h5 : counit (R := k) w ≠ 0 := fun h0 ↦ hw0 (by rw [← h4, h0, zero_smul])
    have h6 : (1 : C) = (counit (R := k) w)⁻¹ • w := by
      rw [← h4, smul_smul]
      have h7 : counit (R := k) (counit (R := k) w • (1 : C)) = counit (R := k) w := by rw [h4]
      rw [h7, inv_mul_cancel₀ h5, one_smul]
    rw [h6]
    exact W.smul_mem _ hw

lemma map_mem_fil (p : C →ₐc[k] D) {χ c : C} {n : ℕ} (hc : c ∈ fil (k := k) χ n) : p c ∈ fil (k := k) (p χ) n := by
  induction n generalizing c with
  | zero =>
    rw [show c = 0 from hc, map_zero]
    exact zero_mem _
  | succ n ih =>
    rw [mem_fil_succ]
    let p' : C →ₗ[k] D := (p : C →ₗ[k] D)
    have h1 : comul (R := k) (p c) - p c ⊗ₜ[k] p χ = TensorProduct.map p' p' (comul (R := k) c - c ⊗ₜ[k] χ) := by
      rw [map_sub]
      exact congrArg₂ _ (CoalgHomClass.map_comp_comul_apply p c).symm rfl
    rw [h1]
    obtain ⟨y, hy⟩ := mem_fil_succ.mp hc
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact zero_mem _
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      exact tmul_mem_tensorSub (ih a.2) _

/-- A quotient in which all characters are trivial is unipotent. -/
theorem isCounipotent_of_characters_trivial [IsAlgClosed k] [IsCocomm k C] (p : C →ₐc[k] D) (hp : Function.Surjective p) (h : ∀ χ : GroupLike k C, p (χ : C) = 1) :
    IsCounipotent k D := by
  refine isCounipotent_of_gr_one_eq_top (top_unique fun d _ ↦ ?_)
  obtain ⟨c, rfl⟩ := hp d
  refine gr_induction (k := k) (p := fun c ↦ p c ∈ gr (k := k) (1 : D)) (fun χ c hc ↦ ?_) ?_ (fun x y hx hy ↦ ?_) c
  · obtain ⟨n, hn⟩ := mem_gr.mp hc
    have h1 := map_mem_fil p hn
    rw [h] at h1
    exact mem_gr.mpr ⟨n, h1⟩
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hx hy

end Unipotent

end HopfCommutative
