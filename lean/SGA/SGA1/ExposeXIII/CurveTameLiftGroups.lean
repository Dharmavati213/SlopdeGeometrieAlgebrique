/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupInertia

/-!
# SGA 1, XIII.2.12 in characteristic `p`: the group theory

Let `ψ : Γ → Γ'` be a continuous homomorphism of profinite groups, such that `Γ^L → Γ'^L` is bijective. Then `Γ` and `Γ'` have the same finite quotients which are
`L`-groups. So everything in XIII.2.12 which only concerns `L`-groups can be carried from one to the other:

* `existsUnique_comp_eq_of_bijective_proLMap`: the homomorphisms to finite `L`-groups;
* `IsProLSurfaceGroup.map_of_bijective_proLMap`, `IsProLSurfaceGroup.of_map_of_bijective_proLMap`: the presentation of `Γ^L`;
* `topologicalClosure_sup_proLKernel_eq_of_map`: equality of two subgroups in `Γ^L`.

`exists_isProLSurfaceGroup_of_bijective_proLMap` puts this together for two homomorphisms `Γ₁ → Γ ← Γ₂`. In XIII.2.12 they are the maps of fundamental groups from the two
fibres of a family of curves to the total space.
-/

universe u v w

namespace SGA.SGA1.ExposeXIII

open scoped Pointwise

section Compact

variable {L : Set ℕ} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- Two subgroups have the same image in `Γ^L` if and only if they have the same image in each finite quotient of `Γ` which is an `L`-group. -/
theorem topologicalClosure_sup_proLKernel_eq_iff {B B' : Subgroup Γ} :
    (B ⊔ proLKernel L Γ).topologicalClosure = (B' ⊔ proLKernel L Γ).topologicalClosure ↔
      ∀ M : Subgroup Γ, M.Normal → IsOpen (M : Set Γ) → IsLIndex L M → B ⊔ M = B' ⊔ M := by
  have key (B : Subgroup Γ) (M : Subgroup Γ) (hM : M.Normal) (ho : IsOpen (M : Set Γ)) (hL : IsLIndex L M) :
      (B ⊔ proLKernel L Γ).topologicalClosure ⊔ M = B ⊔ M := by
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (le_sup_left.trans (Subgroup.le_topologicalClosure _)) M)
    exact Subgroup.topologicalClosure_minimal _ (sup_le_sup_left (proLKernel_le hM ho hL) B)
      (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right ho))
  refine ⟨fun h M hM ho hL ↦ ?_, fun h ↦ ?_⟩
  · rw [← key B M hM ho hL, h, key B' M hM ho hL]
  · rw [topologicalClosure_sup_proLKernel_eq_iInf, topologicalClosure_sup_proLKernel_eq_iInf]
    exact iInf_congr fun M ↦ iInf_congr fun hM ↦ h M hM.1 hM.2.1 hM.2.2

end Compact

section Map

variable {L : Set ℕ} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {Γ' : Type*} [Group Γ'] [TopologicalSpace Γ']
  [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] {ψ : Γ →* Γ'} {hψ : Continuous ψ}

section Surjective

variable (hs : Function.Surjective (proLMap L ψ hψ))

include hs in
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] in
/-- If `Γ^L → Γ'^L` is surjective, each element of `Γ'` comes from `Γ`, modulo the kernel of `Γ' → Γ'^L`. -/
lemma exists_inv_mul_mem_of_surjective_proLMap (γ' : Γ') : ∃ γ : Γ, (ψ γ)⁻¹ * γ' ∈ proLKernel L Γ' := by
  obtain ⟨q, hq⟩ := hs (QuotientGroup.mk γ')
  induction q using QuotientGroup.induction_on with
  | H γ => exact ⟨γ, QuotientGroup.eq.1 hq⟩

include hs in
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] in
/-- If `Γ^L → Γ'^L` is surjective, the image of `Γ` meets every class modulo a normal subgroup which contains the kernel of `Γ' → Γ'^L`. -/
lemma range_sup_eq_top_of_surjective_proLMap {M' : Subgroup Γ'} (hM' : proLKernel L Γ' ≤ M') : ψ.range ⊔ M' = ⊤ := by
  refine eq_top_iff.2 fun γ' _ ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_inv_mul_mem_of_surjective_proLMap hs γ'
  rw [← mul_inv_cancel_left (ψ γ) γ']
  exact mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (Subgroup.mem_sup_right (hM' hγ))

include hs in
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] in
/-- If `Γ^L → Γ'^L` is surjective, the subgroups of `L`-index of `Γ'` have the same index in `Γ`. -/
lemma index_comap_of_surjective_proLMap {M' : Subgroup Γ'} [M'.Normal] (hM' : proLKernel L Γ' ≤ M') : (M'.comap ψ).index = M'.index := by
  rw [Subgroup.index_comap, ← Subgroup.relIndex_sup_right, range_sup_eq_top_of_surjective_proLMap hs hM', Subgroup.relIndex_top_right]

end Surjective

variable (hb : Function.Bijective (proLMap L ψ hψ))

include hb in
/-- If `Γ^L → Γ'^L` is bijective, each open normal subgroup of `L`-index of `Γ` is the inverse image of one of `Γ'`. -/
theorem exists_comap_eq_of_bijective_proLMap {M : Subgroup Γ} (hM : M.Normal) (ho : IsOpen (M : Set Γ)) (hL : IsLIndex L M) :
    ∃ M' : Subgroup Γ', M'.Normal ∧ IsOpen (M' : Set Γ') ∧ IsLIndex L M' ∧ M'.comap ψ = M := by
  let M' : Subgroup Γ' := M.map ψ ⊔ proLKernel L Γ'
  have hcomap : M'.comap ψ = M := by
    refine le_antisymm (fun γ hγ ↦ ?_) fun γ hγ ↦ Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, n, hn, hmn⟩ := Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_comap.1 hγ)
    have h₁ : proLMap L ψ hψ (QuotientGroup.mk (m⁻¹ * γ)) = proLMap L ψ hψ 1 := by
      rw [map_one]
      refine (QuotientGroup.eq_one_iff _).2 ?_
      rw [map_mul, map_inv, ← hmn, inv_mul_cancel_left]
      exact hn
    have h₂ : m⁻¹ * γ ∈ proLKernel L Γ := (QuotientGroup.eq_one_iff _).1 (hb.1 h₁)
    have h₃ := M.mul_mem hm (proLKernel_le hM ho hL h₂)
    rwa [mul_inv_cancel_left] at h₃
  have hnormal : M'.Normal := by
    refine ⟨fun x hx γ' ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := exists_inv_mul_mem_of_surjective_proLMap hb.2 γ'
    obtain ⟨_, ⟨m, hm, rfl⟩, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    obtain ⟨n', hn', rfl⟩ : ∃ n' ∈ proLKernel L Γ', γ' = ψ γ * n' := ⟨_, hγ, (mul_inv_cancel_left _ _).symm⟩
    have hmem (z : Γ') (hz : z ∈ proLKernel L Γ') : (QuotientGroup.mk z : ProLQuotient L Γ') = 1 := (QuotientGroup.eq_one_iff z).2 hz
    -- modulo the kernel, this is the conjugate of `ψ m` by `ψ γ`
    have h₁ : (ψ (γ * m * γ⁻¹))⁻¹ * (ψ γ * n' * (ψ m * n) * (ψ γ * n')⁻¹) ∈ proLKernel L Γ' := by
      rw [← QuotientGroup.eq]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmem n' hn', hmem n hn, mul_one, map_mul, map_inv]
    have h₂ : ψ (γ * m * γ⁻¹) ∈ M' := Subgroup.mem_sup_left ⟨_, hM.conj_mem m hm γ, rfl⟩
    have h₃ := M'.mul_mem h₂ (Subgroup.mem_sup_right h₁)
    rwa [mul_inv_cancel_left] at h₃
  have hclosed : IsClosed (M' : Set Γ') := by
    have h₁ : (M' : Set Γ') = (ψ '' (M : Set Γ)) * (proLKernel L Γ' : Set Γ') := Subgroup.mul_normal _ _
    rw [h₁]
    exact (((Subgroup.isClosed_of_isOpen _ ho).isCompact.image hψ).mul isClosed_proLKernel.isCompact).isClosed
  have hindex : M'.index = M.index := by
    rw [← index_comap_of_surjective_proLMap hb.2 (M' := M') le_sup_right, hcomap]
  have hfin : M'.FiniteIndex := ⟨by rw [hindex]; exact hL.1⟩
  refine ⟨M', hnormal, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hclosed, ?_, hcomap⟩
  rw [IsLIndex, hindex]
  exact hL

include hb in
/-- If `Γ^L → Γ'^L` is bijective, each continuous homomorphism from `Γ` to a finite `L`-group comes from exactly one such homomorphism from `Γ'`. -/
theorem existsUnique_comp_eq_of_bijective_proLMap {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] (hG : IsLGroup L G)
    (φ : ContinuousMonoidHom Γ G) : ∃! φ' : ContinuousMonoidHom Γ' G, ∀ γ, φ' (ψ γ) = φ γ := by
  have hfin := hG.1
  let M : Subgroup Γ := φ.toMonoidHom.ker
  have hMo : IsOpen (M : Set Γ) := (isOpen_discrete ({1} : Set G)).preimage φ.continuous_toFun
  have hML : IsLIndex L M := by
    rw [← isLGroup_quotient_iff]
    exact hG.of_injective (QuotientGroup.kerLift φ.toMonoidHom) (QuotientGroup.kerLift_injective _)
  obtain ⟨M', hM', hM'o, hM'L, hcomap⟩ := exists_comap_eq_of_bijective_proLMap hb (MonoidHom.normal_ker _) hMo hML
  have hle : proLKernel L Γ' ≤ M' := proLKernel_le hM' hM'o hM'L
  let q : Γ ⧸ M →* Γ' ⧸ M' := QuotientGroup.map M M' ψ hcomap.ge
  have hq : Function.Bijective q := by
    constructor
    · refine (injective_iff_map_eq_one q).2 fun a ha ↦ ?_
      induction a using QuotientGroup.induction_on with
      | H γ =>
        refine (QuotientGroup.eq_one_iff γ).2 (hcomap.le ?_)
        exact (QuotientGroup.eq_one_iff (ψ γ)).1 ha
    · intro a
      induction a using QuotientGroup.induction_on with
      | H γ' =>
        obtain ⟨γ, hγ⟩ := exists_inv_mul_mem_of_surjective_proLMap hb.2 γ'
        exact ⟨QuotientGroup.mk γ, QuotientGroup.eq.2 (hle hγ)⟩
  let e : Γ ⧸ M ≃* Γ' ⧸ M' := MulEquiv.ofBijective q hq
  let φ' : Γ' →* G := ((QuotientGroup.kerLift φ.toMonoidHom).comp e.symm.toMonoidHom).comp (QuotientGroup.mk' M')
  have hφ' (γ : Γ) : φ' (ψ γ) = φ γ := by
    have h₁ : e.symm (QuotientGroup.mk (ψ γ)) = QuotientGroup.mk γ := e.symm_apply_eq.2 rfl
    change QuotientGroup.kerLift φ.toMonoidHom (e.symm (QuotientGroup.mk (ψ γ))) = _
    rw [h₁]
    rfl
  have hc : Continuous φ' := by
    refine continuous_of_continuousAt_one φ' ?_
    rw [ContinuousAt, map_one, nhds_discrete G, Filter.tendsto_pure]
    refine Filter.mem_of_superset (hM'o.mem_nhds M'.one_mem) fun x hx ↦ ?_
    change QuotientGroup.kerLift φ.toMonoidHom (e.symm (QuotientGroup.mk x)) = 1
    rw [(QuotientGroup.eq_one_iff x).2 hx, map_one, map_one]
  refine ⟨⟨φ', hc⟩, hφ', fun χ hχ ↦ ?_⟩
  ext γ'
  obtain ⟨γ, hγ⟩ := exists_inv_mul_mem_of_surjective_proLMap hb.2 γ'
  have h₁ : χ ((ψ γ)⁻¹ * γ') = 1 := proLKernel_le_ker hG χ.toMonoidHom χ.continuous_toFun hγ
  have h₂ : φ' ((ψ γ)⁻¹ * γ') = 1 := proLKernel_le_ker hG φ' hc hγ
  have h₃ : χ γ' = χ (ψ γ) := by
    rw [← mul_inv_cancel_left (ψ γ) γ', map_mul, h₁, mul_one]
  have h₄ : φ' γ' = φ' (ψ γ) := by
    rw [← mul_inv_cancel_left (ψ γ) γ', map_mul, h₂, mul_one]
  change χ γ' = φ' γ'
  rw [h₃, h₄, hχ, hφ']

include hb in
omit [IsTopologicalGroup Γ] [CompactSpace Γ] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [T2Space Γ'] in
/-- If `Γ^L → Γ'^L` is injective, an element of `Γ` whose image is in the kernel of `Γ' → Γ'^L` is in the kernel of `Γ → Γ^L`. -/
lemma mem_proLKernel_iff_of_bijective_proLMap (γ : Γ) : ψ γ ∈ proLKernel L Γ' ↔ γ ∈ proLKernel L Γ := by
  refine ⟨fun h ↦ (QuotientGroup.eq_one_iff γ).1 (hb.1 ?_), fun h ↦ proLKernel_le_comap L ψ hψ h⟩
  rw [map_one]
  exact (QuotientGroup.eq_one_iff (ψ γ)).2 h

variable {g n : ℕ} {x y : Fin g → Γ} {σ : Fin n → Γ}

include hb in
/-- If `Γ^L → Γ'^L` is bijective, a presentation of `Γ^L` as a pro-`L` surface group gives one of `Γ'^L`. -/
theorem IsProLSurfaceGroup.map_of_bijective_proLMap (h : IsProLSurfaceGroup.{w} L x y σ) : IsProLSurfaceGroup.{w} L (ψ ∘ x) (ψ ∘ y) (ψ ∘ σ) := by
  refine ⟨?_, fun G _ _ _ hG ↦ ⟨fun φ χ hx hy hσ ↦ ?_, fun x' y' σ' hw ↦ ?_⟩⟩
  · rw [← map_surfaceWord]
    exact (mem_proLKernel_iff_of_bijective_proLMap hb _).2 h.1
  · let φ₀ : ContinuousMonoidHom Γ G := ⟨φ.toMonoidHom.comp ψ, φ.continuous_toFun.comp hψ⟩
    let χ₀ : ContinuousMonoidHom Γ G := ⟨χ.toMonoidHom.comp ψ, χ.continuous_toFun.comp hψ⟩
    have h₁ : φ₀ = χ₀ := (h.2 G hG).1 φ₀ χ₀ hx hy hσ
    obtain ⟨_, -, huniq⟩ := existsUnique_comp_eq_of_bijective_proLMap hb hG φ₀
    exact (huniq φ fun _ ↦ rfl).trans (huniq χ fun γ ↦ (DFunLike.congr_fun h₁ γ).symm).symm
  · obtain ⟨φ, hx, hy, hσ⟩ := (h.2 G hG).2 x' y' σ' hw
    obtain ⟨φ', hφ', -⟩ := existsUnique_comp_eq_of_bijective_proLMap hb hG φ
    exact ⟨φ', hx ▸ funext fun i ↦ hφ' _, hy ▸ funext fun i ↦ hφ' _, hσ ▸ funext fun i ↦ hφ' _⟩

include hb in
/-- If `Γ^L → Γ'^L` is bijective, a presentation of `Γ'^L` by elements which come from `Γ` gives a presentation of `Γ^L`. -/
theorem IsProLSurfaceGroup.of_map_of_bijective_proLMap (h : IsProLSurfaceGroup.{w} L (ψ ∘ x) (ψ ∘ y) (ψ ∘ σ)) : IsProLSurfaceGroup.{w} L x y σ := by
  refine ⟨?_, fun G _ _ _ hG ↦ ⟨fun φ χ hx hy hσ ↦ ?_, fun x' y' σ' hw ↦ ?_⟩⟩
  · rw [← mem_proLKernel_iff_of_bijective_proLMap hb, map_surfaceWord]
    exact h.1
  · obtain ⟨φ', hφ', -⟩ := existsUnique_comp_eq_of_bijective_proLMap hb hG φ
    obtain ⟨χ', hχ', -⟩ := existsUnique_comp_eq_of_bijective_proLMap hb hG χ
    have h₁ : φ' = χ' := (h.2 G hG).1 φ' χ' (funext fun i ↦ (hφ' _).trans ((congrFun hx i).trans (hχ' _).symm))
      (funext fun i ↦ (hφ' _).trans ((congrFun hy i).trans (hχ' _).symm)) (funext fun i ↦ (hφ' _).trans ((congrFun hσ i).trans (hχ' _).symm))
    ext γ
    rw [← hφ', ← hχ', h₁]
  · obtain ⟨φ', hx, hy, hσ⟩ := (h.2 G hG).2 x' y' σ' hw
    exact ⟨⟨φ'.toMonoidHom.comp ψ, φ'.continuous_toFun.comp hψ⟩, hx, hy, hσ⟩

include hb in
/-- If `Γ^L → Γ'^L` is bijective, two subgroups of `Γ` have the same image in `Γ^L` as soon as their images in `Γ'` have the same image in `Γ'^L`. -/
theorem topologicalClosure_sup_proLKernel_eq_of_map {B B' : Subgroup Γ}
    (h : (B.map ψ ⊔ proLKernel L Γ').topologicalClosure = (B'.map ψ ⊔ proLKernel L Γ').topologicalClosure) :
    (B ⊔ proLKernel L Γ).topologicalClosure = (B' ⊔ proLKernel L Γ).topologicalClosure := by
  rw [topologicalClosure_sup_proLKernel_eq_iff] at h ⊢
  intro M hM ho hL
  obtain ⟨M', hM', ho', hL', rfl⟩ := exists_comap_eq_of_bijective_proLMap hb hM ho hL
  have key (B : Subgroup Γ) : B ⊔ M'.comap ψ = (B.map ψ ⊔ M').comap ψ := by
    refine le_antisymm (sup_le (fun γ hγ ↦ Subgroup.mem_sup_left ⟨γ, hγ, rfl⟩) fun γ hγ ↦ Subgroup.mem_sup_right hγ) fun γ hγ ↦ ?_
    obtain ⟨_, ⟨b, hb', rfl⟩, m, hm, hbm⟩ := Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_comap.1 hγ)
    rw [← mul_inv_cancel_left b γ]
    refine mul_mem (Subgroup.mem_sup_left hb') (Subgroup.mem_sup_right ?_)
    rw [Subgroup.mem_comap, map_mul, map_inv, ← hbm, inv_mul_cancel_left]
    exact hm
  rw [key, key, h M' hM' ho' hL']

omit [CompactSpace Γ] [T2Space Γ'] in
/-- If two subgroups of `Γ` have the same image in `Γ^L`, then their images in `Γ'` have the same image in `Γ'^L`. -/
theorem topologicalClosure_map_sup_proLKernel_eq (hψ : Continuous ψ) {B B' : Subgroup Γ}
    (h : (B ⊔ proLKernel L Γ).topologicalClosure = (B' ⊔ proLKernel L Γ).topologicalClosure) [CompactSpace Γ] :
    (B.map ψ ⊔ proLKernel L Γ').topologicalClosure = (B'.map ψ ⊔ proLKernel L Γ').topologicalClosure := by
  rw [topologicalClosure_sup_proLKernel_eq_iff] at h ⊢
  intro M' hM' ho' hL'
  have h₁ := h (M'.comap ψ) inferInstance (ho'.preimage hψ) (hL'.comap ψ)
  have key (B : Subgroup Γ) : B.map ψ ⊔ M' = (B ⊔ M'.comap ψ).map ψ ⊔ M' := by
    refine le_antisymm (sup_le_sup_right (Subgroup.map_mono le_sup_left) M') (sup_le ?_ le_sup_right)
    rw [Subgroup.map_sup]
    exact sup_le le_sup_left ((Subgroup.map_comap_le ψ M').trans le_sup_right)
  rw [key B, key B', h₁]

end Map

section Two

variable {L : Set ℕ} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {Γ₁ : Type*} [Group Γ₁]
  [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁] [CompactSpace Γ₁] {Γ₂ : Type*} [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂] [CompactSpace Γ₂]
  {ψ₁ : Γ₁ →* Γ} {hψ₁ : Continuous ψ₁} (hb₁ : Function.Bijective (proLMap L ψ₁ hψ₁)) {ψ₂ : Γ₂ →* Γ} {hψ₂ : Continuous ψ₂}
  (hb₂ : Function.Bijective (proLMap L ψ₂ hψ₂)) {g n : ℕ}

/-- A subgroup conjugated by `γ ν`, with `ν` in a normal subgroup `N`, has the same image modulo `N` as the subgroup conjugated by `γ`. -/
lemma conj_mul_sup_eq {Γ : Type*} [Group Γ] (H N : Subgroup Γ) [N.Normal] (γ : Γ) {ν : Γ} (hν : ν ∈ N) :
    MulAut.conj (γ * ν) • H ⊔ N = MulAut.conj γ • H ⊔ N := by
  have hmem (z : Γ) (hz : z ∈ N) : (QuotientGroup.mk z : Γ ⧸ N) = 1 := (QuotientGroup.eq_one_iff z).2 hz
  have key (h : Γ) : (γ * h * γ⁻¹)⁻¹ * (γ * ν * h * (γ * ν)⁻¹) ∈ N := by
    rw [← QuotientGroup.eq]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmem ν hν, mul_one]
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨h, hh, rfl⟩
    change γ * ν * h * (γ * ν)⁻¹ ∈ _
    rw [← mul_inv_cancel_left (γ * h * γ⁻¹) (γ * ν * h * (γ * ν)⁻¹)]
    exact mul_mem (Subgroup.mem_sup_left ⟨h, hh, rfl⟩) (Subgroup.mem_sup_right (key h))
  · rintro _ ⟨h, hh, rfl⟩
    change γ * h * γ⁻¹ ∈ _
    have h₁ : γ * h * γ⁻¹ = γ * ν * h * (γ * ν)⁻¹ * ((γ * h * γ⁻¹)⁻¹ * (γ * ν * h * (γ * ν)⁻¹))⁻¹ := by group
    rw [h₁]
    exact mul_mem (Subgroup.mem_sup_left ⟨h, hh, rfl⟩) (Subgroup.mem_sup_right (inv_mem (key h)))

include hb₁ hb₂ in
/-- Let `Γ₁ → Γ ← Γ₂` be homomorphisms of profinite groups which give isomorphisms `Γ₁^L ≅ Γ^L ≅ Γ₂^L`. If `x, y, σ` present `Γ₁^L` as a pro-`L` surface group, and `x', y', σ'`
have the same images in `Γ^L`, then they present `Γ₂^L`. -/
theorem IsProLSurfaceGroup.of_inv_mul_mem_proLKernel {x y : Fin g → Γ₁} {σ : Fin n → Γ₁} (h : IsProLSurfaceGroup.{w} L x y σ) {x' y' : Fin g → Γ₂} {σ' : Fin n → Γ₂}
    (hx' : ∀ i, (ψ₂ (x' i))⁻¹ * ψ₁ (x i) ∈ proLKernel L Γ) (hy' : ∀ i, (ψ₂ (y' i))⁻¹ * ψ₁ (y i) ∈ proLKernel L Γ)
    (hσ' : ∀ i, (ψ₂ (σ' i))⁻¹ * ψ₁ (σ i) ∈ proLKernel L Γ) : IsProLSurfaceGroup.{w} L x' y' σ' := by
  have heq {a b : Γ} (hab : a⁻¹ * b ∈ proLKernel L Γ) : (QuotientGroup.mk a : ProLQuotient L Γ) = QuotientGroup.mk b := QuotientGroup.eq.2 hab
  have hφ {G : Type w} [Group G] [TopologicalSpace G] [DiscreteTopology G] (hG : IsLGroup L G) (φ : ContinuousMonoidHom Γ G) {a b : Γ}
      (hab : a⁻¹ * b ∈ proLKernel L Γ) : φ a = φ b := by
    have h₁ : φ (a⁻¹ * b) = 1 := proLKernel_le_ker hG φ.toMonoidHom φ.continuous_toFun hab
    rw [map_mul, map_inv, inv_mul_eq_one] at h₁
    exact h₁
  have h₁ := h.map_of_bijective_proLMap hb₁
  have h₂ : IsProLSurfaceGroup.{w} L (ψ₂ ∘ x') (ψ₂ ∘ y') (ψ₂ ∘ σ') := by
    refine ⟨?_, fun G _ _ _ hG ↦ ⟨fun φ χ hx hy hσ ↦ ?_, fun a b c hw ↦ ?_⟩⟩
    · have h₃ := (QuotientGroup.eq_one_iff (N := proLKernel L Γ) _).2 h₁.1
      refine (QuotientGroup.eq_one_iff (N := proLKernel L Γ) _).1 (Eq.trans ?_ h₃)
      change QuotientGroup.mk' (proLKernel L Γ) _ = QuotientGroup.mk' (proLKernel L Γ) _
      rw [map_surfaceWord, map_surfaceWord]
      exact congr (congr (congrArg surfaceWord (funext fun i ↦ heq (hx' i))) (funext fun i ↦ heq (hy' i))) (funext fun i ↦ heq (hσ' i))
    · refine (h₁.2 G hG).1 φ χ (funext fun i ↦ ?_) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · exact (hφ hG φ (hx' i)).symm.trans ((congrFun hx i).trans (hφ hG χ (hx' i)))
      · exact (hφ hG φ (hy' i)).symm.trans ((congrFun hy i).trans (hφ hG χ (hy' i)))
      · exact (hφ hG φ (hσ' i)).symm.trans ((congrFun hσ i).trans (hφ hG χ (hσ' i)))
    · obtain ⟨φ, hx, hy, hσ⟩ := (h₁.2 G hG).2 a b c hw
      exact ⟨φ, funext fun i ↦ (hφ hG φ (hx' i)).trans (congrFun hx i), funext fun i ↦ (hφ hG φ (hy' i)).trans (congrFun hy i),
        funext fun i ↦ (hφ hG φ (hσ' i)).trans (congrFun hσ i)⟩
  exact h₂.of_map_of_bijective_proLMap hb₂

include hb₁ hb₂ in
/-- **The group theory of XIII.2.12 in characteristic `p`.** Let `Γ₁ → Γ ← Γ₂` be homomorphisms of profinite groups which give isomorphisms `Γ₁^L ≅ Γ^L ≅ Γ₂^L`. Suppose that
`x, y, σ` present `Γ₁^L` as a pro-`L` surface group, and that `σⱼ` generates the image of a subgroup `Hⱼ` of `Γ₁` in `Γ₁^L`. Let `Hⱼ'` be a subgroup of `Γ₂`, whose image in
`Γ` is conjugate to the image of `Hⱼ`. Then some `x', y', σ'` present `Γ₂^L`, and `σⱼ'` generates the image of a conjugate of `Hⱼ'`. -/
theorem exists_isProLSurfaceGroup_of_bijective_proLMap {x y : Fin g → Γ₁} {σ : Fin n → Γ₁} (h : IsProLSurfaceGroup.{w} L x y σ) {H : Fin n → Subgroup Γ₁}
    (hH : ∀ j, (H j ⊔ proLKernel L Γ₁).topologicalClosure = (Subgroup.zpowers (σ j) ⊔ proLKernel L Γ₁).topologicalClosure) {H' : Fin n → Subgroup Γ₂}
    (hH' : ∀ j, ∃ γ : Γ, MulAut.conj γ • (H' j).map ψ₂ = (H j).map ψ₁) :
    ∃ (x' y' : Fin g → Γ₂) (σ' : Fin n → Γ₂), IsProLSurfaceGroup.{w} L x' y' σ' ∧ ∀ j, ∃ γ : Γ₂,
      (MulAut.conj γ • H' j ⊔ proLKernel L Γ₂).topologicalClosure = (Subgroup.zpowers (σ' j) ⊔ proLKernel L Γ₂).topologicalClosure := by
  choose x' hx' using fun i ↦ exists_inv_mul_mem_of_surjective_proLMap hb₂.2 (ψ₁ (x i))
  choose y' hy' using fun i ↦ exists_inv_mul_mem_of_surjective_proLMap hb₂.2 (ψ₁ (y i))
  choose σ' hσ' using fun i ↦ exists_inv_mul_mem_of_surjective_proLMap hb₂.2 (ψ₁ (σ i))
  refine ⟨x', y', σ', h.of_inv_mul_mem_proLKernel hb₁ hb₂ hx' hy' hσ', fun j ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hH' j
  obtain ⟨γ₂, hγ₂⟩ := exists_inv_mul_mem_of_surjective_proLMap hb₂.2 γ
  refine ⟨γ₂, topologicalClosure_sup_proLKernel_eq_of_map hb₂ ?_⟩
  have e₁ : (MulAut.conj γ₂ • H' j).map ψ₂ = MulAut.conj (ψ₂ γ₂) • (H' j).map ψ₂ := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨ψ₂ a, ⟨a, ha, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, by simp⟩
  have e₂ : MulAut.conj (ψ₂ γ₂) • (H' j).map ψ₂ ⊔ proLKernel L Γ = (H j).map ψ₁ ⊔ proLKernel L Γ := by
    rw [← hγ, ← conj_mul_sup_eq _ _ _ hγ₂, mul_inv_cancel_left]
  have e₃ : (Subgroup.zpowers (σ' j)).map ψ₂ ⊔ proLKernel L Γ = (Subgroup.zpowers (σ j)).map ψ₁ ⊔ proLKernel L Γ := by
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rw [Subgroup.zpowers_le]
      have h₃ : ψ₂ (σ' j) = ψ₁ (σ j) * ((ψ₂ (σ' j))⁻¹ * ψ₁ (σ j))⁻¹ := by group
      rw [h₃]
      exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_right (inv_mem (hσ' j)))
    · rw [Subgroup.zpowers_le, ← mul_inv_cancel_left (ψ₂ (σ' j)) (ψ₁ (σ j))]
      exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_right (hσ' j))
  rw [e₁, e₂, e₃]
  exact topologicalClosure_map_sup_proLKernel_eq hψ₁ (hH j)

end Two

end SGA.SGA1.ExposeXIII
