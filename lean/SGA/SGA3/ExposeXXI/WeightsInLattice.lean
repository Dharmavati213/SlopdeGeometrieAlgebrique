/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SemisimpleProducts

/-!
# SGA 3, Exposé XXI, 6.6.9: when does `M` contain the weights?

In SGA, `Λ(𝓡) ⊂ V(R)` and `Λ(𝓡) ∩ M = V(R) ∩ M` (6.6.8). So "`M ⊃ Λ(𝓡)`" says that the map
`r : V(R) ∩ M → Λ(𝓡)`, `x ↦ (u ↦ (x, u))`, is onto (it is always injective). Here `Λ(𝓡)` is the dual
of `Γ₀(R^*)` and `V(R) ∩ M` is the saturation of `Γ₀(R)`.

* `isSimplyConnected_ss_iff_surjective`: `M ⊃ Λ(𝓡)` if and only if `ss(𝓡)` is simply connected.
* `subsingleton_nGroup_of_surjective`: if `M ⊃ Λ(𝓡)` then `N(𝓡) = 0`.
* `nonempty_equiv_prodDatum_of_surjective` (6.6.9, "sufficient"): if `M ⊃ Λ(𝓡)`, then `𝓡` is the
  product of the simply connected datum `ss(𝓡)` and the trivial datum `corad(𝓡)`.
* `surjective_satToWeights_of_prodDatum` (6.6.9, "necessary").
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

variable (P) in
/-- The map `r : V(R) ∩ M → Λ(𝓡)`. -/
noncomputable abbrev satToWeights : saturation (P.rootSpan ℤ) →ₗ[ℤ] Module.Dual ℤ (P.corootSpan ℤ) :=
  toWeights P ∘ₗ (saturation (P.rootSpan ℤ)).subtype

variable (P) in
/-- Its transpose `ρ : Γ₀(R^*) → Hom(V(R) ∩ M, ℤ)`. -/
noncomputable abbrev corootsToSatDual :
    P.corootSpan ℤ →ₗ[ℤ] Module.Dual ℤ (saturation (P.rootSpan ℤ)) :=
  (satToWeights P).dualMap ∘ₗ Module.Dual.eval ℤ (P.corootSpan ℤ)

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
lemma corootsToSatDual_apply (u : P.corootSpan ℤ) (s : saturation (P.rootSpan ℤ)) :
    corootsToSatDual P u s = P.toLinearMap (s : M) (u : M') := rfl

omit [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
lemma injective_satToWeights : Function.Injective (satToWeights P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  refine Subtype.ext (eq_zero_of_mem_saturation_of_mem_coradical s.2 ?_)
  rw [← ker_toWeights]
  exact hs

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
lemma injective_corootsToSatDual : Function.Injective (corootsToSatDual P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  refine Subtype.ext (eq_zero_of_mem_coradical_of_mem_rootSpan P.flip (mem_coradical.mpr fun i ↦ ?_) u.2)
  exact LinearMap.congr_fun hu ⟨P.root i, le_saturation _ (Submodule.subset_span ⟨i, rfl⟩)⟩

omit [Module.Finite ℤ M'] in
/-- `r` is onto if and only if its transpose `ρ` is. -/
theorem surjective_satToWeights_iff :
    Function.Surjective (satToWeights P) ↔ Function.Surjective (corootsToSatDual P) := by
  constructor
  · intro h
    let e := LinearEquiv.ofBijective (satToWeights P) ⟨injective_satToWeights, h⟩
    have : corootsToSatDual P = e.dualMap.toLinearMap ∘ₗ (Module.evalEquiv ℤ (P.corootSpan ℤ)).toLinearMap :=
      rfl
    rw [this]
    exact e.dualMap.surjective.comp (Module.evalEquiv ℤ _).surjective
  · intro h
    let e := LinearEquiv.ofBijective (corootsToSatDual P) ⟨injective_corootsToSatDual, h⟩
    have : satToWeights P = e.dualMap.toLinearMap ∘ₗ
        (Module.evalEquiv ℤ (saturation (P.rootSpan ℤ))).toLinearMap :=
      LinearMap.ext fun s ↦ LinearMap.ext fun u ↦ rfl
    rw [this]
    exact e.dualMap.surjective.comp (Module.evalEquiv ℤ _).surjective

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- `Γ₀` of the coroots of `ss(𝓡)` is the image of `ρ`. -/
lemma corootSpan_ss : (ss P).corootSpan ℤ = LinearMap.range (corootsToSatDual P) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨P.coroot i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  · rintro _ ⟨⟨u, hu⟩, rfl⟩
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact (map_zero (corootsToSatDual P)) ▸ Submodule.zero_mem _
    | add u v hu hv hu' hv' =>
      have e : corootsToSatDual P ⟨u + v, add_mem hu hv⟩ =
          corootsToSatDual P ⟨u, hu⟩ + corootsToSatDual P ⟨v, hv⟩ := by
        rw [← map_add]
        rfl
      rw [e]
      exact add_mem hu' hv'
    | smul a u hu hu' =>
      have e : corootsToSatDual P ⟨a • u, Submodule.smul_mem _ a hu⟩ =
          a • corootsToSatDual P ⟨u, hu⟩ := by
        rw [← map_smul]
        rfl
      rw [e]
      exact Submodule.smul_mem _ a hu'

omit [Module.Finite ℤ M'] in
/-- **XXI.6.6.9**, reformulated: `M ⊃ Λ(𝓡)`, i.e. `V(R) ∩ M → Λ(𝓡)` is onto, if and only if `ss(𝓡)`
is simply connected. -/
theorem isSimplyConnected_ss_iff_surjective :
    IsSimplyConnected (ss P) ↔ Function.Surjective (satToWeights P) := by
  rw [surjective_satToWeights_iff, IsSimplyConnected, corootSpan_ss, LinearMap.range_eq_top]

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- If `M ⊃ Λ(𝓡)`, then `N(𝓡) = 0`: every `x ∈ M` is in `(V(R) ∩ M) + ⋂_α Ker(α^*)`. -/
theorem subsingleton_nGroup_of_surjective (h : Function.Surjective (satToWeights P)) :
    Subsingleton (nGroup P) := by
  rw [Submodule.Quotient.subsingleton_iff]
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  obtain ⟨s, hs⟩ := h (toWeights P x)
  have hd : x - s ∈ coradical P := by
    rw [← ker_toWeights, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hs.symm
  have : x = s + (x - s) := by abel
  rw [this]
  exact Submodule.add_mem_sup s.2 hd

/-- **XXI.6.6.9**, "sufficient": if `M ⊃ Λ(𝓡)`, then `𝓡` is the product of a simply connected datum,
`ss(𝓡)`, and a trivial datum, `corad(𝓡)`. -/
theorem nonempty_equiv_prodDatum_of_surjective (h : Function.Surjective (satToWeights P)) :
    IsSimplyConnected (ss P) ∧ Nonempty (RootPairing.Equiv (prodDatum (ss P) (corad P)) P) :=
  ⟨isSimplyConnected_ss_iff_surjective.mpr h,
    nonempty_equiv_prodDatum_of_subsingleton_nGroup (subsingleton_nGroup_of_surjective h)⟩

omit [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- **XXI.6.6.9**, "necessary": if `𝓡` is isomorphic (by a morphism bijective on `M`) to the product of
a simply connected datum and a trivial datum, then `M ⊃ Λ(𝓡)`. -/
theorem surjective_satToWeights_of_prodDatum {ι₁ ι₂ M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁]
    [AddCommGroup N₁] [AddCommGroup M₂] [AddCommGroup N₂] {S : RootDatum ι₁ M₁ N₁}
    {T : RootDatum ι₂ M₂ N₂} [IsEmpty ι₂] [Finite ι₁] [Module.Free ℤ M₁] [Module.Finite ℤ M₁]
    [Module.Free ℤ N₁] [Module.Finite ℤ N₁] (hS : IsSimplyConnected S)
    (f : RootPairing.Hom (prodDatum S T) P) (hf : Function.Bijective f.weightMap) :
    Function.Surjective (satToWeights P) := by
  have hg := coweightMap_bijective f hf
  let g := LinearEquiv.ofBijective f.coweightMap hg
  have hcor (j : ι) : f.coweightMap (P.coroot j) = (prodDatum S T).coroot (f.indexEquiv.symm j) :=
    RootPairing.Hom.coroot_coweightMap_apply (prodDatum S T) P j f
  -- `ᵗf` maps `Γ₀(R^*)` into `N_S × 0`
  have hsnd (u : M') (hu : u ∈ P.corootSpan ℤ) : (f.coweightMap u).2 = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      rw [hcor]
      rcases f.indexEquiv.symm j with i | i
      · rfl
      · exact isEmptyElim i
    | zero => rw [map_zero]; rfl
    | add u v _ _ hu hv => rw [map_add, Prod.snd_add, hu, hv, add_zero]
    | smul a u _ hu => rw [map_smul, Prod.smul_snd, hu, smul_zero]
  -- the inverse on `N_S × 0` lands in `Γ₀(R^*)`
  let ge : N₁ →ₗ[ℤ] M' := g.symm.toLinearMap ∘ₗ LinearMap.inl ℤ N₁ N₂
  have hge (c : N₁) : ge c ∈ P.corootSpan ℤ := by
    have hc : c ∈ S.corootSpan ℤ := by rw [show S.corootSpan ℤ = ⊤ from hS]; trivial
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨i, rfl⟩ := hc
      have : ge (S.coroot i) = P.coroot (f.indexEquiv (Sum.inl i)) := by
        change g.symm (S.coroot i, 0) = _
        rw [LinearEquiv.symm_apply_eq]
        change ((S.coroot i, 0) : N₁ × N₂) = f.coweightMap _
        rw [hcor, Equiv.symm_apply_apply]
        rfl
      rw [this]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add c d _ _ hc hd => rw [map_add]; exact Submodule.add_mem _ hc hd
    | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ a hc
  -- `S` is semisimple
  have hSs : IsSemisimple S := isSemisimple_flip_iff.mp (IsAdjoint.isSemisimple hS)
  intro l
  let μ : N₁ →ₗ[ℤ] ℤ := l ∘ₗ LinearMap.codRestrict _ ge hge
  let a : M₁ := S.toPerfPair.symm μ
  have ha (c : N₁) : S.toLinearMap a c = μ c := by
    change S.toPerfPair a c = _
    rw [LinearEquiv.apply_symm_apply]
  have hs : f.weightMap (a, 0) ∈ saturation (P.rootSpan ℤ) := by
    obtain ⟨n, hn, hna⟩ := hSs
    refine ⟨n, hn, ?_⟩
    rw [← map_zsmul, ← map_rootSpan f]
    refine Submodule.mem_map_of_mem ?_
    rw [rootSpan_prodDatum]
    exact ⟨by simpa using hna a, by simp⟩
  refine ⟨⟨_, hs⟩, LinearMap.ext fun ⟨u, hu⟩ ↦ ?_⟩
  change P.toLinearMap (f.weightMap (a, 0)) u = l ⟨u, hu⟩
  rw [hom_transpose]
  change S.toLinearMap a (f.coweightMap u).1 + T.toLinearMap 0 (f.coweightMap u).2 = _
  rw [map_zero, LinearMap.zero_apply, add_zero, ha]
  change l ⟨ge (f.coweightMap u).1, _⟩ = l ⟨u, hu⟩
  congr 2
  change g.symm ((f.coweightMap u).1, 0) = u
  rw [LinearEquiv.symm_apply_eq]
  change ((f.coweightMap u).1, 0) = f.coweightMap u
  exact Prod.ext rfl (hsnd u hu).symm

end SGA.SGA3.ExposeXXI
