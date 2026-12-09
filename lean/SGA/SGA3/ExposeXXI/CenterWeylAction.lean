/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.CenterDuality

/-!
# SGA 3, Exposé XXI, 6.6.10: `0 → Γ₀(R) → Λ(𝓡) → Z(𝓡) → 0` is a sequence of `W`-modules

An automorphism `u` of `𝓡` (for instance an element of `W`) acts on `Λ(𝓡) = Hom(Γ₀(R^*), ℤ)` by
`λ ↦ λ ∘ ᵗu` (`weightsAct`); this is a left action (`weightsAct_mul`, `weightsAct_one`). The map
`Γ₀(R) → Λ(𝓡)` is equivariant (`weightsAct_toWeights`), so the action passes to `Z(𝓡)`
(`zGroupAct`, with `zGroupAct_mkQ`).
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

/-- The transpose of an automorphism maps `Γ₀(R^*)` to itself. -/
lemma coweightMap_mem_corootSpan (u : P.Aut) {c : M'} (hc : c ∈ P.corootSpan ℤ) :
    u.toHom.coweightMap c ∈ P.corootSpan ℤ := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨j, rfl⟩ := hc
    rw [RootPairing.Hom.coroot_coweightMap_apply]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add c d _ _ hc hd => rw [map_add]; exact Submodule.add_mem _ hc hd
  | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ a hc

/-- An automorphism maps `Γ₀(R)` to itself. -/
lemma weightMap_mem_rootSpan (u : P.Aut) {x : M} (hx : x ∈ P.rootSpan ℤ) :
    u.toHom.weightMap x ∈ P.rootSpan ℤ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [RootPairing.Hom.root_weightMap_apply]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- **XXI.6.6.10**: the action of an automorphism `u` on `Λ(𝓡)`, `λ ↦ λ ∘ ᵗu`. -/
noncomputable def weightsAct (u : P.Aut) :
    Module.Dual ℤ (P.corootSpan ℤ) →ₗ[ℤ] Module.Dual ℤ (P.corootSpan ℤ) :=
  (u.toHom.coweightMap.restrict fun _ hc ↦ coweightMap_mem_corootSpan u hc).dualMap

lemma weightsAct_apply (u : P.Aut) (l : Module.Dual ℤ (P.corootSpan ℤ)) (c : P.corootSpan ℤ) :
    weightsAct u l c = l ⟨u.toHom.coweightMap c, coweightMap_mem_corootSpan u c.2⟩ := rfl

/-- `weightsAct` is a left action. -/
lemma weightsAct_mul (u v : P.Aut) : weightsAct (u * v) = weightsAct u ∘ₗ weightsAct v := by
  refine LinearMap.ext fun l ↦ LinearMap.ext fun c ↦ ?_
  rw [LinearMap.comp_apply, weightsAct_apply, weightsAct_apply, weightsAct_apply]
  congr 1

lemma weightsAct_one : weightsAct (1 : P.Aut) = LinearMap.id :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- **XXI.6.6.10**: `Γ₀(R) → Λ(𝓡)` (and even `M → Λ(𝓡)`) commutes with the automorphisms. -/
lemma weightsAct_toWeights (u : P.Aut) (x : M) :
    weightsAct u (toWeights P x) = toWeights P (u.toHom.weightMap x) :=
  LinearMap.ext fun c ↦ (hom_transpose u.toHom x c).symm

variable [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

/-- The image of `Γ₀(R)` in `Λ(𝓡)` is stable under the automorphisms. -/
lemma range_adToSc_le_comap (u : P.Aut) :
    LinearMap.range (adToSc P).weightMap ≤
      (LinearMap.range (adToSc P).weightMap).comap (weightsAct u) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨u.toHom.weightMap x, weightMap_mem_rootSpan u x.2⟩, ?_⟩
  change toWeights P (u.toHom.weightMap x) = weightsAct u (toWeights P x)
  rw [weightsAct_toWeights]

/-- **XXI.6.6.10**: the action of an automorphism on `Z(𝓡) = Λ(𝓡) / Γ₀(R)`. -/
noncomputable def zGroupAct (u : P.Aut) : zGroup P →ₗ[ℤ] zGroup P :=
  (LinearMap.range (adToSc P).weightMap).mapQ _ (weightsAct u) (range_adToSc_le_comap u)

/-- **XXI.6.6.10**: `Λ(𝓡) → Z(𝓡)` commutes with the automorphisms. -/
lemma zGroupAct_mkQ (u : P.Aut) (l : Module.Dual ℤ (P.corootSpan ℤ)) :
    zGroupAct u (Submodule.Quotient.mk l) = Submodule.Quotient.mk (weightsAct u l) := rfl

end SGA.SGA3.ExposeXXI
