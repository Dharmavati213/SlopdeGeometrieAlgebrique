/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.PiProducts
import SGA.SGA3.ExposeXXI.ProductWeylGroup

/-!
# SGA 3, Exposé XXI, 6.4.2: the Weyl group of a product of finitely many root data

The reflection of `∏ 𝓡_k` along a root of `𝓡_k` acts as `s_α` on the factor `k` and as the
identity on the others (`piDatum_reflection`). So `W(∏ 𝓡_k)` is the image of `∏ W(𝓡_k)` under
`(u_k) ↦ ∏ u_k` (`reflectionGroup_piDatum`), and `W(∏ 𝓡_k) ≃ ∏ W(𝓡_k)` (`reflectionGroupPiEquiv`).
`ProductWeylGroup` has the case of two factors.
-/

namespace SGA.SGA3.ExposeXXI

variable {K : Type*} [Fintype K] [DecidableEq K] {ι M N : K → Type*} [∀ k, AddCommGroup (M k)]
  [∀ k, AddCommGroup (N k)] (P : ∀ k, RootDatum (ι k) (M k) (N k))

omit [Fintype K] in
/-- For finitely many groups, the subgroups `A_k` placed in the factors generate `∏ A_k`. -/
lemma iSup_map_mulSingle_eq_pi [Finite K] {G : K → Type*} [∀ k, Group (G k)]
    (A : ∀ k, Subgroup (G k)) :
    ⨆ k, (A k).map (MonoidHom.mulSingle G k) = Subgroup.pi Set.univ A := by
  have := Fintype.ofFinite K
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rintro _ ⟨a, ha, rfl⟩ l -
    by_cases hlk : l = k
    · subst hlk
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
      exact ha
    · simp [Pi.mulSingle_eq_of_ne hlk]
  · intro x hx
    classical
    have key (s : Finset K) : (fun k ↦ if k ∈ s then x k else 1) ∈
        ⨆ k, (A k).map (MonoidHom.mulSingle G k) := by
      induction s using Finset.induction_on with
      | empty =>
        convert Subgroup.one_mem _
        simp
      | insert a s ha ih =>
        have e : (fun k ↦ if k ∈ insert a s then x k else 1) =
            Pi.mulSingle a (x a) * fun k ↦ if k ∈ s then x k else 1 := by
          funext k
          by_cases hk : k = a
          · subst hk
            simp [ha]
          · simp [hk]
        rw [e]
        exact Subgroup.mul_mem _
          (Subgroup.mem_iSup_of_mem a ⟨x a, hx a (Set.mem_univ a), rfl⟩) ih
    simpa using key Finset.univ

variable (M) in
/-- The homomorphism `(u_k) ↦ ∏ u_k` from `∏ Aut(M_k)` to `Aut(∏ M_k)`. -/
def piCongrHom : (∀ k, M k ≃ₗ[ℤ] M k) →* ((∀ k, M k) ≃ₗ[ℤ] (∀ k, M k)) where
  toFun f := LinearEquiv.piCongrRight f
  map_one' := LinearEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ rfl

omit [Fintype K] in
lemma piCongrHom_injective : Function.Injective (piCongrHom M) := by
  intro f g h
  funext k
  refine LinearEquiv.ext fun x ↦ ?_
  have := LinearEquiv.congr_fun h (Pi.single k x)
  have h2 := congrFun this k
  simpa [piCongrHom] using h2

/-- The reflection of `∏ 𝓡_k` along a root of `𝓡_k` is `s_α` on the factor `k`. -/
lemma piDatum_reflection (k : K) (i : ι k) :
    (piDatum P).reflection ⟨k, i⟩ = piCongrHom M (Pi.mulSingle k ((P k).reflection i)) := by
  refine LinearEquiv.ext fun x ↦ funext fun l ↦ ?_
  rw [RootPairing.reflection_apply]
  change (x - (piDatum P).toLinearMap x ((piDatum P).coroot ⟨k, i⟩) • (piDatum P).root ⟨k, i⟩) l = _
  rw [piDatum_toLinearMap, piDatum_root, piDatum_coroot,
    Finset.sum_eq_single k (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
  change x l - ((P k).toLinearMap (x k) (Pi.single k ((P k).coroot i) k)) •
      Pi.single k ((P k).root i) l =
        (Pi.mulSingle (M := fun k ↦ M k ≃ₗ[ℤ] M k) k ((P k).reflection i) l) (x l)
  by_cases hlk : l = k
  · subst hlk
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.mulSingle_eq_same, (P l).reflection_apply]
    rfl
  · rw [Pi.single_eq_of_ne hlk, smul_zero, sub_zero, Pi.mulSingle_eq_of_ne hlk]
    rfl

/-- **XXI.6.4.2**: the Weyl group of `∏ 𝓡_k` is the image of `∏ W(𝓡_k)` under `(u_k) ↦ ∏ u_k`. -/
theorem reflectionGroup_piDatum :
    reflectionGroup (piDatum P) =
      (Subgroup.pi Set.univ fun k ↦ reflectionGroup (P k)).map (piCongrHom M) := by
  have hrange : Set.range (piDatum P).reflection = piCongrHom M ''
      ⋃ k, MonoidHom.mulSingle (fun k ↦ M k ≃ₗ[ℤ] M k) k '' Set.range (P k).reflection := by
    ext w
    constructor
    · rintro ⟨⟨k, i⟩, rfl⟩
      exact ⟨_, Set.mem_iUnion.mpr ⟨k, _, ⟨i, rfl⟩, rfl⟩, (piDatum_reflection P k i).symm⟩
    · rintro ⟨_, hw, rfl⟩
      obtain ⟨k, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hw
      exact ⟨⟨k, i⟩, piDatum_reflection P k i⟩
  rw [reflectionGroup, hrange, ← MonoidHom.map_closure, Subgroup.closure_iUnion]
  simp_rw [← MonoidHom.map_closure]
  rw [iSup_map_mulSingle_eq_pi]
  rfl

/-- **XXI.6.4.2**: `W(∏ 𝓡_k) ≃ ∏ W(𝓡_k)`. -/
noncomputable def reflectionGroupPiEquiv :
    (Subgroup.pi Set.univ fun k ↦ reflectionGroup (P k)) ≃* reflectionGroup (piDatum P) :=
  ((Subgroup.pi Set.univ fun k ↦ reflectionGroup (P k)).equivMapOfInjective _
    piCongrHom_injective).trans (MulEquiv.subgroupCongr (reflectionGroup_piDatum P).symm)

end SGA.SGA3.ExposeXXI
