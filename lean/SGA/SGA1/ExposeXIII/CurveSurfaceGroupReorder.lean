/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupCompletion

/-!
# The order of the punctures in a surface group

In XIII.2.12 the relation is `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, where the `σⱼ` come in a given order. If we
change the order of the punctures, we can still find such generators: replace `σⱼ, σⱼ₊₁` by
`σⱼ σⱼ₊₁ σⱼ⁻¹, σⱼ`. The new generators are conjugates of the old ones.

* `exists_freeGroup_equiv_of_perm`: this change of generators, as an automorphism of a free group;
* `IsProLSurfaceGroup.reorder`: the same for the generators of a pro-`L` surface group.
-/

universe w

namespace SGA.SGA1.ExposeXIII

section Free

variable {ι : Type*} [DecidableEq ι]

/-- The automorphism of the free group which conjugates the generator `x` by the generator `y`. -/
def conjGenerator (x y : ι) (hxy : x ≠ y) : FreeGroup ι ≃* FreeGroup ι :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun i ↦ if i = x then
      FreeGroup.of y * FreeGroup.of x * (FreeGroup.of y)⁻¹ else FreeGroup.of i)
    (FreeGroup.lift fun i ↦ if i = x then
      (FreeGroup.of y)⁻¹ * FreeGroup.of x * FreeGroup.of y else FreeGroup.of i)
    (by
      ext i
      by_cases hi : i = x
      · subst hi
        simp [hxy.symm, mul_assoc]
      · simp [hi])
    (by
      ext i
      by_cases hi : i = x
      · subst hi
        simp [hxy.symm, mul_assoc]
      · simp [hi])

lemma conjGenerator_of_self (x y : ι) (hxy : x ≠ y) :
    conjGenerator x y hxy (FreeGroup.of x) =
      FreeGroup.of y * FreeGroup.of x * (FreeGroup.of y)⁻¹ := by
  simp [conjGenerator]

lemma conjGenerator_of_ne (x y : ι) (hxy : x ≠ y) {i : ι} (hi : i ≠ x) :
    conjGenerator x y hxy (FreeGroup.of i) = FreeGroup.of i := by
  simp [conjGenerator, hi]

/-- **Reordering a product of generators.** If `l'` is a permutation of the list `l` without
repetition, there is an automorphism of the free group which sends the product of the generators in
the order `l'` to their product in the order `l`, and each generator to one of its conjugates. -/
theorem exists_freeGroup_equiv_of_perm {l l' : List ι} (hl : l.Perm l') (hnd : l.Nodup) :
    ∃ θ : FreeGroup ι ≃* FreeGroup ι,
      (∀ i, ∃ g, θ (FreeGroup.of i) = g * FreeGroup.of i * g⁻¹) ∧
      (∀ i, i ∉ l → θ (FreeGroup.of i) = FreeGroup.of i) ∧
      θ (l'.map FreeGroup.of).prod = (l.map FreeGroup.of).prod := by
  induction hl with
  | nil => exact ⟨MulEquiv.refl _, fun i ↦ ⟨1, by simp⟩, fun _ _ ↦ rfl, rfl⟩
  | cons a h ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih (List.nodup_cons.mp hnd).2
    refine ⟨θ, h1, fun i hi ↦ h2 i fun h ↦ hi (List.mem_cons_of_mem _ h), ?_⟩
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, h3,
      h2 a (List.nodup_cons.mp hnd).1]
  | swap x y l =>
    have hy := List.nodup_cons.mp hnd
    have hx := List.nodup_cons.mp hy.2
    have hxy : x ≠ y := fun h ↦ hy.1 (h ▸ List.mem_cons_self)
    refine ⟨conjGenerator x y hxy, fun i ↦ ?_, fun i hi ↦ conjGenerator_of_ne x y hxy ?_, ?_⟩
    · by_cases hi : i = x
      · exact ⟨FreeGroup.of y, by rw [hi, conjGenerator_of_self]⟩
      · exact ⟨1, by rw [conjGenerator_of_ne x y hxy hi]; simp⟩
    · rintro rfl
      exact hi (List.mem_cons_of_mem _ List.mem_cons_self)
    · have hrest : ∀ (m : List ι), x ∉ m → conjGenerator x y hxy (m.map FreeGroup.of).prod =
          (m.map FreeGroup.of).prod := by
        intro m hm
        rw [map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun i hi ↦ conjGenerator_of_ne x y hxy ?_
        rintro rfl
        exact hm hi
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [conjGenerator_of_self, conjGenerator_of_ne x y hxy hxy.symm, hrest l hx.1]
      group
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨θ₁, a1, a2, a3⟩ := ih₁ hnd
    obtain ⟨θ₂, b1, b2, b3⟩ := ih₂ (h₁.nodup hnd)
    refine ⟨θ₂.trans θ₁, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨g, hg⟩ := b1 i
      obtain ⟨g', hg'⟩ := a1 i
      refine ⟨θ₁ g * g', ?_⟩
      rw [MulEquiv.trans_apply, hg, map_mul, map_mul, hg', map_inv]
      group
    · rw [MulEquiv.trans_apply, b2 i fun h ↦ hi (h₁.mem_iff.mpr h), a2 i hi]
    · rw [MulEquiv.trans_apply, b3, a3]

end Free

section Family

variable {n : ℕ} (θ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (π : Equiv.Perm (Fin n))
  {G G' : Type*} [Group G] [Group G']

/-- The new generators: the images of the letters `π j` by the automorphism `θ`, read in `G`. -/
def reorderFamily (τ : Fin n → G) : Fin n → G :=
  fun j ↦ FreeGroup.lift τ (θ (FreeGroup.of (π j)))

lemma lift_lift_equiv (θ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (τ : Fin n → G)
    (z : FreeGroup (Fin n)) :
    FreeGroup.lift (fun i ↦ FreeGroup.lift τ (θ (FreeGroup.of i))) z = FreeGroup.lift τ (θ z) := by
  have : FreeGroup.lift (fun i ↦ FreeGroup.lift τ (θ (FreeGroup.of i))) =
      (FreeGroup.lift τ).comp θ.toMonoidHom := by
    ext i
    simp
  rw [this]
  rfl

lemma prod_ofFn_eq_lift (τ : Fin n → G) (π' : Fin n → Fin n) :
    (List.ofFn fun j ↦ τ (π' j)).prod =
      FreeGroup.lift τ (((List.finRange n).map π').map FreeGroup.of).prod := by
  rw [map_list_prod, List.map_map, List.map_map, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp

lemma prod_ofFn_reorderFamily
    (hθ : θ (((List.finRange n).map π).map FreeGroup.of).prod =
      ((List.finRange n).map FreeGroup.of).prod) (τ : Fin n → G) :
    (List.ofFn (reorderFamily θ π τ)).prod = (List.ofFn τ).prod := by
  have h1 := prod_ofFn_eq_lift τ id
  rw [List.map_id] at h1
  change _ = (List.ofFn fun j ↦ τ (id j)).prod
  rw [h1, ← hθ, ← lift_lift_equiv, ← prod_ofFn_eq_lift]
  rfl

lemma comp_reorderFamily (f : G →* G') (τ : Fin n → G) :
    f ∘ reorderFamily θ π τ = reorderFamily θ π (f ∘ τ) := by
  funext j
  change f (FreeGroup.lift τ _) = FreeGroup.lift (f ∘ τ) _
  rw [← MonoidHom.comp_apply]
  congr 1
  ext i
  simp

lemma reorderFamily_injective : Function.Injective (reorderFamily (G := G) θ π) := by
  intro τ τ' hττ
  have h1 (z : FreeGroup (Fin n)) : FreeGroup.lift τ (θ z) = FreeGroup.lift τ' (θ z) := by
    rw [← lift_lift_equiv, ← lift_lift_equiv]
    congr 2
    funext i
    have := congrFun hττ (π.symm i)
    change FreeGroup.lift τ (θ (FreeGroup.of (π (π.symm i)))) =
      FreeGroup.lift τ' (θ (FreeGroup.of (π (π.symm i)))) at this
    rwa [Equiv.apply_symm_apply] at this
  funext i
  have := h1 (θ.symm (FreeGroup.of i))
  rwa [MulEquiv.apply_symm_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at this

lemma reorderFamily_surjective : Function.Surjective (reorderFamily (G := G) θ π) := by
  intro τ'
  refine ⟨fun i ↦ FreeGroup.lift (fun j ↦ τ' (π.symm j)) (θ.symm (FreeGroup.of i)), ?_⟩
  funext j
  change FreeGroup.lift _ (θ (FreeGroup.of (π j))) = τ' j
  rw [lift_lift_equiv θ.symm, MulEquiv.symm_apply_apply, FreeGroup.lift_apply_of,
    Equiv.symm_apply_apply]

end Family

/-- **The order of the punctures of a surface group can be changed.** If `x, y, σ` are generators of
a pro-`L` surface group, and `π` is a permutation of the indices, there are generators `x, y, σ'`,
where `σ'ⱼ` is a conjugate of `σ_{π j}`. -/
theorem IsProLSurfaceGroup.reorder {L : Set ℕ} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {g n : ℕ}
    {x y : Fin g → Γ} {σ : Fin n → Γ} (h : IsProLSurfaceGroup.{w} L x y σ)
    (π : Equiv.Perm (Fin n)) :
    ∃ σ' : Fin n → Γ, IsProLSurfaceGroup.{w} L x y σ' ∧ ∀ j, ∃ γ, σ' j = γ * σ (π j) * γ⁻¹ := by
  have hperm : (List.finRange n).Perm ((List.finRange n).map π) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      ((List.nodup_finRange n).map π.injective)).mpr fun i ↦ ?_
    simp only [List.mem_finRange, List.mem_map, true_and, true_iff]
    exact π.surjective i
  obtain ⟨θ, hconj, -, hθ⟩ := exists_freeGroup_equiv_of_perm hperm (List.nodup_finRange n)
  refine ⟨reorderFamily θ π σ, ⟨?_, fun G _ _ _ hG ↦ ⟨fun φ ψ hx hy hσ ↦ ?_,
    fun x' y' σ' hrel ↦ ?_⟩⟩, fun j ↦ ?_⟩
  · rw [surfaceWord, prod_ofFn_reorderFamily θ π hθ]
    exact h.1
  · refine (h.2 G hG).1 φ ψ hx hy (reorderFamily_injective θ π ?_)
    have h1 := comp_reorderFamily θ π (φ : Γ →* G) σ
    have h2 := comp_reorderFamily θ π (ψ : Γ →* G) σ
    exact h1.symm.trans (hσ.trans h2)
  · obtain ⟨τ, rfl⟩ := reorderFamily_surjective θ π σ'
    rw [surfaceWord, prod_ofFn_reorderFamily θ π hθ] at hrel
    obtain ⟨φ, h1, h2, h3⟩ := (h.2 G hG).2 x' y' τ hrel
    refine ⟨φ, h1, h2, ?_⟩
    rw [← h3]
    exact comp_reorderFamily θ π (φ : Γ →* G) σ
  · obtain ⟨z, hz⟩ := hconj (π j)
    refine ⟨FreeGroup.lift σ z, ?_⟩
    change FreeGroup.lift σ (θ (FreeGroup.of (π j))) = _
    rw [hz, map_mul, map_mul, map_inv, FreeGroup.lift_apply_of]

end SGA.SGA1.ExposeXIII
