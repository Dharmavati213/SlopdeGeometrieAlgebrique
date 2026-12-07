/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.StructureSheafCoherentStacksLocal

/-!
# Relations between vectors of sections of a coherent structure sheaf

If the relations between finitely many sections of `𝒪_X` are locally of finite type
(`HasLocallyFiniteRelations`), then so are the relations between finitely many vectors
`sᵢ = (sᵢₖ)ₖ` of sections (`HasLocallyFiniteRelations.matrix`): near a point of `W` there are
finitely many vectors `r_m` of sections such that, at every point `x`, the `c ∈ 𝒪_{X,x}^ι` with
`∑ᵢ cᵢ sᵢₖ = 0` for all `k` are the combinations of the germs of the `r_m`. The proof is by
induction on the number of components. Reference: J.-P. Serre, *Faisceaux algébriques cohérents*,
§2, no. 13.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X : LocallyRingedSpace.{0}}

/-- Relations between the vectors `sᵢ` for the components in a finite set `T`. -/
private theorem matrix_aux (hX : X.HasLocallyFiniteRelations) {W : Opens X} {x₀ : X} (hx₀ : x₀ ∈ W)
    {ι κ : Type} [Fintype ι] (s : ι → κ → X.presheaf.obj (op W)) (T : Finset κ) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W') (μ : Type) (_ : Fintype μ)
      (r : μ → ι → X.presheaf.obj (op W')),
      ∀ (x : X) (hx : x ∈ W') (c : ι → X.presheaf.stalk x),
        (∀ k ∈ T, ∑ i, c i * X.presheaf.germ W x (h hx) (s i k) = 0) ↔
          c ∈ Submodule.span (X.presheaf.stalk x)
            (Set.range fun m i ↦ X.presheaf.germ W' x hx (r m i)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨W, le_rfl, hx₀, ι, inferInstance, fun m i ↦ if m = i then 1 else 0, fun x hx c ↦ ?_⟩
    simp only [Finset.notMem_empty, false_imp_iff, implies_true, true_iff]
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c, funext fun i ↦ ?_⟩
    rw [Finset.sum_apply, Fintype.sum_eq_single i]
    · simp
    · intro m hm
      simp [hm]
  | insert k₀ T hk ih =>
    obtain ⟨W₁, hW₁, hx₁, μ, hμ, r, hr⟩ := ih
    let e := Fintype.equivFin μ
    -- the last component of the relations already found
    let u (m : μ) : X.presheaf.obj (op W₁) :=
      ∑ i, r m i * X.presheaf.map (homOfLE hW₁).op (s i k₀)
    obtain ⟨W₂, hW₂, hx₂, p, ρ, hρ⟩ := hX W₁ (Fintype.card μ) (fun j ↦ u (e.symm j)) x₀ hx₁
    let r' (n : Fin p) (i : ι) : X.presheaf.obj (op W₂) :=
      ∑ m, ρ n (e m) * X.presheaf.map (homOfLE hW₂).op (r m i)
    refine ⟨W₂, hW₂.trans hW₁, hx₂, Fin p, inferInstance, r', fun x hx c ↦ ?_⟩
    have hu (m : μ) : X.presheaf.germ W₁ x (hW₂ hx) (u m) =
        ∑ i, X.presheaf.germ W₁ x (hW₂ hx) (r m i) *
          X.presheaf.germ W x (hW₁ (hW₂ hx)) (s i k₀) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, TopCat.Presheaf.germ_res_apply]
    have hr' (n : Fin p) (i : ι) : X.presheaf.germ W₂ x hx (r' n i) =
        ∑ m, X.presheaf.germ W₂ x hx (ρ n (e m)) * X.presheaf.germ W₁ x (hW₂ hx) (r m i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, TopCat.Presheaf.germ_res_apply]
    -- a combination of the old relations is a relation for `k₀` iff its coefficients are relations
    have hswap (b : μ → X.presheaf.stalk x) :
        ∑ i, (∑ m, b m * X.presheaf.germ W₁ x (hW₂ hx) (r m i)) *
          X.presheaf.germ W x (hW₁ (hW₂ hx)) (s i k₀) =
        ∑ m, b m * X.presheaf.germ W₁ x (hW₂ hx) (u m) := by
      simp only [hu, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp only [Finset.mem_insert, forall_eq_or_imp]
    rw [hr x (hW₂ hx) c]
    constructor
    · rintro ⟨h₀, hc⟩
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hc
      have hb : (fun j ↦ b (e.symm j)) ∈ AnalyticGeometry.relationModule
          (fun j ↦ X.presheaf.germ W₁ x (hW₂ hx) (u (e.symm j))) := by
        rw [AnalyticGeometry.mem_relationModule,
          e.symm.sum_comp fun m ↦ b m * X.presheaf.germ W₁ x (hW₂ hx) (u m), ← hswap]
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h₀
        rw [Finset.sum_apply]
        rfl
      rw [hρ x hx] at hb
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hb
      refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a, funext fun i ↦ ?_⟩
      rw [Finset.sum_apply, Finset.sum_apply]
      have hbm (m : μ) : b m = ∑ n, a n * X.presheaf.germ W₂ x hx (ρ n (e m)) := by
        have := congrFun ha (e m)
        rw [Finset.sum_apply, Equiv.symm_apply_apply] at this
        exact this.symm
      simp only [Pi.smul_apply, smul_eq_mul, hr', hbm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    · intro hc
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hc
      let b (m : μ) : X.presheaf.stalk x := ∑ n, a n * X.presheaf.germ W₂ x hx (ρ n (e m))
      have hcb : (∑ n, a n • fun i ↦ X.presheaf.germ W₂ x hx (r' n i)) =
          fun i ↦ ∑ m, b m * X.presheaf.germ W₁ x (hW₂ hx) (r m i) := by
        funext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, hr', b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hcb]
      refine ⟨?_, ?_⟩
      · rw [hswap]
        have hb : (fun j ↦ b (e.symm j)) ∈ AnalyticGeometry.relationModule
            (fun j ↦ X.presheaf.germ W₁ x (hW₂ hx) (u (e.symm j))) := by
          rw [hρ x hx]
          refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a, funext fun j ↦ ?_⟩
          rw [Finset.sum_apply]
          simp [b]
        rw [AnalyticGeometry.mem_relationModule] at hb
        rw [← hb]
        exact (e.symm.sum_comp fun m ↦ b m * X.presheaf.germ W₁ x (hW₂ hx) (u m)).symm
      · refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b, funext fun i ↦ ?_⟩
        rw [Finset.sum_apply]
        rfl

/-- **Relations between vectors of sections are locally of finite type**, if those between sections
are. -/
theorem HasLocallyFiniteRelations.matrix (hX : X.HasLocallyFiniteRelations) {W : Opens X} {x₀ : X}
    (hx₀ : x₀ ∈ W) {ι κ : Type} [Fintype ι] [Finite κ] (s : ι → κ → X.presheaf.obj (op W)) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W') (μ : Type) (_ : Fintype μ)
      (r : μ → ι → X.presheaf.obj (op W')),
      ∀ (x : X) (hx : x ∈ W') (c : ι → X.presheaf.stalk x),
        (∀ k, ∑ i, c i * X.presheaf.germ W x (h hx) (s i k) = 0) ↔
          c ∈ Submodule.span (X.presheaf.stalk x)
            (Set.range fun m i ↦ X.presheaf.germ W' x hx (r m i)) := by
  have := Fintype.ofFinite κ
  obtain ⟨W', h, hx, μ, hμ, r, hr⟩ := matrix_aux hX hx₀ s Finset.univ
  refine ⟨W', h, hx, μ, hμ, r, fun x hx c ↦ ?_⟩
  rw [← hr x hx c]
  simp

end AlgebraicGeometry.LocallyRingedSpace
