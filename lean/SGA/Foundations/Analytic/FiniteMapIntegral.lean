/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapGrauert

/-!
# Sections on a finite analytic space are integral

Let `p : Y → X` be a finite map of analytic spaces, with `Y` Hausdorff. Every section `t` of `𝒪_Y` over `p⁻¹(W)` satisfies, near every
point of `W`, a monic equation with coefficients in `𝒪_X` (`exists_monic_section`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter

namespace AnalyticGeometry

open LocallyRingedSpace

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜]
  {X Y : LocallyRingedSpace.{0}} {s : X ⟶ specField 𝕜} {p : Y ⟶ X}

/-- The germs of a section at the points of a fibre satisfy a monic equation over the local ring of the base. -/
theorem exists_monic_fiberGerm (hX : IsAnalyticSpaceOver 𝕜 X s) (hY : IsAnalyticSpaceOver 𝕜 Y (p ≫ s))
    [T2Space Y.toPresheafedSpace] (hp : IsFiniteMap p) {W : Opens X}
    (t : Y.presheaf.obj (op ((Opens.map p.base).obj W))) (x : X) (hx : x ∈ W) :
    ∃ (m : ℕ) (c : Fin m → X.presheaf.stalk x),
      fiberGerm p hx t ^ m + ∑ i, LocallyRingedSpace.fiberHom p x (c i) * fiberGerm p hx t ^ (i : ℕ) = 0 := by
  obtain ⟨n, D, j, hj, ⟨d, rfl⟩, hs⟩ := hX.exists_isOpenImmersion x
  obtain ⟨Y', p', j', hj', H⟩ := exists_isOpenSquare p j
  have : T2Space Y'.toPresheafedSpace := hj'.base_open.isEmbedding.t2Space
  have hloc : IsLocalIsomorphism j' := fun y ↦ ⟨⊤, trivial, inferInstance⟩
  have hY' : IsAnalyticSpaceOver 𝕜 Y' (p' ≫ D.toSpecField) := by
    have h := hY.of_isLocalIsomorphism hloc
    rwa [← Category.assoc, ← H.w, Category.assoc, hs] at h
  have hfin : (LocallyRingedSpace.fiberHom p' d).Finite := hY'.finite_fiberHom d (H.finite_fiber (hp.2 (j.base d)))
  obtain ⟨q, hq, hq0⟩ := hfin.to_isIntegral (H.fiberMap d (fiberGerm p hx t))
  have hsurj : Function.Surjective (j.stalkMap d).hom := (ConcreteCategory.bijective_of_isIso (j.stalkMap d)).2
  choose c hc using fun i : Fin q.natDegree ↦ hsurj (q.coeff i)
  refine ⟨q.natDegree, c, (H.bijective_fiberMap d).1 ?_⟩
  rw [map_zero, map_add, map_pow, map_sum, ← hq0, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
    hq.coeff_natDegree, map_one, one_mul, add_comm, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, H.fiberMap_fiberHom, hc]

/-- **Sections on a finite analytic space are integral**: near every point of `W`, a section of `𝒪_Y` over `p⁻¹(W)` satisfies a monic
equation with coefficients in `𝒪_X`. -/
theorem exists_monic_section (hX : IsAnalyticSpaceOver 𝕜 X s) (hY : IsAnalyticSpaceOver 𝕜 Y (p ≫ s))
    [T2Space Y.toPresheafedSpace] (hp : IsFiniteMap p) {W : Opens X}
    (t : Y.presheaf.obj (op ((Opens.map p.base).obj W))) (x : X) (hx : x ∈ W) :
    ∃ (W' : Opens X) (hW' : W' ≤ W) (_ : x ∈ W') (m : ℕ) (c : Fin m → X.presheaf.obj (op W')),
      ∀ (y : Y) (hy : y ∈ (Opens.map p.base).obj W'),
        Y.presheaf.germ ((Opens.map p.base).obj W) y (hW' hy) t ^ m +
          ∑ i, Y.presheaf.germ ((Opens.map p.base).obj W') y hy (p.c.app (op W') (c i)) *
            Y.presheaf.germ ((Opens.map p.base).obj W) y (hW' hy) t ^ (i : ℕ) = 0 := by
  obtain ⟨m, c, hc⟩ := exists_monic_fiberGerm hX hY hp t x hx
  choose U hxU a ha using fun i ↦ X.presheaf.exists_germ_eq (c i)
  let W₁ : Opens X := ⟨{y | y ∈ W ∧ ∀ i, y ∈ U i},
    W.isOpen.inter (by
      have h : {y : X | ∀ i, y ∈ U i} = ⋂ i, {y : X | y ∈ U i} := by
        ext y
        simp
      change IsOpen {y : X | ∀ i, y ∈ U i}
      rw [h]
      exact isOpen_iInter_of_finite fun i ↦ (U i).isOpen)⟩
  have hxW₁ : x ∈ W₁ := ⟨hx, hxU⟩
  have hW₁ : W₁ ≤ W := fun y hy ↦ hy.1
  have hW₁U (i : Fin m) : W₁ ≤ U i := fun y hy ↦ hy.2 i
  -- the equation over `W₁`
  let V₁ : Opens Y := (Opens.map p.base).obj W₁
  let a₁ : Fin m → X.presheaf.obj (op W₁) := fun i ↦ X.presheaf.map (homOfLE (hW₁U i)).op (a i)
  let b₁ : Fin m → Y.presheaf.obj (op V₁) := fun i ↦ p.c.app (op W₁) (a₁ i)
  let t₁ : Y.presheaf.obj (op V₁) := Y.presheaf.map ((Opens.map p.base).map (homOfLE hW₁)).op t
  let e : Y.presheaf.obj (op V₁) := t₁ ^ m + ∑ i, b₁ i * t₁ ^ (i : ℕ)
  have hegerm (y : Y) (hy : y ∈ V₁) : Y.presheaf.germ V₁ y hy e =
      Y.presheaf.germ ((Opens.map p.base).obj W) y (hW₁ hy) t ^ m + ∑ i, Y.presheaf.germ V₁ y hy (b₁ i) *
        Y.presheaf.germ ((Opens.map p.base).obj W) y (hW₁ hy) t ^ (i : ℕ) := by
    have ht₁ : Y.presheaf.germ V₁ y hy t₁ = Y.presheaf.germ ((Opens.map p.base).obj W) y (hW₁ hy) t :=
      Y.presheaf.germ_res_apply ((Opens.map p.base).map (homOfLE hW₁)) y hy t
    simp only [e, map_add, map_pow, map_sum, map_mul, ht₁]
  have he0 : fiberGerm p hxW₁ e = 0 := by
    have h₁ : fiberGerm p hxW₁ t₁ = fiberGerm p hx t := fiberGerm_map p hW₁ hxW₁ t
    have h₂ (i : Fin m) : fiberGerm p hxW₁ (b₁ i) = LocallyRingedSpace.fiberHom p x (c i) := by
      rw [← fiberHom_germ p hxW₁ (a₁ i)]
      have h₃ : X.presheaf.germ W₁ x hxW₁ (a₁ i) = c i :=
        (X.presheaf.germ_res_apply (homOfLE (hW₁U i)) x hxW₁ (a i)).trans (ha i)
      rw [h₃]
    simp only [e, map_add, map_pow, map_sum, map_mul, h₁, h₂]
    exact hc
  -- the set where the equation holds is open, and contains the fibre
  let Z : Set Y := {y | ∃ hy : y ∈ V₁, Y.presheaf.germ V₁ y hy e = 0}
  have hZ : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.mpr fun y ⟨hy, hy0⟩ ↦ ?_
    obtain ⟨N, hyN, i, i', h⟩ := Y.presheaf.germ_eq y hy hy e 0 (hy0.trans (map_zero _).symm)
    refine ⟨{z | z ∈ N}, fun z hz ↦ ⟨i.le hz, ?_⟩, N.isOpen, hyN⟩
    rw [← Y.presheaf.germ_res_apply i z hz e, h, map_zero, map_zero]
  have hfib : p.base ⁻¹' {x} ⊆ Z := fun y hy ↦
    ⟨mem_map_obj_of_mem_fiber hxW₁ ⟨y, hy⟩, congrFun he0 ⟨y, hy⟩⟩
  obtain ⟨W₂, hW₂, hxW₂, hW₂Z⟩ := hp.1.isClosedMap.exists_isOpen_preimage_subset hZ hfib
  let W' : Opens X := ⟨(W₁ : Set X) ∩ W₂, W₁.isOpen.inter hW₂⟩
  have hW'W₁ : W' ≤ W₁ := fun y hy ↦ hy.1
  refine ⟨W', hW'W₁.trans hW₁, ⟨hxW₁, hxW₂⟩, m, fun i ↦ X.presheaf.map (homOfLE hW'W₁).op (a₁ i), fun y hy ↦ ?_⟩
  obtain ⟨hyV₁, hy0⟩ := hW₂Z (show y ∈ p.base ⁻¹' W₂ from hy.2)
  rw [hegerm] at hy0
  refine Eq.trans ?_ hy0
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hnat : p.c.app (op W') (X.presheaf.map (homOfLE hW'W₁).op (a₁ i)) =
      Y.presheaf.map ((Opens.map p.base).map (homOfLE hW'W₁)).op (p.c.app (op W₁) (a₁ i)) :=
    NatTrans.naturality_apply p.c (homOfLE hW'W₁).op (a₁ i)
  rw [hnat]
  exact Y.presheaf.germ_res_apply ((Opens.map p.base).map (homOfLE hW'W₁)) y hy (b₁ i)

end AnalyticGeometry
