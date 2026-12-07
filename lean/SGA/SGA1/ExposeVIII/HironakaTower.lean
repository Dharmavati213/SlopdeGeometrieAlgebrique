/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.HironakaInvolution
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic

/-!
# SGA 1, Exposé VIII.7.10: Hironaka's threefold is integral, and it has a symmetry

Blow up a scheme `W` along `V(I)`, then blow up the strict transform of `V(J)`.

* `isIso_strictTower_restrict`: over the complement of `V(I) ∪ V(J)` the result is `W`.
* `isIntegral_strictTower`: the result is integral, if `W` is integral and if `V(I) ∪ V(J)` is not all of `W`.
* `hom_ext_of_isIso_restrict`: maps to `V` over `Y` are equal, if `V ⟶ Y` is separated, and an isomorphism over some open subset
  that they meet.
* `isIntegral_hironakaThreefold`: Hironaka's threefold is integral.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.TwoStepTower
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart

namespace SGA.SGA1.ExposeVIII

section Tower

variable {W : Scheme.{u}} (I J : W.IdealSheafData)

/-- The strict transform of `V(J)` lies in the inverse image of `V(J)`. -/
lemma comap_le_strictCentre : J.comap (blowUpToBase I) ≤ strictCentre I J := by
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le, strictCentre, Scheme.IdealSheafData.map_ker, Category.assoc,
    ← pullback.condition, ← Category.assoc]
  refine le_trans ?_ (Scheme.Hom.le_ker_comp _ _)
  rw [Scheme.IdealSheafData.ker_subschemeι]

/-- The open subset of points that lie neither on `V(I)` nor on `V(J)`. -/
noncomputable def awayFromCentres : W.Opens :=
  ⟨(I.support : Set W)ᶜ ∩ (J.support : Set W)ᶜ, I.support.isClosed.isOpen_compl.inter J.support.isClosed.isOpen_compl⟩

/-- Away from the two centres, the tower is an isomorphism. -/
theorem isIso_strictTower_restrict : IsIso (strictTower I J ∣_ awayFromCentres I J) := by
  rw [strictTower, morphismRestrict_comp]
  have h₁ : IsIso (blowUpToBase I ∣_ awayFromCentres I J) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I _ fun x hx ↦ hx.1
  have h₂ : IsIso (blowUpToBase (strictCentre I J) ∣_ (blowUpToBase I ⁻¹ᵁ awayFromCentres I J)) := by
    refine isIso_blowUpToBase_restrict_of_subset_compl_support _ _ fun x hx hx' ↦ ?_
    have h₃ : x ∈ (J.comap (blowUpToBase I)).support :=
      Scheme.IdealSheafData.support_antitone (comap_le_strictCentre I J) hx'
    rw [Scheme.IdealSheafData.support_comap] at h₃
    exact hx.2 h₃
  exact IsIso.comp_isIso' h₂ h₁

/-- The tower over an integral scheme is integral, if the two centres are not everything. -/
theorem isIntegral_strictTower [IsIntegral W] (hne : (awayFromCentres I J : Set W).Nonempty) :
    IsIntegral (blowUp (strictCentre I J)) := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  have hI : I ≠ ⊥ := by
    rintro rfl
    exact hx₁ (by rw [Scheme.IdealSheafData.support_bot]; trivial)
  have h₁ : IsIntegral (blowUp I) := isIntegral_blowUp I hI
  refine isIntegral_blowUp _ fun h ↦ ?_
  -- a point of the first blow-up over `x`
  have h₂ : IsIso (blowUpToBase I ∣_ awayFromCentres I J) :=
    isIso_blowUpToBase_restrict_of_subset_compl_support I _ fun x hx ↦ hx.1
  obtain ⟨y, hy⟩ := (blowUpToBase I ∣_ awayFromCentres I J).surjective ⟨x, hx₁, hx₂⟩
  have hyx : blowUpToBase I y.1 = x := by
    have e := congr($(morphismRestrict_ι (blowUpToBase I) (awayFromCentres I J)) y)
    exact e.symm.trans (congrArg Subtype.val hy)
  have h₃ : y.1 ∈ (J.comap (blowUpToBase I)).support := by
    refine Scheme.IdealSheafData.support_antitone (comap_le_strictCentre I J) ?_
    rw [h, Scheme.IdealSheafData.support_bot]
    trivial
  rw [Scheme.IdealSheafData.support_comap] at h₃
  exact hx₂ (hyx ▸ h₃)

end Tower

section Unique

variable {V Y Z : Scheme.{u}} (f : V ⟶ Y) [IsSeparated f]

/-- Two maps to `V` over `Y` from an integral scheme are equal, if `f : V ⟶ Y` is an isomorphism over an open subset that they
meet. -/
theorem hom_ext_of_isIso_restrict {U : Y.Opens} [IsIso (f ∣_ U)] [IsIntegral Z] {u v : Z ⟶ V} (h : u ≫ f = v ≫ f) (z : Z)
    (hz : (u ≫ f) z ∈ U) : u = v := by
  let N : Z.Opens := (u ≫ f) ⁻¹ᵁ U
  have hN : (N : Set Z).Nonempty := ⟨z, hz⟩
  have : IsDominant N.ι := AlgebraicGeometry.Opens.isDominant_ι (IsOpen.dense N.2 hN)
  refine ext_of_isDominant_of_isSeparated f h N.ι ?_
  have hu : Set.range (N.ι ≫ u) ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2
  have hv : Set.range (N.ι ≫ v) ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : (u ≫ f) x.1 ∈ U := x.2
    rw [h] at hx
    exact hx
  rw [← IsOpenImmersion.lift_fac (f ⁻¹ᵁ U).ι (N.ι ≫ u) hu, ← IsOpenImmersion.lift_fac (f ⁻¹ᵁ U).ι (N.ι ≫ v) hv]
  congr 1
  rw [← cancel_mono (f ∣_ U), ← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    ← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, Category.assoc, Category.assoc, h]

end Unique

section Threefold

variable (k : Type u) [Field k]

instance isIntegral_projectiveThreeSpace : IsIntegral (projectiveThreeSpace k) :=
  inferInstanceAs (IsIntegral (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 3)))

/-- The generic point of the projective space lies on neither conic. -/
lemma genericPoint_mem_awayFromCentres :
    genericPoint (projectiveThreeSpace k) ∈ awayFromCentres (idealSheafC k) (idealSheafD k) := by
  have hp : chartP k (genericPoint (Spec (.of (ModelRing k)))) = genericPoint (projectiveThreeSpace k) :=
    genericPoint_eq_of_isOpenImmersion (chartP k)
  have hx (𝔞 : Ideal (ModelRing k)) (I : (projectiveThreeSpace k).IdealSheafData) (hI : I.comap (chartP k) = specIdeal 𝔞)
      (h𝔞 : 𝔞 ≠ ⊥) : genericPoint (projectiveThreeSpace k) ∉ I.support := by
    intro h
    rw [← hp, ← Scheme.IdealSheafData.mem_supportSet_iff_mem_support, ← mem_supportSet_comap_iff, hI,
      mem_supportSet_specIdeal_iff, genericPoint_eq_bot_of_affine] at h
    exact h𝔞 (le_bot_iff.1 h)
  refine ⟨hx (modelIdealI k) _ (comap_idealSheafC_chartP k) fun h ↦ ?_,
    hx (modelIdealJ k) _ (comap_idealSheafD_chartP k) fun h ↦ ?_⟩
  · have h1 : (X 0 : ModelRing k) ∈ modelIdealI k := Ideal.subset_span (Or.inl rfl)
    rw [h, Ideal.mem_bot] at h1
    exact X_ne_zero _ h1
  · have h1 : (X 2 : ModelRing k) ∈ modelIdealJ k := Ideal.subset_span (Or.inr rfl)
    rw [h, Ideal.mem_bot] at h1
    exact X_ne_zero _ h1

/-- The generic point of a nonempty open subset lies on neither conic. -/
lemma nonempty_awayFromCentres_comap {U : Scheme.{u}} [IsIntegral U] (j : U ⟶ projectiveThreeSpace k) [IsOpenImmersion j]
    {I J : (projectiveThreeSpace k).IdealSheafData} (h : genericPoint (projectiveThreeSpace k) ∈ awayFromCentres I J) :
    (awayFromCentres (I.comap j) (J.comap j) : Set U).Nonempty := by
  refine ⟨genericPoint U, fun h₁ ↦ ?_, fun h₁ ↦ ?_⟩
  · rw [Scheme.IdealSheafData.support_comap] at h₁
    have h₂ : j (genericPoint U) ∈ I.support := h₁
    rw [genericPoint_eq_of_isOpenImmersion j] at h₂
    exact h.1 h₂
  · rw [Scheme.IdealSheafData.support_comap] at h₁
    have h₂ : j (genericPoint U) ∈ J.support := h₁
    rw [genericPoint_eq_of_isOpenImmersion j] at h₂
    exact h.2 h₂

lemma nonempty_opensAwayQ : Nonempty (opensAwayQ k) :=
  ⟨⟨chartP k (origin k), range_chartP_subset_opensAwayQ k ⟨_, rfl⟩⟩⟩

lemma nonempty_opensAwayP : Nonempty (opensAwayP k) :=
  ⟨⟨chartQ k (origin k), range_chartQ_subset_opensAwayP k ⟨_, rfl⟩⟩⟩

instance isIntegral_chartAwayQ : IsIntegral (chartAwayQ k) :=
  have := nonempty_opensAwayQ k
  isIntegral_strictTower _ _ (nonempty_awayFromCentres_comap k (opensAwayQ k).ι (genericPoint_mem_awayFromCentres k))

instance isIntegral_chartAwayP : IsIntegral (chartAwayP k) :=
  have := nonempty_opensAwayP k
  isIntegral_strictTower _ _ (nonempty_awayFromCentres_comap k (opensAwayP k).ι
    ⟨(genericPoint_mem_awayFromCentres k).2, (genericPoint_mem_awayFromCentres k).1⟩)

end Threefold

end SGA.SGA1.ExposeVIII
