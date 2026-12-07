/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.RelativeSemiPurity

/-!
# SGA 2, XIV.1.13: the depths of the base and of the fibres add up

Let `p : X ⟶ S` be smooth, and let `Z` be a closed subset of `S` whose complement `B` is retrocompact. Let `K` be a complex
of abelian étale sheaves on `S`, with degrees bounded below, whose cohomology sheaves are torsion, of orders which are
invertible on `S`. Suppose that `K` has étale `Z`-depth `≥ a`.

Let `i : T ⟶ X` be a closed immersion such that `T` is smooth over `S`. Let `d + c` and `d` be the relative dimensions of
`X` and `T`. Then `p^* K` has étale depth `≥ a + 2c` along the part of `T` over `Z`
(`hasEtaleDepthComplex_sup_of_smooth_pair`).

This is the case of XIV.1.13 where `f` is smooth, and `Y` is the part over `Z` of a smooth closed subscheme.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated
open AlgebraicGeometry.AffineSpace Stacks.AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {S X Z : Scheme.{u}} {K : EtaleDerived S} {B : S.Opens}

/-- The union of the inverse image of `B` and of `coordinateOpen` is retrocompact. -/
theorem quasiCompact_preimage_sup_coordinateOpen [QuasiCompact B.ι] (m n : ℕ) :
    QuasiCompact ((𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ⁻¹ᵁ B ⊔ coordinateOpen S m n).ι := by
  have h₁ : QuasiCompact ((𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ⁻¹ᵁ B).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) B) ‹_›
  have h₂ := quasiCompact_coordinateOpen S m n
  rw [quasiCompact_iff_isSpectralMap] at h₁ h₂ ⊢
  refine IsRetrocompact_iff_isSpectralMap_subtypeVal.1 ?_
  rw [TopologicalSpace.Opens.coe_sup]
  exact (IsRetrocompact_iff_isSpectralMap_subtypeVal.2 h₁).union (IsRetrocompact_iff_isSpectralMap_subtypeVal.2 h₂)

/-- Let `K` have étale depth `≥ a` along the complement `Z` of `B`. On the affine space of dimension `m + n` over `S`, the
inverse image of `K` has étale depth `≥ a + 2n` along the part over `Z` where the last `n` coordinates are zero. -/
theorem hasEtaleDepthComplex_preimage_sup_coordinateOpen [QuasiCompact B.ι] {a₀ : ℤ} (hK : K.IsGE a₀)
    (ht : HasInvertibleTorsion S K) {a : ℤ} (hB : HasEtaleDepthComplex B K a) (m n : ℕ) :
    HasEtaleDepthComplex ((𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) ⁻¹ᵁ B ⊔ coordinateOpen S m n)
      ((etaleAbelianDerivedInverseImage.{u, 0} (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S)).obj K) (a + 2 * n) := by
  induction n with
  | zero =>
    have h₁ := smooth_affineSpace_over (ULift.{u} (Fin (m + 0))) S
    exact ((hB.smoothInverseImage (f := 𝔸(ULift.{u} (Fin (m + 0)); S) ↘ S) hK ht).of_le le_sup_left).of_ge (by simp)
  | succ n ih =>
    have h₁ := smooth_forgetLast S (m + n)
    have h₂ := quasiCompact_preimage_sup_coordinateOpen (B := B) m n
    let p := 𝔸(ULift.{u} (Fin (m + n)); S) ↘ S
    have hc : (𝔸(ULift.{u} (Fin (m + n + 1)); S) ↘ S) = forgetLast S (m + n) ≫ p := (reindex_over _ S).symm
    have h₃ := hasEtaleDepthComplex_inverseImage_sup (f := forgetLast S (m + n))
      (isGeometricallyFibrewiseDense_forgetLast S (m + n)) (isGE_derivedInverseImage p K a₀ hK)
      (ht.inverseImage p p) ih
    have hle : forgetLast S (m + n) ⁻¹ᵁ (p ⁻¹ᵁ B ⊔ coordinateOpen S m n) ⊔
        (𝔸(ULift.{u} (Fin (m + n + 1)); S)).basicOpen (coord S ⟨Fin.last (m + n)⟩) ≤
        (𝔸(ULift.{u} (Fin (m + n + 1)); S) ↘ S) ⁻¹ᵁ B ⊔ coordinateOpen S m (n + 1) := by
      have h₄ := coordinateOpen_succ S m n
      refine sup_le ?_ ((le_sup_right.trans h₄).trans le_sup_right)
      rw [Scheme.Hom.preimage_sup]
      refine sup_le ?_ ((le_sup_left.trans h₄).trans le_sup_right)
      rw [← Scheme.Hom.comp_preimage, ← hc]
      exact le_sup_left
    have h₅ := (h₃.of_le hle).of_iso
      ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} (forgetLast S (m + n)) p _ hc).symm.app K)
    rw [show a + 2 * ((n : ℕ) : ℤ) + 2 = a + 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h₅
    exact h₅

/-- **XIV.1.13** for a smooth morphism `p : X ⟶ S` of relative dimension `d + c`, and for the part over `Z` of a closed
subscheme `T` of `X` which is smooth over `S` of relative dimension `d`. Here `B` is the complement of `Z`, it is
retrocompact, and `U` is the complement of `T`. Let `K` have degrees bounded below, with cohomology sheaves that are
torsion, of orders invertible on `S`. If `K` has étale `Z`-depth `≥ a`, then `p^* K` has étale depth `≥ a + 2c` along the
part of `T` over `Z`.

SGA takes a locally acyclic morphism and any closed set `Y` over `Z`. The condition c) of SGA, depth `≥ 2c` along the
fibres of `Y`, is true here by XIV.1.10. -/
theorem hasEtaleDepthComplex_sup_of_smooth_pair (p : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i] (d c : ℕ)
    [SmoothOfRelativeDimension (d + c) p] [SmoothOfRelativeDimension d (i ≫ p)] {U : X.Opens}
    (hU : (U : Set X) = (Set.range i)ᶜ) [QuasiCompact B.ι] {a₀ : ℤ} (hK : K.IsGE a₀) (ht : HasInvertibleTorsion S K)
    {a : ℤ} (hB : HasEtaleDepthComplex B K a) :
    HasEtaleDepthComplex (p ⁻¹ᵁ B ⊔ U) ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  have hp : Smooth p := SmoothOfRelativeDimension.smooth (d + c) p
  have hip : Smooth (i ≫ p) := SmoothOfRelativeDimension.smooth d (i ≫ p)
  refine hasEtaleDepthComplex_of_openCover fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := by
    have h₁ : x ∉ (U : Set X) := fun h ↦ hx (TopologicalSpace.Opens.mem_sup.2 (Or.inr h))
    rw [hU] at h₁
    exact not_not.1 h₁
  obtain ⟨V, m, n, π, q, hzV, hπ, hq, hπp, hqp, hV⟩ := exists_coordinates p i hU z
  have h₁ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver S (m + n)
  have h₂ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver S m
  have hmn : d + c = m + n := by
    have h₃ : SmoothOfRelativeDimension (d + c) (V.ι ≫ p) := SmoothOfRelativeDimension.etale_comp (d + c) V.ι p
    have h₄ : SmoothOfRelativeDimension (m + n) (V.ι ≫ p) :=
      hπp ▸ SmoothOfRelativeDimension.etale_comp (m + n) π (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S)
    exact SmoothOfRelativeDimension.eq_of_mem _ (d + c) (m + n) h₄ ⟨i z, hzV⟩
  have hm : d = m := by
    have h₃ : SmoothOfRelativeDimension d ((i ⁻¹ᵁ V).ι ≫ i ≫ p) :=
      SmoothOfRelativeDimension.etale_comp d (i ⁻¹ᵁ V).ι (i ≫ p)
    have h₄ : SmoothOfRelativeDimension m ((i ⁻¹ᵁ V).ι ≫ i ≫ p) :=
      hqp ▸ SmoothOfRelativeDimension.etale_comp m q (𝔸(ULift.{u} (Fin m); S) ↘ S)
    exact SmoothOfRelativeDimension.eq_of_mem _ d m h₄ ⟨z, hzV⟩
  refine ⟨V, hzV, ?_⟩
  let r := 𝔸(ULift.{u} (Fin (m + n)); S) ↘ S
  have h₃ := (hasEtaleDepthComplex_preimage_sup_coordinateOpen hK ht hB m n).etaleInverseImage π
  have e : (etaleAbelianDerivedInverseImage.{u, 0} π).obj ((etaleAbelianDerivedInverseImage.{u, 0} r).obj K) ≅
      (etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) :=
    ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} π r (V.ι ≫ p) hπp.symm).symm ≪≫
      etaleAbelianDerivedInverseImageCompIso'.{u, 0} V.ι p (V.ι ≫ p) rfl).app K
  have hle : π ⁻¹ᵁ (r ⁻¹ᵁ B ⊔ coordinateOpen S m n) ≤ V.ι ⁻¹ᵁ (p ⁻¹ᵁ B ⊔ U) := by
    rw [Scheme.Hom.preimage_sup, Scheme.Hom.preimage_sup, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπp]
    exact sup_le_sup le_rfl hV
  exact ((h₃.of_iso e).of_le hle).of_ge (by lia)

end SGA.SGA2.ExposeXIV
