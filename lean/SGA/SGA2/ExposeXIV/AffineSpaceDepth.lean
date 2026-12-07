/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthSmoothBaseChange
import SGA.SGA2.ExposeXIV.RelativeDepthTwo
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.PositiveRankSurjectivity
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SmoothClosedImmersionCoordinates

/-!
# SGA 2, XIV.1.10: étale depth along a coordinate subspace of affine space

Let `S` be any scheme, and let `K` be a complex of abelian étale sheaves on `S` in degrees `≥ a`. Suppose that its
cohomology sheaves are torsion, of orders which are invertible on `S`.

* `hasEtaleDepthComplex_inverseImage_sup` (a step of XIV.1.13): let `f : X ⟶ S` be smooth, and let `t ≠ 0` be dense in
  all the geometric fibres of `f`. If `K` has depth `≥ p` along `Z`, then `f^* K` has depth `≥ p + 2` along the part of
  `f⁻¹(Z)` where `t = 0`.
* `hasEtaleDepthComplex_coordinateOpen`: the inverse image of `K` on the affine space of dimension `m + n` over `S` has
  depth `≥ a + 2n` along the subspace where the last `n` coordinates are zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated
open AlgebraicGeometry.AffineSpace

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### One coordinate more -/

section Step

variable {X S : Scheme.{u}} {f : X ⟶ S} {U : S.Opens} {W : X.Opens} {K : EtaleDerived S}

/-- A step of **XIV.1.13**, for `f` smooth: let `W` be an open subset of `X` which is dense in all the geometric fibres of
`f`, and `U` a retrocompact open subset of `S`, with complement `Z`. If `K` has étale `Z`-depth `≥ p`, then `f^* K` has
étale depth `≥ p + 2` along the part of `f⁻¹(Z)` outside `W`. -/
theorem hasEtaleDepthComplex_inverseImage_sup [Smooth f] [QuasiCompact U.ι] (hW : IsGeometricallyFibrewiseDense f W)
    {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion S K) {p : ℤ} (hp : HasEtaleDepthComplex U K p) :
    HasEtaleDepthComplex (f ⁻¹ᵁ U ⊔ W) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) (p + 2) := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine hasEtaleDepthComplex_inverseImage_add (commutesWithOpenDirectImage_of_smooth f U K hK ht) le_sup_left hp hT
    fun i ↦ ?_
  exact ((hasEtaleDepthComplex_two_of_smooth hW ((DerivedCategory.homologyFunctor _ i).obj C)).of_iso
    (derivedInverseImageSheafIso f _).symm).of_le le_sup_right

end Step

/-! ### Affine spaces -/

section AffineSpace

/-- The affine line over a field: the open subset where the coordinate is not zero is dense in all the geometric fibres of
the affine line over `S`. -/
theorem isGeometricallyFibrewiseDense_affineLine (S : Scheme.{u}) :
    IsGeometricallyFibrewiseDense (𝔸(ULift.{u} (Fin 1); S) ↘ S)
      (𝔸(ULift.{u} (Fin 1); S).basicOpen (coord S ⟨0⟩)) := by
  intro Ω _ _ V v g t sq
  let L := 𝔸(ULift.{u} (Fin 1); Spec (.of Ω))
  let e : V ≅ L := sq.isoIsPullback _ _ (isPullback_map t)
  have he : e.hom ≫ map (ULift.{u} (Fin 1)) t = v := sq.isoIsPullback_hom_fst _ _ (isPullback_map t)
  have hi : IsIntegral L := IsIntegral.of_isIso (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of Ω)).inv
  let D : L.Opens := L.basicOpen (coord (Spec (.of Ω)) ⟨0⟩)
  -- the point where the coordinate is `1`
  have hD : (D : Set L).Nonempty := by
    let σ : Spec (.of Ω) ⟶ L := homOfVector (𝟙 _) fun _ ↦ 1
    have hσ : σ ⁻¹ᵁ D = ⊤ := by
      refine (Scheme.preimage_basicOpen_top σ _).trans ?_
      rw [homOfVector_appTop_coord]
      exact Scheme.basicOpen_of_isUnit _ isUnit_one
    refine ⟨σ (IsLocalRing.closedPoint Ω), ?_⟩
    have h₁ : IsLocalRing.closedPoint Ω ∈ σ ⁻¹ᵁ D := by
      rw [hσ]
      trivial
    exact h₁
  have hv : v ⁻¹ᵁ (𝔸(ULift.{u} (Fin 1); S).basicOpen (coord S ⟨0⟩)) = e.hom ⁻¹ᵁ D := by
    have h₁ : map (ULift.{u} (Fin 1)) t ⁻¹ᵁ (𝔸(ULift.{u} (Fin 1); S).basicOpen (coord S ⟨0⟩)) = D := by
      refine (Scheme.preimage_basicOpen_top _ _).trans ?_
      rw [map_appTop_coord]
    rw [← he, Scheme.Hom.comp_preimage, h₁]
  have hd : Dense (D : Set L) := D.isOpen.dense hD
  have hd' : Dense ((e.hom ⁻¹ᵁ D : V.Opens) : Set V) := hd.preimage e.hom.homeomorph.isOpenMap
  rw [← hv] at hd'
  exact hd'

/-- The open subset of the affine space of dimension `m + n` where one of the last `n` coordinates is not zero. -/
def coordinateOpen (S : Scheme.{u}) (m n : ℕ) : (𝔸(ULift.{u} (Fin (m + n)); S)).Opens :=
  ⨆ j : Fin n, (𝔸(ULift.{u} (Fin (m + n)); S)).basicOpen (coord S ⟨Fin.natAdd m j⟩)

/-- This open subset is retrocompact. -/
theorem quasiCompact_coordinateOpen (S : Scheme.{u}) (m n : ℕ) : QuasiCompact (coordinateOpen S m n).ι := by
  rw [quasiCompact_iff_isSpectralMap]
  refine IsRetrocompact_iff_isSpectralMap_subtypeVal.1 ?_
  rw [coordinateOpen, TopologicalSpace.Opens.coe_iSup]
  exact IsRetrocompact.iUnion fun j ↦ isRetrocompact_basicOpen _

/-- The bijection between `Fin (M + 1)` and the disjoint union of `Fin 1` (the last element) and `Fin M`. -/
def finSuccEquivSum (M : ℕ) : ULift.{u} (Fin (M + 1)) ≃ ULift.{u} (Fin 1) ⊕ ULift.{u} (Fin M) :=
  (Stacks.Chow.uliftFinSuccSumEquiv.{u} M).trans (Equiv.sumComm _ _)

/-- The projection that forgets the last coordinate. -/
def forgetLast (S : Scheme.{u}) (M : ℕ) : 𝔸(ULift.{u} (Fin (M + 1)); S) ⟶ 𝔸(ULift.{u} (Fin M); S) :=
  reindex (fun j : ULift.{u} (Fin M) ↦ ⟨j.down.castSucc⟩) S

/-- Affine space of dimension `M + 1` is the affine line over affine space of dimension `M`. -/
def affineSpaceSuccIsoLine (S : Scheme.{u}) (M : ℕ) :
    𝔸(ULift.{u} (Fin (M + 1)); S) ≅ 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin M); S)) :=
  Stacks.Chow.affineSpaceReindexIso (finSuccEquivSum.{u} M) S ≪≫
    Stacks.Chow.affineSpaceSumIso (ULift.{u} (Fin 1)) (ULift.{u} (Fin M)) S

theorem finSuccEquivSum_symm_inl (M : ℕ) (j : ULift.{u} (Fin 1)) :
    (finSuccEquivSum.{u} M).symm (Sum.inl j) = ⟨Fin.last M⟩ := by
  apply ULift.ext
  obtain ⟨j⟩ := j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [finSuccEquivSum, Stacks.Chow.uliftFinSuccSumEquiv]
  rfl

theorem affineSpaceSuccIsoLine_hom_over (S : Scheme.{u}) (M : ℕ) :
    (affineSpaceSuccIsoLine S M).hom ≫ (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin M); S)) ↘ 𝔸(ULift.{u} (Fin M); S)) =
      forgetLast S M := by
  rw [affineSpaceSuccIsoLine, Iso.trans_hom, Category.assoc, Stacks.Chow.affineSpaceSumIso_hom_over]
  refine (Stacks.Chow.affineSpace_reindex_comp _ _ S).trans ?_
  rw [forgetLast]
  congr 1

theorem affineSpaceSuccIsoLine_hom_coord (S : Scheme.{u}) (M : ℕ) :
    (affineSpaceSuccIsoLine S M).hom.appTop (coord _ ⟨0⟩) = coord S ⟨Fin.last M⟩ := by
  rw [affineSpaceSuccIsoLine, Iso.trans_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have h₁ : (Stacks.Chow.affineSpaceSumIso (ULift.{u} (Fin 1)) (ULift.{u} (Fin M)) S).hom.appTop (coord _ ⟨0⟩) =
      coord S (Sum.inl ⟨0⟩) := homOfVector_appTop_coord _ _ _
  rw [h₁]
  refine (reindex_appTop_coord _ S _).trans ?_
  rw [finSuccEquivSum_symm_inl]

/-- Forgetting the last coordinate is smooth. -/
theorem smooth_forgetLast (S : Scheme.{u}) (M : ℕ) : Smooth (forgetLast S M) := by
  have h₁ := smooth_affineSpace_over (ULift.{u} (Fin 1)) (𝔸(ULift.{u} (Fin M); S))
  rw [← affineSpaceSuccIsoLine_hom_over]
  infer_instance

/-- The open subset where the last coordinate is not zero is dense in the geometric fibres of `forgetLast`. -/
theorem isGeometricallyFibrewiseDense_forgetLast (S : Scheme.{u}) (M : ℕ) :
    IsGeometricallyFibrewiseDense (forgetLast S M)
      ((𝔸(ULift.{u} (Fin (M + 1)); S)).basicOpen (coord S ⟨Fin.last M⟩)) := by
  intro Ω _ _ V v g t sq
  let e := affineSpaceSuccIsoLine S M
  have sq' : IsPullback (v ≫ e.hom) g (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin M); S)) ↘ 𝔸(ULift.{u} (Fin M); S)) t := by
    refine IsPullback.of_iso sq (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
    rw [Iso.refl_hom, Category.comp_id]
    exact (affineSpaceSuccIsoLine_hom_over S M).symm
  have h : Dense (((v ≫ e.hom) ⁻¹ᵁ (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin M); S)).basicOpen (coord _ ⟨0⟩)) : V.Opens) :
      Set V) := isGeometricallyFibrewiseDense_affineLine (𝔸(ULift.{u} (Fin M); S)) sq'
  have h₁ : e.hom ⁻¹ᵁ (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin M); S)).basicOpen (coord _ ⟨0⟩)) =
      (𝔸(ULift.{u} (Fin (M + 1)); S)).basicOpen (coord S ⟨Fin.last M⟩) := by
    refine (Scheme.preimage_basicOpen_top _ _).trans ?_
    rw [affineSpaceSuccIsoLine_hom_coord]
  have h₂ : v ⁻¹ᵁ ((𝔸(ULift.{u} (Fin (M + 1)); S)).basicOpen (coord S ⟨Fin.last M⟩)) =
      (v ≫ e.hom) ⁻¹ᵁ (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin M); S)).basicOpen (coord _ ⟨0⟩)) := by
    rw [← h₁, Scheme.Hom.comp_preimage]
  rw [← h₂] at h
  exact h

/-- The open subset for `n + 1` coordinates. -/
theorem coordinateOpen_succ (S : Scheme.{u}) (m n : ℕ) :
    forgetLast S (m + n) ⁻¹ᵁ coordinateOpen S m n ⊔
      (𝔸(ULift.{u} (Fin (m + n + 1)); S)).basicOpen (coord S ⟨Fin.last (m + n)⟩) ≤ coordinateOpen S m (n + 1) := by
  refine sup_le ?_ ?_
  · intro x hx
    have hx' : forgetLast S (m + n) x ∈ coordinateOpen S m n := hx
    rw [coordinateOpen, TopologicalSpace.Opens.mem_iSup] at hx' ⊢
    obtain ⟨j, hj⟩ := hx'
    refine ⟨j.castSucc, ?_⟩
    have h₁ : forgetLast S (m + n) ⁻¹ᵁ (𝔸(ULift.{u} (Fin (m + n)); S)).basicOpen (coord S ⟨Fin.natAdd m j⟩) =
        (𝔸(ULift.{u} (Fin (m + n + 1)); S)).basicOpen (coord S ⟨(Fin.natAdd m j).castSucc⟩) := by
      refine (Scheme.preimage_basicOpen_top _ _).trans ?_
      rw [forgetLast, reindex_appTop_coord]
    have h₂ : x ∈ forgetLast S (m + n) ⁻¹ᵁ (𝔸(ULift.{u} (Fin (m + n)); S)).basicOpen (coord S ⟨Fin.natAdd m j⟩) := hj
    rw [h₁] at h₂
    exact h₂
  · rw [coordinateOpen]
    exact le_iSup_of_le (Fin.last n) le_rfl

/-- **Semi-purity** along a coordinate subspace, over any scheme `S`: let `K` be a complex on `S` in degrees `≥ a`, with
cohomology sheaves that are torsion, of orders invertible on `S`. The inverse image of `K` on the affine space of
dimension `m + n` has étale depth `≥ a + 2n` along the subspace where the last `n` coordinates are zero. -/
theorem hasEtaleDepthComplex_coordinateOpen {S : Scheme.{u}} {K : EtaleDerived S} {a : ℤ} (hK : K.IsGE a)
    (ht : HasInvertibleTorsion S K) (m n : ℕ) :
    HasEtaleDepthComplex (coordinateOpen S m n)
      ((etaleAbelianDerivedInverseImage.{u, 0} (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S)).obj K) (a + 2 * n) := by
  induction n with
  | zero =>
    exact (hasEtaleDepthComplex_of_isGE (isGE_derivedInverseImage _ K a hK)).of_ge (by simp)
  | succ n ih =>
    have h₁ := smooth_forgetLast S (m + n)
    have h₂ := quasiCompact_coordinateOpen S m n
    let p := 𝔸(ULift.{u} (Fin (m + n)); S) ↘ S
    have h₃ := hasEtaleDepthComplex_inverseImage_sup (f := forgetLast S (m + n))
      (isGeometricallyFibrewiseDense_forgetLast S (m + n)) (isGE_derivedInverseImage p K a hK)
      (ht.inverseImage p p) ih
    have h₄ := h₃.of_le (coordinateOpen_succ S m n)
    have hc : (𝔸(ULift.{u} (Fin (m + n + 1)); S) ↘ S) = forgetLast S (m + n) ≫ p := (reindex_over _ S).symm
    have h₅ := h₄.of_iso ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} (forgetLast S (m + n)) p _ hc).symm.app K)
    rw [show a + 2 * ((n : ℕ) : ℤ) + 2 = a + 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h₅
    exact h₅

end AffineSpace

end SGA.SGA2.ExposeXIV
