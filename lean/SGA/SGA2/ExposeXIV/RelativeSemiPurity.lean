/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CompletionDimension
import SGA.SGA2.ExposeXIV.AffineSpaceDepth
import SGA.SGA1.ExposeII.RelativeDimension

/-!
# SGA 2, XIV.1.10: étale depth along a smooth closed subscheme

Let `p : X ⟶ S` be smooth, and `i : Z ⟶ X` a closed immersion such that `Z` is smooth over `S`. Let `K` be a complex of
abelian étale sheaves on `S` in degrees `≥ a`. Suppose that its cohomology sheaves are torsion, of orders which are
invertible on `S`.

* `hasEtaleDepthComplex_of_smooth_pair`: if `X` and `Z` have relative dimensions `d + c` and `d`, then `p^* K` has étale
  depth `≥ a + 2c` along `Z`. The base `S` is any scheme. (This is the vanishing part of SGA 4 XVI 3.7.)
* `hasEtaleDepthComplex_of_smooth_pair_field`: if `S` is the spectrum of a field, it is enough that the local rings of `X`
  at the points of `Z` have dimension `≥ c`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated
open AlgebraicGeometry.AffineSpace Stacks.AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Pair

variable {S X Z : Scheme.{u}} {K : EtaleDerived S}

/-- The coordinate subspace does not meet the open subset where one of the last coordinates is not zero. -/
theorem notMem_coordinateOpen (S : Scheme.{u}) (m n : ℕ) (z : 𝔸(ULift.{u} (Fin m); S)) :
    coordinateSubspaceEmbedding S m n z ∉ coordinateOpen S m n := by
  intro hz
  rw [coordinateOpen, TopologicalSpace.Opens.mem_iSup] at hz
  obtain ⟨j, hj⟩ := hz
  have h₁ : coordinateSubspaceEmbedding S m n ⁻¹ᵁ
      (𝔸(ULift.{u} (Fin (m + n)); S)).basicOpen (coord S ⟨Fin.natAdd m j⟩) = ⊥ := by
    refine (Scheme.preimage_basicOpen_top _ _).trans ?_
    have h₂ := coordinateSubspaceEmbedding_lastCoordinate S m n j
    refine (congrArg (𝔸(ULift.{u} (Fin m); S)).basicOpen h₂).trans ?_
    exact Scheme.basicOpen_zero _ _
  have h₂ : z ∈ coordinateSubspaceEmbedding S m n ⁻¹ᵁ
      (𝔸(ULift.{u} (Fin (m + n)); S)).basicOpen (coord S ⟨Fin.natAdd m j⟩) := hj
  rw [h₁] at h₂
  exact h₂

/-- Suppose that near each point of the complement of `U` there are coordinates: an étale map to an affine space of
dimension `m + n` over `S`, with `n ≥ c`, such that the last `n` coordinates are zero on the complement of `U`. Then the
depth is `≥ a + 2c`. -/
theorem hasEtaleDepthComplex_of_coordinates (p : X ⟶ S) {U : X.Opens} {a : ℤ} (hK : K.IsGE a)
    (ht : HasInvertibleTorsion S K) (c : ℕ)
    (h : ∀ x : X, x ∉ U → ∃ (V : X.Opens) (m n : ℕ) (π : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (m + n)); S)), x ∈ V ∧ c ≤ n ∧
      Etale π ∧ π ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) = V.ι ≫ p ∧ π ⁻¹ᵁ coordinateOpen S m n ≤ V.ι ⁻¹ᵁ U) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  refine hasEtaleDepthComplex_of_openCover fun x hx ↦ ?_
  obtain ⟨V, m, n, π, hxV, hcn, hπ, hπp, hU⟩ := h x hx
  refine ⟨V, hxV, ?_⟩
  let q := 𝔸(ULift.{u} (Fin (m + n)); S) ↘ S
  have h₁ := (hasEtaleDepthComplex_coordinateOpen hK ht m n).etaleInverseImage π
  have e : (etaleAbelianDerivedInverseImage.{u, 0} π).obj ((etaleAbelianDerivedInverseImage.{u, 0} q).obj K) ≅
      (etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) :=
    ((etaleAbelianDerivedInverseImageCompIso'.{u, 0} π q (V.ι ≫ p) hπp.symm).symm ≪≫
      etaleAbelianDerivedInverseImageCompIso'.{u, 0} V.ι p (V.ι ≫ p) rfl).app K
  exact ((h₁.of_iso e).of_le hU).of_ge (by lia)

/-- Coordinates near a point of a smooth closed subscheme. -/
theorem exists_coordinates (p : X ⟶ S) [Smooth p] (i : Z ⟶ X) [IsClosedImmersion i] [Smooth (i ≫ p)] {U : X.Opens}
    (hU : (U : Set X) = (Set.range i)ᶜ) (z : Z) :
    ∃ (V : X.Opens) (m n : ℕ) (π : V.toScheme ⟶ 𝔸(ULift.{u} (Fin (m + n)); S))
      (q : (i ⁻¹ᵁ V).toScheme ⟶ 𝔸(ULift.{u} (Fin m); S)), i z ∈ V ∧ Etale π ∧ Etale q ∧
      π ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) = V.ι ≫ p ∧
      q ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = (i ⁻¹ᵁ V).ι ≫ i ≫ p ∧ π ⁻¹ᵁ coordinateOpen S m n ≤ V.ι ⁻¹ᵁ U := by
  obtain ⟨m, n, V, hzV, π, q, hπ, hπp, hpb⟩ := exists_etale_coordinateSubspaceEmbedding_isPullback p i z
  have hπp' : π ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) = V.ι ≫ p := hπp
  have hq : Etale q := MorphismProperty.of_isPullback (P := @Etale) hpb hπ
  refine ⟨V, m, n, π, q, hzV, hπ, hq, hπp', ?_, fun v hv ↦ ?_⟩
  · have h₁ : coordinateSubspaceEmbedding S m n ≫ (𝔸(ULift.{u} (Fin (m + n)); S) ↘ S) =
        (𝔸(ULift.{u} (Fin m); S) ↘ S) := homOfVector_over _ _
    rw [← h₁, ← Category.assoc, ← hpb.w, Category.assoc, hπp', ← Category.assoc, ← Category.assoc]
    congr 1
    exact Scheme.Hom.resLE_comp_ι _ _
  · by_contra hvU
    have hv' : V.ι v ∈ Set.range i := by
      have h₁ : V.ι v ∉ (U : Set X) := hvU
      rw [hU] at h₁
      exact not_not.1 h₁
    obtain ⟨z', hz'⟩ := hv'
    have hz'V : z' ∈ i ⁻¹ᵁ V := by
      change i z' ∈ V
      rw [hz']
      exact v.2
    let w : (i ⁻¹ᵁ V).toScheme := ⟨z', hz'V⟩
    have hw : i.resLE V (i ⁻¹ᵁ V) le_rfl w = v := by
      refine V.ι.injective ?_
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [Scheme.Hom.resLE_comp_ι]
      exact (Scheme.Hom.comp_apply _ _ _).trans hz'
    have hπv : π v = coordinateSubspaceEmbedding S m n (q w) := by
      rw [← hw]
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [hpb.w]
      exact Scheme.Hom.comp_apply _ _ _
    have hv₁ : π v ∈ coordinateOpen S m n := hv
    rw [hπv] at hv₁
    exact notMem_coordinateOpen S m n _ hv₁

/-- **Semi-purity** for smooth pairs over any scheme `S`: let `p : X ⟶ S` be smooth of relative dimension `d + c`, and
`i : Z ⟶ X` a closed immersion such that `Z` is smooth over `S` of relative dimension `d`. Let `K` be a complex on `S` in
degrees `≥ a`, with cohomology sheaves that are torsion, of orders invertible on `S`. Then `p^* K` has étale depth
`≥ a + 2c` along `Z`. -/
theorem hasEtaleDepthComplex_of_smooth_pair (p : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i] (d c : ℕ)
    [SmoothOfRelativeDimension (d + c) p] [SmoothOfRelativeDimension d (i ≫ p)] {U : X.Opens}
    (hU : (U : Set X) = (Set.range i)ᶜ) {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion S K) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  have hp : Smooth p := SmoothOfRelativeDimension.smooth (d + c) p
  have hip : Smooth (i ≫ p) := SmoothOfRelativeDimension.smooth d (i ≫ p)
  refine hasEtaleDepthComplex_of_coordinates p hK ht c fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := by
    have h₁ : x ∉ (U : Set X) := hx
    rw [hU] at h₁
    exact not_not.1 h₁
  obtain ⟨V, m, n, π, q, hzV, hπ, hq, hπp, hqp, hV⟩ := exists_coordinates p i hU z
  refine ⟨V, m, n, π, hzV, ?_, hπ, hπp, hV⟩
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
  lia

end Pair

/-! ### Over a field -/

section Field

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

/-- A smooth scheme over a field is locally noetherian. -/
theorem isLocallyNoetherian_of_smooth_field (f : X ⟶ Spec (.of k)) [Smooth f] : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

/-- Let `X` and `Z ⊆ X` be smooth over a field, of dimensions `m + n` and `m`. At a point `z` where the local ring of `Z`
has dimension `0`, the local ring of `X` has dimension `≤ n`. -/
theorem ringKrullDim_stalk_le_of_smooth_pair (p : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsClosedImmersion i] (m n : ℕ)
    [SmoothOfRelativeDimension (m + n) p] [SmoothOfRelativeDimension m (i ≫ p)] (z : Z)
    (hz : ringKrullDim (Z.presheaf.stalk z) = 0) : ringKrullDim (X.presheaf.stalk (i z)) ≤ n := by
  have h₁ := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth p (m + n) (i z)
  have h₂ := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth (i ≫ p) m z
  have h₃ : (i ≫ p).residueFieldTrdeg z = p.residueFieldTrdeg (i z) := by
    rw [Scheme.Hom.residueFieldTrdeg_comp, Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective i z
      (Scheme.Hom.residueFieldMap_surjective i z), add_zero]
  have h₄ (y : Spec (.of k)) : ringKrullDim ((Spec (.of k)).presheaf.stalk y) = 0 := by
    have := ringKrullDim_stalk_eq_coheight y
    rw [this]
    have h₅ : Order.coheight y = 0 := by
      rw [Order.coheight_eq_zero]
      exact fun b _ ↦ (Subsingleton.elim b y).le
    rw [h₅]
    rfl
  rw [h₃, hz, h₄, zero_add, zero_add] at h₂
  rw [h₄, zero_add, h₂] at h₁
  -- `dim + m = m + n`
  have hm : ((m : ℕ) : WithBot ℕ∞) + ringKrullDim (X.presheaf.stalk (i z)) = ((m : ℕ) : WithBot ℕ∞) + (n : ℕ) := by
    rw [add_comm, h₁]
    push_cast
    rfl
  generalize ringKrullDim (X.presheaf.stalk (i z)) = r at hm
  induction r with
  | bot => exact bot_le
  | coe r =>
    induction r with
    | top => exact absurd hm (by
        intro h
        have h₆ : ((⊤ : ℕ∞) : WithBot ℕ∞) = ((m + n : ℕ) : WithBot ℕ∞) := by
          push_cast
          rw [← h]
          rfl
        exact ENat.top_ne_natCast _ (WithBot.coe_injective h₆))
    | coe r =>
      have h₆ : ((m + r : ℕ) : WithBot ℕ∞) = ((m + n : ℕ) : WithBot ℕ∞) := by
        push_cast
        exact hm
      have h₇ : m + r = m + n := by exact_mod_cast h₆
      have h₈ : r = n := by lia
      rw [h₈]
      exact le_rfl

/-- **Semi-purity** along a smooth closed subscheme, over a field: let `p : X ⟶ Spec k` be smooth, and `i : Z ⟶ X` a closed
immersion such that `Z` is smooth over `k`. Suppose that the local rings of `X` at the points of `Z` have dimension
`≥ c`. Then `p^* K` has étale depth `≥ a + 2c` along `Z`. -/
theorem hasEtaleDepthComplex_of_smooth_pair_field (p : X ⟶ Spec (.of k)) [Smooth p] (i : Z ⟶ X) [IsClosedImmersion i]
    [Smooth (i ≫ p)] (c : ℕ) (hc : ∀ z : Z, (c : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (i z))) {U : X.Opens}
    (hU : (U : Set X) = (Set.range i)ᶜ) {K : EtaleDerived (Spec (.of k))} {a : ℤ} (hK : K.IsGE a)
    (ht : HasInvertibleTorsion (Spec (.of k)) K) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} p).obj K) (a + 2 * c) := by
  refine hasEtaleDepthComplex_of_coordinates p hK ht c fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := by
    have h₁ : x ∉ (U : Set X) := hx
    rw [hU] at h₁
    exact not_not.1 h₁
  obtain ⟨V, m, n, π, q, hzV, hπ, hq, hπp, hqp, hV⟩ := exists_coordinates p i hU z
  refine ⟨V, m, n, π, hzV, ?_, hπ, hπp, hV⟩
  -- a point of `Z ∩ V` whose local ring in `Z` has dimension `0`
  have h₁ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver (Spec (.of k)) (m + n)
  have h₂ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver (Spec (.of k)) m
  let Z' := (i ⁻¹ᵁ V).toScheme
  let i' : Z' ⟶ V.toScheme := i.resLE V (i ⁻¹ᵁ V) le_rfl
  have hi'ι : i' ≫ V.ι = (i ⁻¹ᵁ V).ι ≫ i := Scheme.Hom.resLE_comp_ι _ _
  have h₃ : SmoothOfRelativeDimension (m + n) (V.ι ≫ p) :=
    hπp ▸ SmoothOfRelativeDimension.etale_comp (m + n) π (𝔸(ULift.{u} (Fin (m + n)); Spec (.of k)) ↘ Spec (.of k))
  have h₄ : SmoothOfRelativeDimension m (i' ≫ V.ι ≫ p) := by
    rw [← Category.assoc, hi'ι, Category.assoc, ← hqp]
    exact SmoothOfRelativeDimension.etale_comp m q (𝔸(ULift.{u} (Fin m); Spec (.of k)) ↘ Spec (.of k))
  have hi' : IsClosedImmersion i' := by
    have e : i' = i ∣_ V := Scheme.Hom.resLE_eq_morphismRestrict i
    rw [e]
    infer_instance
  have hs' : Smooth (i' ≫ V.ι ≫ p) := SmoothOfRelativeDimension.smooth m _
  have hZn : IsLocallyNoetherian Z' := isLocallyNoetherian_of_smooth_field (i' ≫ V.ι ≫ p)
  obtain ⟨y, -, hy⟩ := exists_minimal_generization (X := Z') (E := Set.univ) ⟨⟨z, hzV⟩, trivial⟩
  have hy₀ : ringKrullDim (Z'.presheaf.stalk y) = 0 := by
    have h₅ : Order.coheight y = 0 := by
      rw [Order.coheight_eq_zero]
      intro b hb
      exact (hy b trivial hb).le
    rw [ringKrullDim_stalk_eq_coheight y, h₅]
    rfl
  have h₆ := ringKrullDim_stalk_le_of_smooth_pair (V.ι ≫ p) i' m n y hy₀
  have h₇ : (c : WithBot ℕ∞) ≤ ringKrullDim (V.toScheme.presheaf.stalk (i' y)) := by
    rw [ringKrullDim_stalk_opens V (i' y)]
    have h₈ : (i' y).1 = i ((i ⁻¹ᵁ V).ι y) := by
      have h₉ := congr($hi'ι y)
      exact (Scheme.Hom.comp_apply i' V.ι y).symm.trans (h₉.trans (Scheme.Hom.comp_apply _ _ _))
    rw [h₈]
    exact hc _
  exact_mod_cast h₇.trans h₆

end Field

end SGA.SGA2.ExposeXIV
