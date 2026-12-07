/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.SpreadingOutNoetherian
import SGA.SGA1.ExposeXIII.CompactificationCharts
import SGA.SGA1.ExposeXIII.CompactificationModel
import SGA.SGA1.ExposeXIII.CompactificationNormalization

/-!
# A compactification along which the open and closed subsets extend, over a finite extension of an open part of the base

Let `A` be a noetherian domain and `K` an algebraically closed field which contains `A`. Let `Z` be of finite type over `A`, `U` an open subscheme of `Z` which is given
locally by one function, and `X` a closed subscheme of `U`.

* `exists_compactification`: there are a finitely generated subalgebra `B'` of `K`, an element `b ≠ 0` of `B'`, and a finite morphism `N ⟶ Z`, over a subalgebra `B` of
  `B'`, such that the inverse image `T` of `U` in `N` is a closed subscheme of `X`, with the same points, and such that the open and closed subsets extend along `T ⟶ N`,
  after every change of base to a scheme over the part of `Spec B'` where `b` is invertible.

This is the construction of XIII 3.1, step 1) 3, up to a finite extension of the base. SGA takes `X` normal over `S`. Here it can be any scheme of finite type.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A change of base along a morphism of affine schemes is affine. -/
lemma isAffineHom_of_isPullback_spec {B K : CommRingCat.{u}} {N NK : Scheme.{u}} {p : N ⟶ Spec B} {e : NK ⟶ N} {pK : NK ⟶ Spec K} {φ : B ⟶ K}
    (h : IsPullback e pK p (Spec.map φ)) : IsAffineHom e :=
  MorphismProperty.of_isPullback h.flip inferInstance

/-- If the projection of `n⁻¹(U)` to `U` factors through a monomorphism `x : X ⟶ U`, the inverse images of `X` and of `U` are the same. -/
lemma isIso_pullback_map_of_factor {X Z N : Scheme.{u}} {U : Z.Opens} (x : X ⟶ U) [Mono x] (n : N ⟶ Z) (y : pullback n U.ι ⟶ X) (hy : y ≫ x = pullback.snd n U.ι) :
    IsIso (pullback.map n (x ≫ U.ι) n U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp)) := by
  let m : pullback n (x ≫ U.ι) ⟶ pullback n U.ι := pullback.map n (x ≫ U.ι) n U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp)
  have hm₁ : m ≫ pullback.fst n U.ι = pullback.fst n (x ≫ U.ι) := by simp [m]
  have hm₂ : m ≫ pullback.snd n U.ι = pullback.snd n (x ≫ U.ι) ≫ x := by simp [m]
  let l : pullback n U.ι ⟶ pullback n (x ≫ U.ι) := pullback.lift (pullback.fst n U.ι) y (by rw [reassoc_of% hy]; exact pullback.condition)
  have hl₁ : l ≫ pullback.fst n (x ≫ U.ι) = pullback.fst n U.ι := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd n (x ≫ U.ι) = y := pullback.lift_snd _ _ _
  refine ⟨l, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hl₁, hm₁, Category.id_comp]
    · rw [← cancel_mono x]
      simp only [Category.assoc]
      rw [reassoc_of% hl₂, hy]
      exact hm₂.trans (Category.id_comp _).symm
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hm₁, hl₁, Category.id_comp]
    · rw [Category.assoc, hm₂, reassoc_of% hl₂, hy, Category.id_comp]

section

variable {A : Type u} [CommRing A] (K : Type u) [Field K] [Algebra A K]
  {X Z : Scheme.{u}} (qZ : Z ⟶ Spec (.of A)) [LocallyOfFiniteType qZ] [QuasiCompact qZ] {U : Z.Opens} (x : X ⟶ U) [IsClosedImmersion x]

/-- The normalization over `K` of `exists_normalization_over_field`, with morphisms to `Z`. -/
lemma exists_normalization_generic :
    ∃ (NK : Scheme.{u}) (ν : NK ⟶ pullback qZ (Spec.map (CommRingCat.ofHom (algebraMap A K)))) (nK : NK ⟶ Z) (hnK : ν ≫ pullback.fst _ _ = nK), IsFinite ν ∧
      LocallyOfFinitePresentation ν ∧ IsIso (pullback.map nK (x ≫ U.ι) nK U.ι (𝟙 NK) x (𝟙 Z) (by simp) (by simp)) ∧
      (Surjective (pullback.lift (pullback.snd nK (x ≫ U.ι)) (pullback.fst nK (x ≫ U.ι) ≫ ν ≫ pullback.snd _ _) (by
        rw [← pullback.condition_assoc, ← hnK, Category.assoc, Category.assoc, Category.assoc, pullback.condition]) :
          pullback nK (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) (Spec.map (CommRingCat.ofHom (algebraMap A K)))) ∧
        IsClosedImmersion (pullback.lift (pullback.snd nK (x ≫ U.ι)) (pullback.fst nK (x ≫ U.ι) ≫ ν ≫ pullback.snd _ _) (by
        rw [← pullback.condition_assoc, ← hnK, Category.assoc, Category.assoc, Category.assoc, pullback.condition]) :
          pullback nK (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) (Spec.map (CommRingCat.ofHom (algebraMap A K))))) ∧
      ∀ (V : Z.Opens) (_ : IsAffineOpen V) (h : Γ(Z, V)), Z.basicOpen h = V ⊓ U → IsNormalOver nK V h := by
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap A K))
  let gK := pullback.fst qZ ρ
  let pK : pullback qZ ρ ⟶ Spec (.of K) := pullback.snd qZ ρ
  let UK := gK ⁻¹ᵁ U
  let xK : pullback x (gK ∣_ U) ⟶ UK := pullback.snd x (gK ∣_ U)
  let prX : pullback x (gK ∣_ U) ⟶ X := pullback.fst x (gK ∣_ U)
  have hprX : prX ≫ x = xK ≫ gK ∣_ U := pullback.condition
  have hg : (gK ∣_ U) ≫ U.ι = UK.ι ≫ gK := morphismRestrict_ι gK U
  have hgaff : IsAffineHom gK := inferInstance
  obtain ⟨NK, ν, hνf, hνp, hiso, hsurj, hclosed, hnorm⟩ := exists_normalization_over_field K pK xK
  let nK : NK ⟶ Z := ν ≫ gK
  let m : pullback ν (xK ≫ UK.ι) ⟶ pullback ν UK.ι := pullback.map ν (xK ≫ UK.ι) ν UK.ι (𝟙 NK) xK (𝟙 _) (by simp) (by simp)
  have hm : IsIso m := hiso
  have hm₁ : m ≫ pullback.fst ν UK.ι = pullback.fst ν (xK ≫ UK.ι) := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm₂ : m ≫ pullback.snd ν UK.ι = pullback.snd ν (xK ≫ UK.ι) ≫ xK := pullback.lift_snd _ _ _
  refine ⟨NK, ν, nK, rfl, hνf, hνp, ?_, ?_, ?_⟩
  · -- the inverse image of `U` lies over `X`
    let l : pullback nK U.ι ⟶ UK := (isPullback_morphismRestrict gK U).lift (pullback.snd nK U.ι) (pullback.fst nK U.ι ≫ ν) (by
      rw [Category.assoc]
      exact pullback.condition.symm)
    have hl₁ : l ≫ gK ∣_ U = pullback.snd nK U.ι := (isPullback_morphismRestrict gK U).lift_fst _ _ _
    have hl₂ : l ≫ UK.ι = pullback.fst nK U.ι ≫ ν := (isPullback_morphismRestrict gK U).lift_snd _ _ _
    let d : pullback nK U.ι ⟶ pullback ν UK.ι := pullback.lift (pullback.fst nK U.ι) l hl₂.symm
    have hd : d ≫ pullback.snd ν UK.ι = l := pullback.lift_snd _ _ _
    have hinv : inv m ≫ pullback.snd ν (xK ≫ UK.ι) ≫ xK = pullback.snd ν UK.ι := by rw [IsIso.inv_comp_eq, hm₂]
    refine isIso_pullback_map_of_factor x nK (d ≫ inv m ≫ pullback.snd ν (xK ≫ UK.ι) ≫ prX) ?_
    simp only [Category.assoc]
    rw [hprX, reassoc_of% hinv, reassoc_of% hd, hl₁]
  · -- it is a closed subscheme of `X`, with the same points
    have h₁ : IsPullback prX (xK ≫ UK.ι) (x ≫ U.ι) gK := (IsPullback.of_hasPullback x (gK ∣_ U)).paste_vert (isPullback_morphismRestrict gK U).flip.flip
    have hT : IsPullback (pullback.fst ν (xK ≫ UK.ι)) (pullback.snd ν (xK ≫ UK.ι) ≫ prX) nK (x ≫ U.ι) :=
      (IsPullback.of_hasPullback ν (xK ≫ UK.ι)).flip.paste_horiz h₁.flip.flip |>.flip
    have hQ : IsPullback prX ((xK ≫ UK.ι) ≫ pK) ((x ≫ U.ι) ≫ qZ) ρ := h₁.paste_vert (IsPullback.of_hasPullback qZ ρ)
    let θ := hT.isoPullback
    let η := hQ.isoPullback
    let v : pullback nK (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) ρ := pullback.lift (pullback.snd nK (x ≫ U.ι)) (pullback.fst nK (x ≫ U.ι) ≫ ν ≫ pK) (by
      rw [← pullback.condition_assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition])
    have hv : v = θ.inv ≫ pullback.snd ν (xK ≫ UK.ι) ≫ η.hom := by
      rw [Iso.eq_inv_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, hT.isoPullback_hom_snd, Category.assoc, hQ.isoPullback_hom_fst]
      · rw [Category.assoc, pullback.lift_snd, hT.isoPullback_hom_fst_assoc, Category.assoc, hQ.isoPullback_hom_snd, pullback.condition_assoc]
    have h₂ : Surjective v := by rw [hv]; infer_instance
    have h₃ : IsClosedImmersion v := by rw [hv]; infer_instance
    exact ⟨h₂, h₃⟩
  · intro V hV h hh
    have h₁ := hnorm (gK ⁻¹ᵁ V) (hV.preimage gK) ((gK.app V).hom h) (by
      rw [← Scheme.preimage_basicOpen, hh, Scheme.Hom.preimage_inf])
    exact h₁

variable [IsNoetherianRing A] [IsAlgClosed K]

/-- Let `A` be a noetherian ring, `K` an algebraically closed field over `A`, `Z` of finite type over `A`, `U` an open subscheme of `Z`, and `X` a closed
subscheme of `U`. Suppose that `Z` is covered by finitely many affine open subsets `V i`, in which `U` is the set where a function `h i` is invertible. Then there are
subalgebras `B ⊆ B'` of `K`, finitely generated over `A`, an element `b ≠ 0` of `B'`, and a finite morphism `N ⟶ Z ×_A B`, such that: the inverse image of `U` in `N` is a
closed subscheme of `X ×_A B`, with the same points; the open and closed subsets extend along the inclusion of this inverse image in `N`, after every change of the base to
a scheme over the part of `Spec B'` where `b` is invertible. -/
theorem exists_compactification {κ : Type} [Finite κ] (V : κ → Z.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hVc : ∀ z : Z, ∃ i, z ∈ V i)
    (h : ∀ i, Γ(Z, V i)) (hh : ∀ i, Z.basicOpen (h i) = V i ⊓ U) :
    ∃ (B B' : Subalgebra A K) (hle : B ≤ B') (_ : B'.FG) (b : B') (_ : b ≠ 0) (N : Scheme.{u}) (n : N ⟶ Z) (p : N ⟶ Spec (.of B))
      (hnp : n ≫ qZ = p ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))),
      IsFinite (pullback.lift n p hnp : N ⟶ pullback qZ (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ∧
      IsIso (pullback.map n (x ≫ U.ι) n U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp)) ∧
      Surjective (pullback.lift (pullback.snd n (x ≫ U.ι)) (pullback.fst n (x ≫ U.ι) ≫ p) (by
        rw [← pullback.condition_assoc, Category.assoc, hnp]) : pullback n (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ∧
      IsClosedImmersion (pullback.lift (pullback.snd n (x ≫ U.ι)) (pullback.fst n (x ≫ U.ι) ≫ p) (by
        rw [← pullback.condition_assoc, Category.assoc, hnp]) : pullback n (x ≫ U.ι) ⟶ pullback ((x ≫ U.ι) ≫ qZ) (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ∧
      ∀ ⦃S' P' U' : Scheme.{u}⦄ (t : S' ⟶ Spec (.of B')) (p' : P' ⟶ S') (g : P' ⟶ N),
        IsPullback g p' p (t ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)) →
        Set.range t ⊆ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B')) → ∀ (j' : U' ⟶ P') [IsOpenImmersion j'], Set.range j' = g ⁻¹' (n ⁻¹' U) → ExtendsClopens j' := by
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian qZ
  have hZc : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace qZ
  have hZn' : IsNoetherian Z := { }
  obtain ⟨NK, ν, nK, hnK, hνf, hνp, hiso, ⟨hsurj, hclo⟩, hnorm⟩ := exists_normalization_generic K qZ x
  let E := Algebra.FGSubalgebra.schemeDiagram A K
  let c := Algebra.FGSubalgebra.specCone A K
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone A K
  let j₀ : (Algebra.FGSubalgebra A K)ᵒᵖ := op ⟨⊥, Subalgebra.fg_bot⟩
  let s (i : (Algebra.FGSubalgebra A K)ᵒᵖ) : E.obj i ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A i.unop.1))
  let ρ : c.pt ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hρ : c.π.app j₀ ≫ s j₀ = ρ := (Spec.map_comp _ _).symm
  have hEs {i i' : (Algebra.FGSubalgebra A K)ᵒᵖ} (g : i ⟶ i') : E.map g ≫ s i' = s i := (Spec.map_comp _ _).symm
  have hxp : LocallyOfFinitePresentation x := inferInstance
  have hqZp : LocallyOfFinitePresentation qZ := inferInstance
  obtain ⟨k, N, n, p, hnp, e, hfin, -, hNiso, hNsurj, hNclo, hen, hN⟩ :=
    exists_finite_model hc s hEs j₀ qZ x hρ ν nK hnK hiso hsurj hclo
  let B : Subalgebra A K := k.unop.1
  have hB : B.FG := k.unop.2
  have hft : Algebra.FiniteType A B := (Subalgebra.fg_iff_finiteType _).1 hB
  have hBn : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let lam : N ⟶ pullback qZ (s k) := pullback.lift n p hnp
  have hlam₁ : lam ≫ pullback.fst qZ (s k) = n := pullback.lift_fst _ _ _
  have hlam₂ : lam ≫ pullback.snd qZ (s k) = p := pullback.lift_snd _ _ _
  have hska : IsAffineHom (s k) := inferInstance
  have hnaff : IsAffineHom n := by
    rw [← hlam₁]
    infer_instance
  have hpft : LocallyOfFiniteType p := by
    rw [← hlam₂]
    infer_instance
  -- the charts
  let W (i : κ) : N.Opens := n ⁻¹ᵁ V i
  have hW (i : κ) : IsAffineOpen (W i) := (hV i).preimage n
  let a (i : κ) : Spec Γ(N, W i) ⟶ N := (hW i).fromSpec
  have hao (i : κ) : IsOpenImmersion (a i) := inferInstanceAs (IsOpenImmersion (hW i).fromSpec)
  let p₁ : N ⟶ Spec (.of B) := p
  choose φ hφ using fun i ↦ Spec.map_surjective (a i ≫ p₁)
  let _ (i : κ) : Algebra B Γ(N, W i) := (φ i).hom.toAlgebra
  have ha (i : κ) : a i ≫ p₁ = Spec.map (CommRingCat.ofHom (algebraMap B Γ(N, W i))) := (hφ i).symm
  have hAft (i : κ) : Algebra.FiniteType B Γ(N, W i) := by
    have h₁ : LocallyOfFiniteType (Spec.map (φ i)) := by
      rw [hφ i]
      have h₂ : LocallyOfFiniteType p₁ := hpft
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h₁
  let hA (i : κ) : Γ(N, W i) := (n.app (V i)).hom (h i)
  -- the functions over `K`
  have hN' : IsPullback e (ν ≫ pullback.snd qZ ρ) p₁ (Spec.map (CommRingCat.ofHom (algebraMap B K))) := hN
  have heaff : IsAffineHom e := isAffineHom_of_isPullback_spec hN'
  have hK (i : κ) : (1 : K) ⊗ₜ[B] hA i ∈ nonZeroDivisors (K ⊗[B] Γ(N, W i)) ∧
      ∀ (r : ℕ) (y : Fin r → K ⊗[B] Γ(N, W i)), (1 : K) ⊗ₜ[B] hA i ∈ Ideal.span (Set.range y) → IsColonAlong ((1 : K) ⊗ₜ[B] hA i) y := by
    obtain ⟨ε, hε⟩ := exists_ringEquiv_of_isPullback hN' (hW i) (ha i)
    have h₁ : IsNormalOver (e ≫ n) (V i) (h i) := by
      rw [hen]
      exact hnorm (V i) (hV i) (h i) (hh i)
    let R₁ := Γ(NK, e ⁻¹ᵁ W i)
    let k₁ : R₁ := (e.app (W i)).hom (hA i)
    have h₂ : k₁ ∈ nonZeroDivisors R₁ ∧ ∀ (r : ℕ) (y : Fin r → R₁), k₁ ∈ Ideal.span (Set.range y) → IsColonAlong k₁ y := h₁.isColonAlong ((hW i).preimage e)
    have hεh : ε ((1 : K) ⊗ₜ[B] hA i) = k₁ := hε (hA i)
    constructor
    · rw [mem_nonZeroDivisors_iff_right]
      intro a₀ ha₀
      apply ε.injective
      rw [map_zero]
      refine (mem_nonZeroDivisors_iff_right.1 h₂.1) (ε a₀) ?_
      rw [← hεh, ← map_mul, ha₀, map_zero]
    · intro r y hy
      refine IsColonAlong.of_ringEquiv ε hεh (x₂ := fun i ↦ ε (y i)) (fun i ↦ rfl) (h₂.2 r _ ?_)
      rw [← hεh]
      have h₃ := (mem_iff_mem_map_ringEquiv ε).1 hy
      rwa [map_span_range_ringEquiv ε (x₂ := fun i ↦ ε (y i)) (fun i ↦ rfl)] at h₃
  obtain ⟨B', hle, hB', b, hb, H⟩ := exists_isBoundaryModel_subalgebra K hB (fun i ↦ Γ(N, W i)) hA (fun i ↦ (hK i).1) (fun i ↦ (hK i).2)
  let _ : Algebra B B' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  choose r y H using H
  refine ⟨B, B', hle, hB', b, hb, N, n, p₁, hnp, hfin, hNiso, hNsurj, hNclo, fun S' P' U' t p' g hP ht j' _ hj' ↦ ?_⟩
  refine extendsClopens_of_isBoundaryModel_baseChange (B := B) (B' := B') p₁ (fun i ↦ Γ(N, W i)) a ha (fun z ↦ ?_) H (fun i ↦ ?_) hP ht j' hj'
  · obtain ⟨i, hi⟩ := hVc (n z)
    refine ⟨i, ?_⟩
    have h₁ : Set.range (a i) = (W i : Set N) := (hW i).range_fromSpec
    rw [h₁]
    exact hi
  · have h₁ : N.basicOpen (hA i) = W i ⊓ n ⁻¹ᵁ U := by
      have h₂ : N.basicOpen (hA i) = n ⁻¹ᵁ Z.basicOpen (h i) := (Scheme.preimage_basicOpen n (h i)).symm
      rw [h₂, hh, Scheme.Hom.preimage_inf]
    have h₂ : (hW i).fromSpec ⁻¹ᵁ (W i ⊓ n ⁻¹ᵁ U) = PrimeSpectrum.basicOpen (hA i) := by rw [← h₁]; exact (hW i).fromSpec_preimage_basicOpen (hA i)
    ext z
    have h₃ : z ∈ (hW i).fromSpec ⁻¹ᵁ (W i ⊓ n ⁻¹ᵁ U) ↔ z ∈ PrimeSpectrum.basicOpen (hA i) := by rw [h₂]
    refine Iff.trans ?_ h₃
    constructor
    · intro hz
      refine ⟨?_, hz⟩
      have h₄ : Set.range (a i) = (W i : Set N) := (hW i).range_fromSpec
      have h₅ : a i z ∈ Set.range (a i) := ⟨z, rfl⟩
      rw [h₄] at h₅
      exact h₅
    · exact fun hz ↦ hz.2

end

end SGA.SGA1.ExposeXIII
