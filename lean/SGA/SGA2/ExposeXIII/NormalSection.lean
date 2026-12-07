/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIII.Connectedness
import SGA.SGA2.ExposeXIII.FundamentalGroup
import SGA.SGA1.ExposeVIII.QuasiFiniteOpenInFinite
import SGA.SGA1.ExposeIII.LocalComponents
import SGA.SGA1.ExposeIX.CompleteLocal
import SGA.SGA1.ExposeI.NormalCoveringsScheme
import SGA.SGA1.ExposeV.NormalBaseScheme
import SGA.Foundations.CommAlg.NormalFiniteType
import SGA.Foundations.Dimension.Integral
import StacksFrontier.AlgebraicGeometry.FormalGeometry.ComparisonInjectivityClosed
import StacksFrontier.AlgebraicGeometry.FormalGeometry.QuotientRestriction
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre

/-!
# SGA 2, XIII.2.4: sections of the punctured spectrum of a normal complete local ring

Let `A` be a complete normal noetherian local ring of dimension `≥ k + 2`, and `f_1, …, f_k` elements of its maximal ideal
`𝔪`. Put `X' = Spec(A) ∖ {𝔪}` and `Y' = X' ∩ V(f_1, …, f_k)`. Then `Y'` is connected, and `π₁(Y') → π₁(X')` is surjective
(`normalSectionStatement`).

The proof. Let `E → X'` be a connected étale covering. Then `E` is integral, and `E` is the part over `X'` of the spectrum of
a finite `A`-algebra `B` which is a domain. `B` is a complete local ring of the same dimension, and no closed subset other
than `Spec(B)` itself disconnects `Spec(B)`. So, by XIII.2.1 for `B`, the part of `E` over `Y'` is connected. (SGA refers to SGA
1 X.2.11 here.)
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing PrimeSpectrum TopologicalSpace

noncomputable section

namespace SGA.SGA2.ExposeXIII

open SGA.SGA1.ExposeV
open Stacks.Algebraization (minDimDisconnectingClosed minDimIrreducibleComponent idealSheafNearVanishing)
open Stacks.LocalCohomology (complementZeroLocus)

/-- XIII.2.1 for a complete local domain `B` of dimension `≥ k + 2`: `V(f_1, …, f_k) ∖ {𝔪}` is connected. -/
theorem isConnected_zeroLocus_diff_of_isDomain (B : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (k : ℕ) (hdim : ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B)
    (f : Fin k → B) (hf : ∀ i, f i ∈ maximalIdeal B) :
    IsConnected (zeroLocus (Ideal.span (Set.range f) : Set B) \ {closedPoint B}) := by
  have huniv : topologicalKrullDim (Set.univ : Set (PrimeSpectrum B)) = ringKrullDim B := by
    have h := Stacks.Spectrum.LocalDimensionFormula.topologicalKrullDim_zeroLocus (⊥ : Ideal B)
    rw [show zeroLocus ((⊥ : Ideal B) : Set B) = Set.univ from zeroLocus_bot] at h
    rw [h]
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B)
  have hirr : IrreducibleSpace (PrimeSpectrum B) := inferInstance
  refine isConnected_zeroLocus_diff_closedPoint k k le_rfl ?_ ?_ f hf
  · -- a closed subset with a disconnected complement is everything
    obtain ⟨⟨Z, hZ, hZc, hZd⟩, -⟩ :=
      Stacks.Algebraization.exists_isClosed_not_isConnected_compl_topologicalKrullDim_eq_minDim (A := B)
    have hZu : Z = Set.univ := by
      by_contra hne
      refine hZc ?_
      have hne' : (Zᶜ).Nonempty := by
        rw [Set.nonempty_compl]
        exact hne
      exact ⟨hne', ((PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum B)).open_subset
        (isOpen_compl_iff.2 hZ) (Set.subset_univ _)).isPreconnected⟩
    rw [hZu, huniv] at hZd
    rw [hZd] at hdim
    have h₁ : k + 2 ≤ minDimDisconnectingClosed (PrimeSpectrum B) := by exact_mod_cast hdim
    omega
  · obtain ⟨⟨C, hC, hCd⟩, -⟩ :=
      Stacks.Algebraization.exists_irreducibleComponent_topologicalKrullDim_eq_minDim (A := B)
    have hCu : C = Set.univ := by
      rw [irreducibleComponents_eq_singleton] at hC
      exact hC
    rw [hCu, huniv] at hCd
    rw [hCd] at hdim
    exact_mod_cast hdim

section Covering

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
  [IsAdicComplete (maximalIdeal A) A] {k : ℕ} (f : Fin k → A)

omit [IsDomain A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] in
/-- The points of the closed subscheme `Y'` of `X'`. -/
theorem mem_range_subschemeι_iff (x : (complementZeroLocus A (maximalIdeal A) : Scheme.{u})) :
    x ∈ Set.range (idealSheafNearVanishing A (Ideal.span (Set.range f)) (maximalIdeal A)).subschemeι ↔
      ∀ i, f i ∈ ((complementZeroLocus A (maximalIdeal A)).ι x).asIdeal := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  constructor
  · intro hx i
    exact Stacks.Algebraization.support_baseIdealSheaf_le _ _ hx (Ideal.subset_span ⟨i, rfl⟩)
  · intro hx
    refine Stacks.Algebraization.mem_support_baseIdealSheaf _ _ (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact hx i

variable (hdim : ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A) (hf : ∀ i, f i ∈ maximalIdeal A)

include hdim hf in
/-- The main step: if `E` is integral, and finite and dominant over `X'`, the part of `E` over `Y'` is connected. -/
theorem connectedSpace_pullback_subschemeι {E : Scheme.{u}} [IsIntegral E]
    (g : E ⟶ (complementZeroLocus A (maximalIdeal A) : Scheme.{u})) [IsFinite g] [IsDominant g] :
    ConnectedSpace ↥(pullback g
      (idealSheafNearVanishing A (Ideal.span (Set.range f)) (maximalIdeal A)).subschemeι) := by
  let X' := complementZeroLocus A (maximalIdeal A)
  let J := idealSheafNearVanishing A (Ideal.span (Set.range f)) (maximalIdeal A)
  -- `E` is open in a finite scheme over `Spec(A)`
  obtain ⟨Z, i₀, q₀, hi₀, hq₀, hiq₀⟩ :=
    SGA.SGA1.ExposeVIII.exists_isOpenImmersion_isFinite_of_isNoetherian (g ≫ X'.ι)
  have hZ : IsAffine Z := isAffine_of_isAffineHom q₀
  let C := Γ(Z, ⊤)
  let φ : CommRingCat.of A ⟶ C := Spec.preimage (Z.isoSpec.inv ≫ q₀)
  have hφ : Spec.map φ = Z.isoSpec.inv ≫ q₀ := Spec.map_preimage _
  have hφf : φ.hom.Finite := (IsFinite.SpecMap_iff φ).1 (by rw [hφ]; infer_instance)
  let i : E ⟶ Spec C := i₀ ≫ Z.isoSpec.hom
  have hi : IsOpenImmersion i := inferInstance
  have hiq : i ≫ Spec.map φ = g ≫ X'.ι := by
    rw [hφ, Category.assoc, Iso.hom_inv_id_assoc, hiq₀]
  have hiqx (e : E) : (Spec.map φ (i e) : Spec (.of A)) = X'.ι (g e) := by
    rw [← Scheme.Hom.comp_apply, hiq, Scheme.Hom.comp_apply]
  -- the closure of `E` is the spectrum of a domain `B`
  let η : E := genericPoint E
  let P : Ideal C := (i η).asIdeal
  have hP : P.IsPrime := (i η).isPrime
  let B : Type u := C ⧸ P
  let _ : Algebra A C := φ.hom.toAlgebra
  have : Module.Finite A C := hφf
  have : Module.Finite A B := inferInstance
  have : IsDomain B := inferInstanceAs (IsDomain (C ⧸ P))
  have : HenselianLocalRing A := SGA.SGA1.ExposeIX.henselianLocalRing_of_isAdicComplete A
  have : IsLocalRing B := HenselianLocalRing.isLocalRing_of_finite_of_isDomain A B
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : IsAdicComplete (maximalIdeal B) B := SGA.SGA1.ExposeIII.isAdicComplete_maximalIdeal_of_finite (A := A)
  have hloc : IsLocalHom (algebraMap A B) := SGA.SGA1.ExposeIII.isLocalHom_of_finite
  -- `A → B` is injective, so `B` has the same dimension
  have hinj : Function.Injective (algebraMap A B) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot]
    have h₁ : (⊥ : Ideal B).comap (algebraMap A B) = (X'.ι (g η)).asIdeal := by
      rw [← hiqx η]
      have h₂ : algebraMap A B = (Ideal.Quotient.mk P).comp φ.hom := rfl
      rw [h₂, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      rfl
    rw [h₁, eq_bot_iff]
    have hgen : IsGenericPoint (X'.ι (g η)) (Set.univ : Set (Spec (.of A))) := by
      have hX' : IsDominant X'.ι := by
        refine ⟨?_⟩
        rw [DenseRange, Scheme.Opens.range_ι]
        refine X'.2.dense ?_
        have hne : Nonempty E := inferInstance
        obtain ⟨e⟩ := hne
        exact ⟨X'.ι (g e), (g e).2⟩
      have hd : DenseRange (g ≫ X'.ι) := (inferInstance : IsDominant (g ≫ X'.ι)).denseRange
      have h₂ := (genericPoint_spec E).image (g ≫ X'.ι).continuous
      rw [Set.image_univ, hd.closure_range] at h₂
      exact h₂
    have h₃ : (⊥ : PrimeSpectrum A) ∈ closure {(X'.ι (g η) : PrimeSpectrum A)} := by
      rw [show closure {(X'.ι (g η) : PrimeSpectrum A)} = Set.univ from hgen]
      trivial
    exact (PrimeSpectrum.le_iff_mem_closure _ _).2 h₃
  have hdimB : ringKrullDim B = ringKrullDim A := by
    have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hinj
    exact ringKrullDim_eq_of_isIntegral (R := A) (S := B)
  have hconn := isConnected_zeroLocus_diff_of_isDomain B k (hdimB ▸ hdim) (fun j ↦ algebraMap A B (f j)) fun j ↦
    (mem_maximalIdeal _).2 fun hu ↦ (mem_maximalIdeal _).1 (hf j) (hloc.map_nonunit _ hu)
  -- the image of `E`
  have hrange (x : Spec C) : x ∈ Set.range i ↔ P ≤ x.asIdeal ∧ Spec.map φ x ∈ X' := by
    constructor
    · rintro ⟨e, rfl⟩
      refine ⟨?_, ?_⟩
      · have h₁ : i η ⤳ i e := (genericPoint_specializes e).map i.continuous
        exact (PrimeSpectrum.le_iff_specializes _ _).2 h₁
      · rw [hiqx]
        exact (g e).2
    · rintro ⟨hPx, hx⟩
      let O : (Spec C).Opens := Spec.map φ ⁻¹ᵁ X'
      have hsub : Set.range i ⊆ Set.range O.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨e, rfl⟩
        change Spec.map φ (i e) ∈ X'
        rw [hiqx]
        exact (g e).2
      let j : E ⟶ O.toScheme := IsOpenImmersion.lift O.ι i hsub
      have hj : j ≫ O.ι = i := IsOpenImmersion.lift_fac _ _ _
      have hjg : j ≫ (Spec.map φ ∣_ X') = g := by
        rw [← cancel_mono X'.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hj, hiq]
      have hjp : IsProper j := by
        have h₁ : IsProper (j ≫ (Spec.map φ ∣_ X')) := by rw [hjg]; infer_instance
        exact IsProper.of_comp j (Spec.map φ ∣_ X')
      have hcl : IsClosed (Set.range j) := j.isClosedMap.isClosed_range
      let x' : O.toScheme := ⟨x, hx⟩
      have hs : j η ⤳ x' := by
        have h₁ : O.ι (j η) ⤳ O.ι x' := by
          rw [← Scheme.Hom.comp_apply, hj]
          exact (PrimeSpectrum.le_iff_specializes _ _).1 hPx
        exact O.ι.isOpenEmbedding.isInducing.specializes_iff.1 h₁
      obtain ⟨e, he⟩ := hs.mem_closed hcl ⟨η, rfl⟩
      refine ⟨e, ?_⟩
      rw [← hj, Scheme.Hom.comp_apply, he]
      rfl
  -- the part over `Y'`, as a subset of `Spec(C)`
  let s : ↥(pullback g J.subschemeι) → Spec C := fun z ↦ i (pullback.fst g J.subschemeι z)
  have hs : Topology.IsEmbedding s :=
    i.isOpenEmbedding.isEmbedding.comp (pullback.fst g J.subschemeι).isClosedEmbedding.isEmbedding
  have hsr : Set.range s = PrimeSpectrum.comap (Ideal.Quotient.mk P) ''
      (zeroLocus (Ideal.span (Set.range fun j ↦ algebraMap A B (f j)) : Set B) \ {closedPoint B}) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      let e := pullback.fst g J.subschemeι z
      obtain ⟨hPe, hXe⟩ := (hrange (i e)).1 ⟨e, rfl⟩
      have hfe : ∀ l, f l ∈ (X'.ι (g e)).asIdeal := by
        refine (mem_range_subschemeι_iff f (g e)).1 ⟨pullback.snd g J.subschemeι z, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      rw [← hiqx e] at hfe
      have hmem : i e ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P)) := by
        rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
        exact hPe
      obtain ⟨y, hy⟩ := hmem
      refine ⟨y, ⟨?_, ?_⟩, hy⟩
      · rw [zeroLocus_span, mem_zeroLocus]
        rintro _ ⟨l, rfl⟩
        have h₁ := hfe l
        rw [← hy] at h₁
        exact h₁
      · intro hyc
        rw [Set.mem_singleton_iff] at hyc
        refine hXe ?_
        rw [← hy, hyc]
        change maximalIdeal A ≤ (maximalIdeal B).comap ((Ideal.Quotient.mk P).comp φ.hom)
        exact ((local_hom_TFAE (algebraMap A B)).out 1 4).1 hloc
    · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
      have hx : Spec.map φ (PrimeSpectrum.comap (Ideal.Quotient.mk P) y) ∈ X' := by
        intro hm
        refine hy₂ ?_
        rw [Set.mem_singleton_iff]
        -- a prime ideal of `B` over the maximal ideal of `A` is maximal
        have h₁ : y.asIdeal.comap (algebraMap A B) = maximalIdeal A :=
          le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hm
        have h₂ : y.asIdeal.IsMaximal := by
          have h₃ : (y.asIdeal.comap (algebraMap A B)).IsMaximal := by rw [h₁]; infer_instance
          exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap y.asIdeal h₃
        exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal h₂)
      have hPx : P ≤ (PrimeSpectrum.comap (Ideal.Quotient.mk P) y).asIdeal := by
        intro a ha
        change Ideal.Quotient.mk P a ∈ y.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
        exact zero_mem _
      obtain ⟨e, he⟩ := (hrange _).2 ⟨hPx, hx⟩
      have hge : g e ∈ Set.range J.subschemeι := by
        refine (mem_range_subschemeι_iff f (g e)).2 fun l ↦ ?_
        rw [← hiqx e, he]
        change algebraMap A B (f l) ∈ y.asIdeal
        exact hy₁ (Ideal.subset_span ⟨l, rfl⟩)
      obtain ⟨w, hw⟩ := hge
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := J.subschemeι) e w hw.symm
      exact ⟨z, (congrArg i hz).trans he⟩
  have hSc : _root_.IsConnected (Set.range s) := by
    rw [hsr]
    exact hconn.image _ (PrimeSpectrum.continuous_comap _).continuousOn
  have hR : ConnectedSpace ↥(Set.range s) := isConnected_iff_connectedSpace.1 hSc
  exact hs.toHomeomorph.symm.surjective.connectedSpace hs.toHomeomorph.symm.continuous

end Covering

/-- **XIII.2.4**: let `A` be a complete normal noetherian local ring of dimension `≥ k + 2`, and `f_1, …, f_k ∈ 𝔪`. Then
`Y' = (Spec(A) ∖ {𝔪}) ∩ V(f_1, …, f_k)` is connected, and `π₁(Y') → π₁(Spec(A) ∖ {𝔪})` is surjective. -/
theorem normalSectionStatement : NormalSectionStatement.{u} := by
  intro A _ _ _ _ _ _ k hdim f hf
  let X' := complementZeroLocus A (maximalIdeal A)
  let J := idealSheafNearVanishing A (Ideal.span (Set.range f)) (maximalIdeal A)
  -- `X'` is integral and normal
  have hne : Nonempty X'.toScheme := by
    refine ⟨⟨(⊥ : PrimeSpectrum A), fun hm ↦ ?_⟩⟩
    have h₁ : maximalIdeal A = ⊥ := le_bot_iff.1 hm
    have h₂ : ringKrullDim A = 0 := ringKrullDim_eq_zero_of_isField ((isField_iff_maximalIdeal_eq).2 h₁)
    rw [h₂] at hdim
    have h₃ : (k + 2 : ℕ) ≤ 0 := by exact_mod_cast hdim
    omega
  have hint : IsIntegral X'.toScheme := inferInstance
  have hnorm : IsNormal X'.toScheme := by
    have : IsNormal (Spec (CommRingCat.of A)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed A
    exact AlgebraicGeometry.isNormal_of_isOpenImmersion X'.ι
  have hcon : ConnectedSpace J.subscheme := by
    have h₁ := connectedSpace_pullback_subschemeι f hdim hf (𝟙 X'.toScheme)
    exact (pullback.snd (𝟙 X'.toScheme) J.subschemeι).homeomorph.surjective.connectedSpace
      (pullback.snd (𝟙 X'.toScheme) J.subschemeι).homeomorph.continuous
  refine ⟨hcon, fun Ω _ _ y ↦ ?_⟩
  have : PreGaloisCategory.PreservesIsConnected (FEt.pullback J.subschemeι) :=
    ⟨fun {E} _ ↦ by
      let g : E.left ⟶ X'.toScheme := E.hom
      have h₁ : ConnectedSpace E.left := FEt.connectedSpace_of_isConnected E
      have h₂ : IsFinite g := E.prop.1
      have h₃ : Etale g := E.prop.2
      have h₄ : IsIntegral E.left := SGA.SGA1.ExposeI.isIntegral_of_isFinite_of_etale_of_connectedSpace g
      have hne' : Nonempty E.left := h₁.toNonempty
      have hirr : IrreducibleSpace X'.toScheme := inferInstance
      have h₅ : IsDominant g := SGA.SGA1.ExposeI.isDominant_of_etale g
      have h₆ : ConnectedSpace ((FEt.pullback J.subschemeι).obj E).left :=
        connectedSpace_pullback_subschemeι (E := E.left) f hdim hf g
      exact FEt.isConnected_of_connectedSpace ((FEt.pullback J.subschemeι).obj E)⟩
  exact autMap_surjective _ _ fun _ _ ↦ PreGaloisCategory.PreservesIsConnected.preserves

end SGA.SGA2.ExposeXIII
