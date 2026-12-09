/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ArtinianFiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.ClosedImmersionInfinitesimal
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# SGA 3, Exposé VI_A, 2.5.1 (ii): immersions over an artinian base

Let `A` be an artinian local ring with residue field `k`, and `u : X ⟶ Y` a morphism of
`A`-schemes. If `u ⊗_A k` is an immersion (resp. a closed immersion), so is `u`
(`isImmersion_of_isArtinianRing`, `isClosedImmersion_of_isArtinianRing`). More generally `k` may be
`A / I` for a nilpotent finitely generated ideal `I`.

Closed immersions: `Y ⊗_A (A / I) ⟶ Y` is a closed immersion, bijective on points, and of finite
presentation since `I` is finitely generated, so Stacks 0896
(`isClosedImmersion_of_infinitesimal_baseChange`) applies. Immersions: the open `W₀` of
`Y ⊗_A (A / I)` in which `u ⊗_A (A / I)` is a closed immersion (`coborderRange`) is the preimage of
an open `V` of `Y`, which contains the image of `u`; over `V`, `u` is a closed immersion by the
first case (`isImmersion_of_infinitesimal_baseChange`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeVIA

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- The closed immersion `Spec (A / I) ⟶ Spec A` is of finite presentation if `I` is finitely
generated. -/
lemma finitePresentation_spec_quotient (hfg : I.FG) :
    FinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) := by
  refine ⟨?_, inferInstance, inferInstance⟩
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective
    (by rw [CommRingCat.hom_ofHom]; erw [Ideal.mk_ker]; exact hfg)

/-- The base change of `u : X ⟶ Y` along `Y ×_S S' ⟶ Y` is the base change of `u` over `S`. -/
lemma pullback_snd_pullback_fst_eq {X Y S S' : Scheme.{u}} (f : Y ⟶ S) (q : S' ⟶ S) (u : X ⟶ Y) :
    pullback.snd u (pullback.fst f q) = (pullbackRightPullbackFstIso f q u).hom ≫
      pullback.map (u ≫ f) q f q u (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackRightPullbackFstIso_hom_fst,
      pullback.condition]
  · rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackRightPullbackFstIso_hom_snd]

/-- **VI_A 2.5.1 (ii)**, closed immersions: let `I` be a nilpotent finitely generated ideal of `A`
(for example the maximal ideal of an artinian local ring), and `u : X ⟶ Y` a morphism of
`A`-schemes. If `u ⊗_A (A / I)` is a closed immersion, so is `u` (Stacks 0896). -/
theorem isClosedImmersion_of_isNilpotent (hI : IsNilpotent I) (hfg : I.FG) {X Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) (u : X ⟶ Y)
    (h : IsClosedImmersion (pullback.map (u ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) f
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) u (𝟙 _) (𝟙 _) (by simp) (by simp))) :
    IsClosedImmersion u := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))
  let g := pullback.fst f q
  have hq : Surjective q := surjective_spec_quotient hI
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hgs : Surjective g := inferInstance
  have hgb : Function.Bijective g.base := ⟨g.isClosedEmbedding.injective, hgs.surj⟩
  have : IsClosedImmersion (pullback.snd u g) := by
    rw [pullback_snd_pullback_fst_eq]
    infer_instance
  have hfp := finitePresentation_spec_quotient hfg (A := A)
  have hgfp : FinitePresentation g := by
    obtain ⟨h1, h2, h3⟩ := hfp
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  exact isClosedImmersion_of_infinitesimal_baseChange u g hgb (Or.inr hgfp)


/-- **VI_A 2.5.1 (ii)**, immersions, in the form of Stacks 0896: if the base change of `u` along a
point-bijective closed immersion `g` of finite presentation is an immersion, so is `u`. -/
theorem isImmersion_of_infinitesimal_baseChange {X S S' : Scheme.{u}} (u : X ⟶ S) (g : S' ⟶ S)
    [IsClosedImmersion g] (hg : Function.Bijective g.base) (hgfp : FinitePresentation g)
    [IsImmersion (pullback.snd u g)] : IsImmersion u := by
  let u₀ := pullback.snd u g
  let W₀ := u₀.coborderRange
  have : Surjective g := ⟨hg.2⟩
  -- the open subset `V` of `S` with `g⁻¹ V = W₀`
  have hopen : IsOpen (g.base '' (W₀ : Set S')) := by
    have h1 : g.base '' (W₀ : Set S') = (g.base '' (W₀ : Set S')ᶜ)ᶜ := by
      rw [Set.image_compl_eq hg, compl_compl]
    rw [h1, isOpen_compl_iff]
    exact g.isClosedEmbedding.isClosedMap _ W₀.2.isClosed_compl
  let V : S.Opens := ⟨_, hopen⟩
  have hV : g ⁻¹ᵁ V = W₀ := TopologicalSpace.Opens.ext (Set.preimage_image_eq _ hg.1)
  have hrange : Set.range u ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    obtain ⟨x₀, rfl⟩ := (pullback.fst u g).surjective x
    refine ⟨u₀ x₀, subset_coborder ⟨x₀, rfl⟩, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  let u' : X ⟶ V := IsOpenImmersion.lift V.ι u hrange
  have hu' : u' ≫ V.ι = u := IsOpenImmersion.lift_fac _ _ _
  let g' := pullback.fst V.ι g
  have hg' : Function.Bijective g'.base := ⟨g'.isClosedEmbedding.injective, g'.surjective⟩
  have hg'fp : FinitePresentation g' := by
    obtain ⟨h1, h2, h3⟩ := hgfp
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  -- the base change of `u'` is the closed part of `u₀`
  let k := pullback.snd V.ι g
  have hk : Set.range k = Set.range W₀.ι := by
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι, hV, Scheme.Opens.range_ι]
  let ε := IsOpenImmersion.isoOfRangeEq k W₀.ι hk
  let e : pullback u' g' ≅ pullback u g :=
    pullbackRightPullbackFstIso V.ι g u' ≪≫ asIso (pullback.map (u' ≫ V.ι) g u g (𝟙 _) (𝟙 _) (𝟙 _)
      (by rw [hu', Category.id_comp, Category.comp_id]) (by simp))
  have he : pullback.snd u' g' ≫ k = e.hom ≫ u₀ := by
    simp only [e, Iso.trans_hom, asIso_hom, Category.assoc, u₀, pullback.lift_snd, Category.comp_id,
      pullbackRightPullbackFstIso_hom_snd, k, g']
  have hcl : pullback.snd u' g' = e.hom ≫ u₀.liftCoborder ≫ ε.inv := by
    rw [← cancel_mono ε.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← cancel_mono W₀.ι, Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, he, Category.assoc,
      Scheme.Hom.liftCoborder_ι]
  have : IsClosedImmersion (pullback.snd u' g') := by
    rw [hcl]
    infer_instance
  have : IsClosedImmersion u' :=
    isClosedImmersion_of_infinitesimal_baseChange u' g' hg' (Or.inr hg'fp)
  rw [← hu']
  infer_instance


/-- **VI_A 2.5.1 (ii)**, immersions: let `I` be a nilpotent finitely generated ideal of `A`, and
`u : X ⟶ Y` a morphism of `A`-schemes. If `u ⊗_A (A / I)` is an immersion, so is `u`. -/
theorem isImmersion_of_isNilpotent (hI : IsNilpotent I) (hfg : I.FG) {X Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) (u : X ⟶ Y)
    (h : IsImmersion (pullback.map (u ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))))
      f (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))) u (𝟙 _) (𝟙 _) (by simp) (by simp))) :
    IsImmersion u := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))
  let g := pullback.fst f q
  have hq : Surjective q := surjective_spec_quotient hI
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hgb : Function.Bijective g.base := ⟨g.isClosedEmbedding.injective, g.surjective⟩
  have : IsImmersion (pullback.snd u g) := by
    rw [pullback_snd_pullback_fst_eq]
    infer_instance
  have hgfp : FinitePresentation g := by
    obtain ⟨h1, h2, h3⟩ := finitePresentation_spec_quotient hfg (A := A)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  exact isImmersion_of_infinitesimal_baseChange u g hgb hgfp

/-- The maximal ideal of an artinian local ring is nilpotent and finitely generated. -/
lemma isNilpotent_and_fg_maximalIdeal [IsArtinianRing A] [IsLocalRing A] :
    IsNilpotent (IsLocalRing.maximalIdeal A) ∧ (IsLocalRing.maximalIdeal A).FG := by
  refine ⟨?_, IsNoetherian.noetherian _⟩
  rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

/-- **VI_A 2.5.1 (ii)**, as in SGA: over an artinian local ring `A` with residue field `k`, if
`u ⊗_A k` is a closed immersion, so is `u`. -/
theorem isClosedImmersion_of_isArtinianRing [IsArtinianRing A] [IsLocalRing A] {X Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) (u : X ⟶ Y)
    (h : IsClosedImmersion (pullback.map (u ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ IsLocalRing.maximalIdeal A)))) f
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ IsLocalRing.maximalIdeal A)))) u (𝟙 _) (𝟙 _)
      (by simp) (by simp))) :
    IsClosedImmersion u :=
  isClosedImmersion_of_isNilpotent isNilpotent_and_fg_maximalIdeal.1
    isNilpotent_and_fg_maximalIdeal.2 f u h

/-- **VI_A 2.5.1 (ii)**, as in SGA: over an artinian local ring `A` with residue field `k`, if
`u ⊗_A k` is an immersion, so is `u`. -/
theorem isImmersion_of_isArtinianRing [IsArtinianRing A] [IsLocalRing A] {X Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of A)) (u : X ⟶ Y)
    (h : IsImmersion (pullback.map (u ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ IsLocalRing.maximalIdeal A)))) f
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ IsLocalRing.maximalIdeal A)))) u (𝟙 _) (𝟙 _)
      (by simp) (by simp))) :
    IsImmersion u :=
  isImmersion_of_isNilpotent isNilpotent_and_fg_maximalIdeal.1
    isNilpotent_and_fg_maximalIdeal.2 f u h

end SGA.SGA3.ExposeVIA
