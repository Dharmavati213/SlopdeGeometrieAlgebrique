/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.Preliminaries
import StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.HenselianSection
import StacksFrontier.AlgebraicGeometry.Curves.NodalSingularitiesCharacterization
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.UnramifiedCharacterizations
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Sections

/-!
# SGA 3, Exposé XI, 1.11: sections over a henselian local base

Let `S` be the spectrum of a henselian local ring with closed point `s`, and `f : X ⟶ S` locally of
finite type, smooth at a point `x` over `s` with `κ(x) = κ(s)`. Then `f` has a section through `x`
(`exists_section_of_henselian_of_smoothAt`). As in SGA: `x` is closed in its fibre (a rational point
of a scheme locally of finite type over a field), so 1.10 (`exists_etale_subscheme`) gives a
subscheme `Z` of `X` through `x`, étale over `S`; it is an elementary étale neighbourhood of `s`
(`κ(z) = κ(x) = κ(s)`), which has a section over the henselian `S` (Stacks 05KS, 04HY:
`EtaleNeighborhood.exists_section_of_henselian`).

`S` is "the spectrum of a henselian local ring" in the form: `𝒪_{S,s}` is henselian and
`Spec 𝒪_{S,s} ⟶ S` is an isomorphism. The affine case for smooth algebras is
`exists_section_of_henselian` (`Preliminaries`).

The section is unique when `f` is unramified (for instance étale) at `x`
(`eq_of_isSection_of_unramifiedAt`, which needs only `S` local): a section of an unramified
morphism is an open immersion (Stacks 024T), and over a local base the image of one section
contains the other.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeXI

/-- The residue field map of a preimmersion is an isomorphism. -/
theorem isIso_residueFieldMap_of_isPreimmersion {Z X : Scheme.{u}} (i : Z ⟶ X) [IsPreimmersion i]
    (z : Z) : IsIso (i.residueFieldMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(i.residueFieldMap z).hom.injective, fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Z.residue_surjective z a
  obtain ⟨c, rfl⟩ := i.stalkMap_surjective z b
  exact ⟨X.residue (i z) c, by
    simpa using ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap i z) c⟩

/-- **XI 1.11**: let `S` be the spectrum of a henselian local ring with closed point `s`, and
`f : X ⟶ S` locally of finite type, smooth at a point `x` over `s` with `κ(x) = κ(s)`. There is a
section of `f` through `x`. -/
theorem exists_section_of_henselian_of_smoothAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S) [HenselianLocalRing (S.presheaf.stalk s)]
    [IsIso (S.fromSpecStalk s)] (x : X) (hx : f x = s)
    (hsmooth : InfinitesimalLifting.SmoothAt f x) (hκ : IsIso (f.residueFieldMap x)) :
    ∃ σ : S ⟶ X, σ ≫ f = 𝟙 S ∧ σ s = x := by
  -- `x` is closed in its fibre: it is a rational point of a scheme locally of finite type
  have hclosed : IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
    have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    have h := AlgebraicGeometry.isClosed_singleton_image_of_locallyOfFiniteType
      (S.residueField (f x)) (f.asFiberHom x) (Spec.map (f.residueFieldMap x))
      (f.fiberToSpecResidueField (f x)) (f.asFiberHom_fiberToSpecResidueField x)
      (IsLocalRing.closedPoint _) (IsLocalRing.isClosed_singleton_closedPoint _)
    have hmem : (f.asFiberHom x).base (IsLocalRing.closedPoint _) ∈ ({f.asFiber x} : Set _) := by
      rw [← f.range_asFiberHom x]; exact ⟨_, rfl⟩
    rwa [Set.mem_singleton_iff.1 hmem] at h
  have hsep : letI := (f.residueFieldMap x).hom.toAlgebra
      Algebra.IsSeparableExtension (S.residueField (f x)) (X.residueField x) := by
    let := (f.residueFieldMap x).hom.toAlgebra
    exact Stacks.Curves.isSeparableExtension_of_bijective_algebraMap _ _
      ((ConcreteCategory.isIso_iff_bijective _).1 hκ)
  obtain ⟨Z, i, z, hi, hiz, hét, -⟩ := exists_etale_subscheme f x hsmooth hclosed hsep
  let N : EtaleNeighborhood S s :=
    { scheme := Z, point := z, toBase := i ≫ f, etale_toBase := hét,
      map_point := by rw [Scheme.Hom.comp_apply, hiz, hx] }
  have hN : N.IsElementary := by
    rw [EtaleNeighborhood.isElementary_iff]
    change IsIso ((i ≫ f).residueFieldMap z)
    rw [Scheme.residueFieldMap_comp]
    have h1 : IsIso (f.residueFieldMap (i z)) :=
      (Scheme.Hom.isIso_residueFieldMap_congr f hiz).2 hκ
    have h2 := isIso_residueFieldMap_of_isPreimmersion i z
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  obtain ⟨ρ, hρ, hρs⟩ := N.exists_section_of_henselian hN
  refine ⟨ρ ≫ Z.fromSpecStalk z ≫ i, by simpa [N] using hρ, ?_⟩
  change i (Z.fromSpecStalk z (ρ s)) = x
  rw [hρs, Scheme.fromSpecStalk_closedPoint, hiz]

/-- If `S` is the spectrum of its local ring at `s`, every open subset of `S` containing `s` is all
of `S`: every point of `S` specializes to `s`. -/
theorem mem_of_mem_of_isIso_fromSpecStalk {S : Scheme.{u}} (s : S) [IsIso (S.fromSpecStalk s)]
    (W : S.Opens) (hs : s ∈ W) (t : S) : t ∈ W := by
  obtain ⟨t', rfl⟩ := (S.fromSpecStalk s).surjective t
  have h := (IsLocalRing.specializes_closedPoint t').map (S.fromSpecStalk s).continuous
  rw [Scheme.fromSpecStalk_closedPoint] at h
  exact h.mem_open W.isOpen hs

/-- **XI 1.11**, uniqueness: over the spectrum `S` of a local ring with closed point `s`, two
sections of `f : X ⟶ S` (locally of finite type) through a point `x` at which `f` is unramified
(for instance étale) are equal. A section of an unramified morphism is an open immersion
(Stacks 024T), and over a local base the image of one contains the other. -/
theorem eq_of_isSection_of_unramifiedAt {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (s : S) [IsIso (S.fromSpecStalk s)] {x : X} (hx : UnramifiedAt f x) {σ σ' : S ⟶ X}
    (hσ : σ ≫ f = 𝟙 S) (hσ' : σ' ≫ f = 𝟙 S) (h₁ : σ s = x) (h₂ : σ' s = x) : σ = σ' := by
  obtain ⟨U, hxU, hU⟩ := exists_unramified_comp_ι_of_unramifiedAt f hx
  have hrange (τ : S ⟶ X) (hτ : τ s = x) : Set.range τ ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t, rfl⟩
    exact mem_of_mem_of_isIso_fromSpecStalk s (τ ⁻¹ᵁ U) (by simpa [hτ] using hxU) t
  let τ := IsOpenImmersion.lift U.ι σ (hrange σ h₁)
  let τ' := IsOpenImmersion.lift U.ι σ' (hrange σ' h₂)
  have hτ : τ ≫ U.ι = σ := IsOpenImmersion.lift_fac _ _ _
  have hτ' : τ' ≫ U.ι = σ' := IsOpenImmersion.lift_fac _ _ _
  have hg : τ ≫ U.ι ≫ f = 𝟙 S := by rw [← Category.assoc, hτ, hσ]
  have hg' : τ' ≫ U.ι ≫ f = 𝟙 S := by rw [← Category.assoc, hτ', hσ']
  have := isOpenImmersion_of_isSection (U.ι ≫ f) τ hg
  have hs : τ' s = τ s := U.ι.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hτ, hτ', h₁, h₂])
  have hr : Set.range τ' ⊆ Set.range τ := by
    rintro _ ⟨t, rfl⟩
    exact mem_of_mem_of_isIso_fromSpecStalk s (τ' ⁻¹ᵁ τ.opensRange)
      (by simp [hs]) t
  let ρ := IsOpenImmersion.lift τ τ' hr
  have hρ : ρ ≫ τ = τ' := IsOpenImmersion.lift_fac _ _ _
  have hρ1 : ρ = 𝟙 S :=
    calc ρ = ρ ≫ τ ≫ U.ι ≫ f := by rw [hg, Category.comp_id]
      _ = (ρ ≫ τ) ≫ U.ι ≫ f := by rw [Category.assoc]
      _ = 𝟙 S := by rw [hρ, hg']
  rw [← hτ, ← hτ', ← hρ, hρ1, Category.id_comp]

end SGA.SGA3.ExposeXI
