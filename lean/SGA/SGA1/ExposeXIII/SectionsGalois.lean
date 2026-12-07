/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ProperDescentGeometricFibres
import SGA.SGA1.ExposeXIII.SectionsThroughPoints

/-!
# Trivial étale coverings and sections

Over a connected scheme `S`, an étale covering is a finite sum of copies of `S`
(`IsCompletelyDecomposed`) if and only if it has a section through every point (`HasSections`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {S : Scheme.{u}}

/-- A morphism into an étale `V`, with image in a section `t`, is the composite with `t`. -/
lemma comp_section_eq {V T : Scheme.{u}} (π : V ⟶ S) [Etale π] {t : S ⟶ V} (ht : t ≫ π = 𝟙 S)
    {w : T ⟶ V} {s : T ⟶ S} (hw : w ≫ π = s) (hr : Set.range w ⊆ Set.range t) : s ≫ t = w := by
  have := isOpenImmersion_of_section π ht
  have hfac := IsOpenImmersion.lift_fac t w hr
  have hlift : IsOpenImmersion.lift t w hr = s := by
    rw [← hw]
    conv_rhs => rw [← hfac]
    rw [Category.assoc, ht, Category.comp_id]
  rwa [hlift] at hfac

/-- The identity of `S` as an étale covering. -/
noncomputable abbrev idCovering (S : Scheme.{u}) : FEt S :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) (⟨inferInstance, inferInstance⟩ : finiteEtaleHom (𝟙 S))

/-- A section of an étale covering as a morphism from the identity covering. -/
noncomputable abbrev coveringSectionHom (E : FEt S) (t : S ⟶ E.left) (ht : t ≫ E.hom = 𝟙 S) :
    idCovering S ⟶ E := MorphismProperty.Over.homMk t ht

section Point

variable {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)

/-- The point of the fibre of the identity covering. -/
noncomputable def idPoint : (FEt.fiber Ω s).obj (idCovering S) :=
  (FEt.fiberEquiv Ω s (idCovering S)).symm (Over.homMk s (Category.comp_id _))

lemma fiberEquiv_idPoint_left : (FEt.fiberEquiv Ω s (idCovering S) (idPoint s)).left = s := by
  rw [idPoint, Equiv.apply_symm_apply]
  rfl

lemma eq_idPoint (a : (FEt.fiber Ω s).obj (idCovering S)) : a = idPoint s := by
  refine FEt.fiber_ext Ω ?_
  rw [fiberEquiv_idPoint_left]
  exact (Category.comp_id _).symm.trans (Over.w (FEt.fiberEquiv Ω s (idCovering S) a))

/-- A point of the fibre whose image lies on a section is the value of the section. -/
lemma map_coveringSectionHom_idPoint (E : FEt S) (z : (FEt.fiber Ω s).obj E) (t : S ⟶ E.left)
    (ht : t ≫ E.hom = 𝟙 S) (hz : Set.range (FEt.fiberEquiv Ω s E z).left ⊆ Set.range t) :
    (FEt.fiber Ω s).map (coveringSectionHom E t ht) (idPoint s) = z := by
  have : Etale E.hom := E.prop.2
  refine FEt.fiber_ext Ω ?_
  rw [FEt.fiberEquiv_map_left, fiberEquiv_idPoint_left]
  exact comp_section_eq E.hom ht (Over.w (FEt.fiberEquiv Ω s E z)) hz

variable [ConnectedSpace S] [IsSepClosed Ω]

include s in
lemma isCompletelyDecomposed_of_hasSections_aux (E : FEt S) (h : HasSections E.hom) :
    ExposeIX.IsCompletelyDecomposed E := by
  rw [ExposeIX.isCompletelyDecomposed_iff (FEt.fiber Ω s)]
  intro σ z
  obtain ⟨t, ht, w, hw⟩ := h ((FEt.fiberEquiv Ω s E z).left (IsLocalRing.closedPoint Ω))
  have hp := map_coveringSectionHom_idPoint s E z t ht (by
    rintro _ ⟨y, rfl⟩
    have : Subsingleton (PrimeSpectrum Ω) := inferInstance
    have hy : y = IsLocalRing.closedPoint Ω :=
      Subsingleton.elim (α := PrimeSpectrum Ω) y (IsLocalRing.closedPoint Ω)
    exact ⟨w, hw.trans (congrArg _ hy.symm)⟩)
  rw [← hp, mulAction_naturality, eq_idPoint s (σ • idPoint s)]

/-- A completely decomposed covering has a section through every geometric point. -/
lemma exists_section_of_isCompletelyDecomposed (E : FEt S)
    (h : ExposeIX.IsCompletelyDecomposed E) (v : Spec (.of Ω) ⟶ E.left) (hv : v ≫ E.hom = s) :
    ∃ t : S ⟶ E.left, t ≫ E.hom = 𝟙 S ∧ s ≫ t = v := by
  rw [ExposeIX.isCompletelyDecomposed_iff (FEt.fiber Ω s)] at h
  let z : (FEt.fiber Ω s).obj E := (FEt.fiberEquiv Ω s E).symm (Over.homMk v hv)
  obtain ⟨τ, hτ⟩ := exists_hom_terminal_of_smul_eq (FEt.fiber Ω s) z (fun σ ↦ h σ z)
  let τ' : idCovering S ⟶ E := terminal.from _ ≫ τ
  have hp : (FEt.fiber Ω s).map τ' (idPoint s) = z := by
    rw [Functor.map_comp]
    exact hτ _
  refine ⟨τ'.left, MorphismProperty.Over.w τ', ?_⟩
  have h₂ := FEt.fiberEquiv_map_left Ω τ' (idPoint s)
  rw [hp, fiberEquiv_idPoint_left] at h₂
  have h₃ : (FEt.fiberEquiv Ω s E z).left = v := by
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h₃] at h₂
  exact h₂.symm

end Point

variable [ConnectedSpace S]

/-- A covering with a section through every point is a sum of copies of the base. -/
theorem isCompletelyDecomposed_of_hasSections (E : FEt S) (h : HasSections E.hom) :
    ExposeIX.IsCompletelyDecomposed E := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  exact isCompletelyDecomposed_of_hasSections_aux (geometricPointAt S x) E h

/-- A sum of copies of the base has a section through every point. -/
theorem hasSections_of_isCompletelyDecomposed (E : FEt S)
    (h : ExposeIX.IsCompletelyDecomposed E) : HasSections E.hom := by
  intro v
  obtain ⟨t, ht, hts⟩ := exists_section_of_isCompletelyDecomposed _ E h
    (geometricPointAt E.left v) rfl
  let y : Spec (.of (AlgebraicClosure (E.left.residueField v))) := IsLocalRing.closedPoint _
  refine ⟨t, ht, (geometricPointAt E.left v ≫ E.hom) y, ?_⟩
  have h₁ : t ((geometricPointAt E.left v ≫ E.hom) y) = geometricPointAt E.left v y := by
    rw [← Scheme.Hom.comp_apply, hts]
  rw [h₁, geometricPointAt, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

end SGA.SGA1.ExposeXIII
