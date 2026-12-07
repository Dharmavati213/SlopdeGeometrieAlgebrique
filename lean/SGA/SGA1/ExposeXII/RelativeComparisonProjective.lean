/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.Segre
import SGA.SGA1.ExposeXII.RelativeProjectiveComparison

/-!
# SGA 1, XII.4.2 for projective morphisms to an affine scheme

Let `f : X ⟶ Y` be a projective morphism of `ℂ`-schemes, with `Y` affine. We prove XII.4.2 for `f` and every coherent
module (`isRelativelyComparable_of_isHProjective`). We embed `Y` in an affine space `𝔸^τ` and `X` in `ℙʳ × 𝔸^τ`.
-/

noncomputable section

open CategoryTheory Limits Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open SchemePoints AffineAnalytification LocallyRingedSpace.Modules RelativeProjective CohomologyAux

attribute [local instance] MvPolynomial.gradedAlgebra specOver sectionsAlgebra finitePresentation_sections

section Embedding

variable (Y : Scheme.{0}) [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsAffine Y]

/-- An affine `ℂ`-scheme of finite type is a closed subscheme of an affine space. -/
theorem exists_isClosedImmersion_affineSpace : ∃ (m : ℕ) (i : Y ⟶ Spec (polyRing (Fin m))),
    IsClosedImmersion i ∧ i.IsOver (Spec (.of ℂ)) := by
  let V : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  have hfp : Algebra.FinitePresentation ℂ Γ(Y, (V : Y.Opens)) := finitePresentation_sections Y V
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ Γ(Y, (V : Y.Opens)))
  let i₀ : Spec (.of Γ(Y, (V : Y.Opens))) ⟶ Spec (polyRing (Fin m)) := Spec.map (CommRingCat.ofHom g.toRingHom)
  have h₀ : IsClosedImmersion i₀ := IsClosedImmersion.spec_of_surjective _ hg
  have hi₀ : i₀.IsOver (Spec (.of ℂ)) := isOver_SpecMap g
  let j : Spec (.of Γ(Y, (V : Y.Opens))) ⟶ Y := V.2.fromSpec
  have hj : j ≫ Y ↘ Spec (.of ℂ) = Spec (.of Γ(Y, (V : Y.Opens))) ↘ Spec (.of ℂ) := fromSpec_over (K := ℂ) V.2
  have hiso : IsIso j := by
    have : IsOpenImmersion j := V.2.isOpenImmersion_fromSpec
    have : Epi j.base := by
      rw [TopCat.epi_iff_surjective]
      intro y
      have : y ∈ j.opensRange := by
        rw [show j.opensRange = (V : Y.Opens) from IsAffineOpen.opensRange_fromSpec V.2]
        trivial
      exact this
    exact IsOpenImmersion.isIso j
  refine ⟨m, CategoryTheory.inv j ≫ i₀, inferInstance, ⟨?_⟩⟩
  have h₁ : i₀ ≫ Spec (polyRing (Fin m)) ↘ Spec (.of ℂ) = Spec (.of Γ(Y, (V : Y.Opens))) ↘ Spec (.of ℂ) :=
    hi₀.comp_over
  rw [Category.assoc, h₁, ← hj, IsIso.inv_hom_id_assoc]

end Embedding

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.4.2 for a projective morphism to affine space. -/
theorem isRelativelyComparable_of_isHProjective_affineSpace {m : ℕ} (g : X ⟶ Spec (polyRing (Fin m)))
    [g.IsOver (Spec (.of ℂ))] [IsHProjective g] (F : X.Modules) [F.IsCoherent] : IsRelativelyComparable g F := by
  have hF : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  obtain ⟨σ, _, κ, hκ, hκg⟩ := (inferInstance : IsHProjective g).exists_isClosedImmersion
  rcases isEmpty_or_nonempty X with hX | hX
  · refine IsRelativelyComparable.of_forall_eq_zero g F fun V s ↦ ?_
    have hV : V = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
    subst hV
    exact (TopCat.Sheaf.eq_of_locally_eq' F.toAbSheaf (fun i : PEmpty.{1} ↦ i.elim) ⊥ (fun i ↦ i.elim) (by simp) s 0
      fun i ↦ i.elim)
  have hσ : Nonempty σ := by
    obtain ⟨x⟩ := hX
    have h : κ x ∈ (⨆ i, IndexedProjectiveSpace.basicOpen (Spec (polyRing (Fin m))) i :
        ℙ(σ; Spec (polyRing (Fin m))).Opens) := by
      rw [IndexedProjectiveSpace.iSup_basicOpen]
      trivial
    obtain ⟨i, -⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact ⟨i⟩
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (σ ≃ Fin (r + 1)) := by
    have hpos : 0 < Nat.card σ := Nat.card_pos
    refine ⟨Nat.card σ - 1, ⟨(Finite.equivFin σ).trans (finCongr (by omega))⟩⟩
  let ρ : ℙ(σ; Spec (polyRing (Fin m))) ≅ relProj r (Fin m) :=
    (IndexedProjectiveSpace.isoProj σ (MvPolynomial (Fin m) ℂ)).symm ≪≫ IndexedProjectiveSpace.projRenameIso e
  have hρ : ρ.hom ≫ relProjection r (Fin m) = ℙ(σ; Spec (polyRing (Fin m))) ↘ Spec (polyRing (Fin m)) := by
    have h₁ := projRenameIso_hom_projToSpec (R := MvPolynomial (Fin m) ℂ) e
    have h₂ := IndexedProjectiveSpace.isoProj_hom_over (σ := σ) (R := MvPolynomial (Fin m) ℂ)
    change ((IndexedProjectiveSpace.isoProj σ (MvPolynomial (Fin m) ℂ)).inv ≫
      (IndexedProjectiveSpace.projRenameIso e).hom) ≫ _ = _
    rw [Category.assoc, Iso.inv_comp_eq]
    exact h₁.trans h₂.symm
  let j : X ⟶ relProj r (Fin m) := κ ≫ ρ.hom
  have hj : j ≫ relProjection r (Fin m) = g := by
    rw [Category.assoc, hρ, hκg]
  have hjc : IsClosedImmersion j := inferInstance
  have hjo : j.IsOver (Spec (.of ℂ)) := by
    refine ⟨?_⟩
    change j ≫ relProjection r (Fin m) ≫ (Spec (polyRing (Fin m)) ↘ Spec (.of ℂ)) = _
    rw [← Category.assoc, hj]
    exact comp_over g (Spec (.of ℂ))
  have hc : ((Scheme.Modules.pushforward j).obj F).IsCoherent := isCoherent_pushforward_of_isClosedImmersion j F
  exact (isRelativelyComparable_comp_iff_of_isFinite j (relProjection r (Fin m)) g hj F).mpr
    (isRelativelyComparable_relProjection r _ hc)

/-- XII.4.2 for a projective morphism to an affine scheme. -/
theorem isRelativelyComparable_of_isHProjective [IsAffine Y] [IsHProjective f] (F : X.Modules) [F.IsCoherent] :
    IsRelativelyComparable f F := by
  have hF : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  obtain ⟨m, i, hi, hio⟩ := exists_isClosedImmersion_affineSpace Y
  have hfi : (f ≫ i).IsOver (Spec (.of ℂ)) := inferInstance
  have hp : IsHProjective (f ≫ i) := inferInstance
  have := IsHProjective.isProper f
  exact isRelativelyComparable_of_comp_isClosedImmersion f i (f ≫ i) rfl F
    (isRelativelyComparable_of_isHProjective_affineSpace (f ≫ i) F)

end SGA.SGA1.ExposeXII.AnalyticGluing
