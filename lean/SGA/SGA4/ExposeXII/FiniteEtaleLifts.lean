/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.HenselianFiniteEtale
import SGA.Foundations.Etale.SectionsStrictlyHenselian

/-!
# Finite étale lifts

`HasFiniteEtaleLifts g y'` is the condition on a change of base `g : Y' ⟶ Y` that we need to descend torsors in SGA 4 XII 5.4 and
5.5. It holds for a local map of strictly henselian local rings (`hasFiniteEtaleLifts_of_isLocalHom`), and for the closed point
of a henselian local ring (`hasFiniteEtaleLifts_residue`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct
open AlgebraicGeometry.Scheme (eq_of_etale_of_closedPoint_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXII

/-- Let `g : Y' ⟶ Y` and `y'` a point of `Y'`. Take `Y₁` étale over `Y`, `Y₂` étale over `Y'` and a map `Y₂ ⟶ Y₁` over `g`, such
that `y'` is in the image of `Y₂`. The condition says: after a finite étale surjective change of base `Z ⟶ Y`, there are maps
`Z ⟶ Y₁` and `Z ×_Y Y' ⟶ Y₂` that match. -/
def HasFiniteEtaleLifts {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (y' : Y') : Prop :=
  ∀ ⦃Y₁ Y₂ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (a : Y₂ ⟶ Y') [Etale a] (b : Y₂ ⟶ Y₁), b ≫ e = a ≫ g → y' ∈ Set.range a →
    ∃ (Z : Scheme.{u}) (ρ : Z ⟶ Y) (_ : IsFinite ρ) (_ : Etale ρ) (_ : Surjective ρ) (l : Z ⟶ Y₁) (_ : l ≫ e = ρ)
      (n : pullback ρ g ⟶ Y₂), n ≫ a = pullback.snd ρ g ∧ n ≫ b = pullback.fst ρ g ≫ l

/-- A local map of strictly henselian local rings has finite étale lifts. No change of base is needed. -/
theorem hasFiniteEtaleLifts_of_isLocalHom {A A' : CommRingCat.{u}} [IsStrictlyHenselian A] [IsStrictlyHenselian A']
    (φ : A ⟶ A') [IsLocalHom φ.hom] : HasFiniteEtaleLifts (Spec.map φ) (closedPoint A') := by
  intro Y₁ Y₂ e _ a _ b hb ⟨y₂, hy₂⟩
  let Ω := ResidueField A'
  let α' : A' ⟶ .of Ω := CommRingCat.ofHom (IsLocalRing.residue A')
  have hα'l : IsLocalHom α'.hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue A'))
  have hαl : IsLocalHom (φ ≫ α').hom := inferInstanceAs (IsLocalHom (α'.hom.comp φ.hom))
  have hcl : Spec.map α' (closedPoint Ω) = closedPoint A' := Spec_closedPoint
  have hmα : Spec.map (φ ≫ α') = Spec.map α' ≫ Spec.map φ := Spec.map_comp _ _
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a (Spec.map α') y₂ (hy₂.trans (hcl.symm.trans (congrArg _ (Subsingleton.elim _ _))))
  obtain ⟨σ, hσ, hσl⟩ := Scheme.exists_lift_of_isStrictlyHenselian α' (𝟙 (Spec A')) a l (by rw [hl, Category.comp_id])
  have hlk : (l ≫ b) ≫ e = Spec.map (φ ≫ α') ≫ 𝟙 (Spec A) := by
    rw [Category.assoc, hb, reassoc_of% hl, hmα, Category.comp_id]
  obtain ⟨τ, hτ, hτl⟩ := Scheme.exists_lift_of_isStrictlyHenselian (φ ≫ α') (𝟙 (Spec A)) e (l ≫ b) hlk
  have hστ : σ ≫ b = Spec.map φ ≫ τ := by
    refine eq_of_etale_of_closedPoint_eq e ?_ α' ?_
    · rw [Category.assoc, hb, reassoc_of% hσ, Category.assoc, hτ, Category.comp_id]
    · rw [reassoc_of% hσl, ← Category.assoc, ← hmα, hτl]
  refine ⟨Spec A, 𝟙 _, inferInstance, inferInstance, inferInstance, τ, hτ, pullback.snd _ _ ≫ σ, ?_, ?_⟩
  · rw [Category.assoc, hσ, Category.comp_id]
  · rw [Category.assoc, hστ, ← pullback.condition_assoc, Category.id_comp]

/-- The closed point of a henselian local ring has finite étale lifts. -/
theorem hasFiniteEtaleLifts_residue (A : Type u) [CommRing A] [HenselianLocalRing A]
    (y' : Spec (CommRingCat.of (ResidueField A))) :
    HasFiniteEtaleLifts (Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))) y' := by
  intro Y₁ Y₂ e _ a _ b hb ⟨y₂, hy₂⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))
  -- affine open sets
  obtain ⟨U, hU, hbU, -⟩ := exists_isAffineOpen_mem_and_subset (x := b y₂) (U := ⊤) trivial
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y₂) (U := b ⁻¹ᵁ U) hbU
  let B := Γ(Y₁, U)
  let C := Γ(Y₂, V)
  let j : Spec B ⟶ Y₁ := hU.fromSpec
  let j' : Spec C ⟶ Y₂ := hV.fromSpec
  let β : B ⟶ C := b.appLE U V hVU
  have hβ : Spec.map β ≫ j = j' ≫ b := hU.SpecMap_appLE_fromSpec b hV hVU
  obtain ⟨p, hp⟩ := Spec.map_surjective (j ≫ e)
  obtain ⟨q, hq⟩ := Spec.map_surjective (j' ≫ a)
  have hpe : RingHom.Etale p.hom := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hp]
    infer_instance
  have hqe : RingHom.Etale q.hom := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hq]
    infer_instance
  have hpq : p ≫ β = CommRingCat.ofHom (algebraMap A (ResidueField A)) ≫ q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hp, hq, ← Category.assoc, hβ, Category.assoc, Category.assoc, hb]
  algebraize [p.hom, q.hom]
  let : Algebra A C := Algebra.compHom C (algebraMap A (ResidueField A))
  have : IsScalarTower A (ResidueField A) C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let κ := ResidueField A
  have hC : Nontrivial C := by
    have : Nonempty V := ⟨⟨y₂, hyV⟩⟩
    infer_instance
  let βₐ : B →ₐ[A] C := { β.hom with commutes' := fun x ↦ congr($hpq x) }
  obtain ⟨T, _, _, hTf, hTe, ⟨i⟩⟩ := IsLocalRing.exists_finite_etale_lift A C
  have hTfl : Module.Flat A T := inferInstance
  have hTfr : Module.Free A T := Module.free_of_flat_of_isLocalRing
  let ψ : B →ₐ[A] κ ⊗[A] T := (i.symm.toAlgHom.restrictScalars A).comp βₐ
  let φ : B →ₐ[A] T := (HenselianLocalRing.algHomEquivOfFinite T B).symm ψ
  have hφ (x : B) : (1 : κ) ⊗ₜ[A] φ x = ψ x := HenselianLocalRing.algHomEquivOfFinite_symm_apply T B ψ x
  have hTn : Nontrivial T := by
    have : Nontrivial (κ ⊗[A] T) := i.toEquiv.nontrivial
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (κ ⊗[A] T) := inferInstance
    exact not_subsingleton (κ ⊗[A] T) this
  have hTff : Module.FaithfullyFlat A T := inferInstance
  let ρ : Spec (.of T) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A T))
  have hρf : IsFinite ρ := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 hTf
  have hρe : Etale ρ := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 hTe
  have hρs : Surjective ρ := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let l : Spec (.of T) ⟶ Y₁ := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j
  have hl : l ≫ e = ρ := by
    rw [Category.assoc, ← hp, ← Spec.map_comp]
    congr 1
    ext x
    exact φ.commutes x
  let θ : C ⟶ CommRingCat.of (T ⊗[A] κ) := CommRingCat.ofHom
    ((Algebra.TensorProduct.comm A κ T).toAlgHom.toRingHom.comp i.symm.toAlgHom.toRingHom)
  let n : pullback ρ g ⟶ Y₂ := (pullbackSpecIso A T κ).hom ≫ Spec.map θ ≫ j'
  refine ⟨Spec (.of T), ρ, hρf, hρe, hρs, l, hl, n, ?_, ?_⟩
  · have h₁ : q ≫ θ = CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := T) (B := κ)).toRingHom := by
      ext x
      change Algebra.TensorProduct.comm A κ T (i.symm (algebraMap κ C x)) = 1 ⊗ₜ x
      rw [AlgEquiv.commutes]
      rfl
    have h₂ : n ≫ a = (pullbackSpecIso A T κ).hom ≫ Spec.map (q ≫ θ) := by
      rw [Category.assoc, Category.assoc, ← hq, ← Spec.map_comp]
    rw [h₂, h₁]
    exact pullbackSpecIso_hom_snd A T κ
  · have h₁ : β ≫ θ = CommRingCat.ofHom φ.toRingHom ≫
        CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := T) (B := κ)) := by
      ext x
      change Algebra.TensorProduct.comm A κ T (ψ x) = φ x ⊗ₜ 1
      rw [← hφ]
      rfl
    have h₂ : n ≫ b = (pullbackSpecIso A T κ).hom ≫ Spec.map (β ≫ θ) ≫ j := by
      rw [Category.assoc, Category.assoc, ← hβ, Spec.map_comp, Category.assoc]
    rw [h₂, h₁, Spec.map_comp, Category.assoc, pullbackSpecIso_hom_fst_assoc]

end SGA.SGA4.ExposeXII
