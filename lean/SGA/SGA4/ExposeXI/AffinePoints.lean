/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.KillingClasses
import SGA.SGA4.ExposeXI.AnalyticSections

/-!
# Complex points of affine schemes; local structure of smooth schemes over `ℂ`

* `specPointsHomeomorph`: the points of a `ℂ`-algebra `C` (SGA 1 XII) are the complex points of `Spec C` (in the sense
  of the Weil library), with the same topology.
* `exists_etaleAlg_of_smooth`: every complex point of a smooth scheme has an étale neighbourhood `Spec C` with `C` étale
  over a polynomial ring.
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open SGA.SGA1.ExposeXII
open TopCat.SheafCohomology TopCat.SheafH
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace SGA.SGA4.ExposeXI

section Affine

variable (C : Type) [CommRing C] [Algebra ℂ C]

/-- The structure map of `Spec C`. -/
noncomputable abbrev specStr : Spec (.of C) ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ C))

variable {C}

/-- The complex point of `Spec C` given by a point of `C`. -/
noncomputable def specPoint (φ : Points ℂ C) : ComplexPoints (specStr C) :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : φ.toRingHom.comp (algebraMap ℂ C) = RingHom.id ℂ := φ.toAlgHom.comp_algebraMap
    rw [h, CommRingCat.ofHom_id, Spec.map_id]⟩

theorem specPoint_hom (φ : Points ℂ C) :
    (specPoint φ).hom = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

theorem specPoint_bijective : Function.Bijective (specPoint (C := C)) := by
  constructor
  · intro φ φ' h
    have h1 : Spec.map (CommRingCat.ofHom φ.toRingHom) = Spec.map (CommRingCat.ofHom φ'.toRingHom) :=
      congrArg ComplexPoints.hom h
    have h2 := Spec.map_injective h1
    exact Points.ext fun c => congrArg (fun f : CommRingCat.of C ⟶ CommRingCat.of ℂ => f.hom c) h2
  · intro q
    let f : CommRingCat.of C ⟶ CommRingCat.of ℂ := Spec.preimage q.hom
    have hf : Spec.map f = q.hom := Spec.map_preimage q.hom
    have hc : f.hom.comp (algebraMap ℂ C) = RingHom.id ℂ := by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap ℂ C) ≫ f) = Spec.map (𝟙 (CommRingCat.of ℂ)) := by
        rw [Spec.map_comp, hf, Spec.map_id]
        exact q.2
      have h2 := Spec.map_injective h1
      exact congrArg CommRingCat.Hom.hom h2
    refine ⟨Points.ofAlgHom { f.hom with commutes' := fun c => RingHom.congr_fun hc c }, ?_⟩
    apply ComplexPoints.ext
    exact hf

theorem eval_specPoint (φ : Points ℂ C) (g : Γ(Spec (.of C), ⊤)) (h : (specPoint φ).Mem ⊤) :
    eval g (specPoint φ) h = φ ((Scheme.ΓSpecIso (.of C)).hom g) := by
  have h0 : (⊤ : (Spec (.of ℂ)).Opens) ≤ Spec.map (CommRingCat.ofHom φ.toRingHom) ⁻¹ᵁ ⊤ := h.ge
  have h1 : (Spec.map (CommRingCat.ofHom φ.toRingHom)).appLE ⊤ ⊤ h0 ≫ (Scheme.ΓSpecIso (.of ℂ)).hom =
      (Scheme.ΓSpecIso (.of C)).hom ≫ CommRingCat.ofHom φ.toRingHom := by
    rw [AlgebraicGeometry.appLE_top_top_eq_appTop]
    exact Scheme.ΓSpecIso_naturality _
  exact ConcreteCategory.congr_hom h1 g

theorem isInducing_specPoint : IsInducing (specPoint (C := C)) := by
  let ev := evalMap (y := specStr C) ⊤
  have h1 : IsInducing ev := isInducing_evalMap (isAffineOpen_top _)
  let τ : ComplexPoints (specStr C) ≃ₜ {p : ComplexPoints (specStr C) // p.Mem ⊤} :=
    { toFun := fun p => ⟨p, mem_top p⟩
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h2 : IsInducing (ev ∘ τ) := h1.comp τ.isInducing
  refine IsInducing.of_comp_iff h2 |>.1 ?_
  let e : C ≃ Γ(Spec (.of C), ⊤) := (Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv.toEquiv
  have h3 : (fun F : Γ(Spec (.of C), ⊤) → ℂ => fun c => F (e c)) ∘ ((ev ∘ τ) ∘ specPoint (C := C)) =
      fun φ : Points ℂ C => (φ : C → ℂ) := by
    funext φ c
    change eval (e c) (specPoint φ) (mem_top _) = φ c
    rw [eval_specPoint]
    congr 1
    exact (Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv.symm_apply_apply c
  let θ : (Γ(Spec (.of C), ⊤) → ℂ) ≃ₜ (C → ℂ) :=
    { toFun := fun F c => F (e c)
      invFun := fun F g => F (e.symm g)
      left_inv := fun F => funext fun g => congrArg F (e.apply_symm_apply g)
      right_inv := fun F => funext fun c => congrArg F (e.symm_apply_apply c)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h4 : IsInducing fun F : Γ(Spec (.of C), ⊤) → ℂ => fun c => F (e c) := θ.isInducing
  have h5 : IsInducing fun φ : Points ℂ C => (φ : C → ℂ) := Points.isEmbedding_coe.isInducing
  rw [← h3] at h5
  exact (IsInducing.of_comp_iff h4).1 h5

/-- The points of a `ℂ`-algebra are the complex points of its spectrum. -/
noncomputable def specPointsHomeomorph : Points ℂ C ≃ₜ ComplexPoints (specStr C) :=
  (Equiv.ofBijective specPoint specPoint_bijective).toHomeomorphOfIsInducing isInducing_specPoint

theorem specPointsHomeomorph_apply (φ : Points ℂ C) : specPointsHomeomorph φ = specPoint φ := rfl

end Affine

/-- The map on complex points given by a map of algebras. -/
theorem specPoint_map {C C' : Type} [CommRing C] [Algebra ℂ C] [CommRing C'] [Algebra ℂ C'] (f : C →ₐ[ℂ] C')
    (φ : Points ℂ C') : (specPoint (Points.map f φ)).hom =
      (specPoint φ).hom ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [specPoint_hom, specPoint_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- Every complex point of a smooth scheme has an étale neighbourhood `Spec C`, with `C` étale over a polynomial
ring. -/
theorem exists_etaleAlg_of_smooth {X : Scheme.{0}} (x : X ⟶ Spec (.of ℂ)) [Smooth x] (u : ComplexPoints x) :
    ∃ (n : ℕ) (C : EtaleAlg (MvPolynomial (Fin n) ℂ)) (g : Spec (.of C.B) ⟶ X) (_ : Etale g)
      (c : Points ℂ C.B), g ≫ x = specStr C.B ∧ (specPoint c).hom ≫ g = u.hom := by
  -- an affine open subset through the point
  let pt : X := u.hom (default : Spec (.of ℂ))
  obtain ⟨W, hW, hpt, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := pt) (U := ⊤) trivial
  let R : Type := Γ(X, W)
  let j : Spec (.of R) ⟶ X := hW.fromSpec
  let a : CommRingCat.of ℂ ⟶ CommRingCat.of R := Spec.preimage (j ≫ x)
  have ha : Spec.map a = j ≫ x := Spec.map_preimage _
  let _ : Algebra ℂ R := a.hom.toAlgebra
  have hstr : specStr R = j ≫ x := ha
  have hsm : Algebra.Smooth ℂ R := by
    have h1 : Smooth (Spec.map a) := by
      rw [ha]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1
  -- the point of the affine open subset
  have hrange : Set.range u.hom ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    have hz : z = default := Subsingleton.elim _ _
    rw [hz, hW.range_fromSpec]
    exact hpt
  let u' : Spec (.of ℂ) ⟶ Spec (.of R) := IsOpenImmersion.lift j u.hom hrange
  have hu' : u' ≫ j = u.hom := IsOpenImmersion.lift_fac j u.hom hrange
  obtain ⟨z, hz⟩ : ∃ z : Points ℂ R, specPoint z = ⟨u', by
      rw [hstr, ← Category.assoc, hu']
      exact u.2⟩ := specPoint_bijective.2 _
  have hzu : (specPoint z).hom = u' := congrArg ComplexPoints.hom hz
  -- a standard smooth localization
  let Q := RingHom.ker z.toRingHom
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsSmoothAt ℂ Q := inferInstance
  obtain ⟨f, hfQ, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ Q
  let C := Localization.Away f
  have hstd' : (algebraMap ℂ C).IsStandardSmooth := RingHom.isStandardSmooth_algebraMap.2 hstd
  obtain ⟨n, γ, hγ, hγet⟩ := hstd'.exists_etale_mvPolynomial
  let _ : Algebra (MvPolynomial (Fin n) ℂ) C := γ.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) C := .of_algebraMap_eq fun c =>
    (RingHom.congr_fun hγ c).symm
  have : Algebra.Etale (MvPolynomial (Fin n) ℂ) C := hγet
  have hzrange : z ∈ Set.range (Points.proj (K := ℂ) R C) := by
    have := Points.range_map_of_isLocalizationAway (K := ℂ) (A := R) (B := C) f
    change z ∈ Set.range (Points.map (K := ℂ) (IsScalarTower.toAlgHom ℂ R C))
    rw [this]
    exact fun h => hfQ h
  obtain ⟨c, hc⟩ := hzrange
  let i : Spec (.of C) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R C))
  have hi : IsOpenImmersion i := IsOpenImmersion.of_isLocalization f
  refine ⟨n, { B := C }, i ≫ j, inferInstance, c, ?_, ?_⟩
  · rw [Category.assoc, ← hstr, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq ℂ R C]
  · rw [← Category.assoc]
    have h1 : (specPoint c).hom ≫ i = (specPoint z).hom := by
      rw [← hc]
      exact (specPoint_map (IsScalarTower.toAlgHom ℂ R C) c).symm
    rw [h1, hzu, hu']

end SGA.SGA4.ExposeXI
