/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.SGA4.ExposeVIII.StrictLocalization
import SGA.SGA4.ExposeVIII.TopologicalInvariance
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SpecializationLifting

/-!
# SGA 4 VIII 5.2 with the repository's strict localization

The strict localization of `S` at a geometric point `s` exists twice. In the Stacks library it is the spectrum of the colimit of
the rings of the étale neighbourhoods of `s`. In this repository it is the spectrum of the strict henselization of the local
ring. They are the same (`exists_strictLocalizationIso`), since both are strictly local and weakly étale over `S`.

With this, VIII 5.2 is stated for the repository's strict localization (`nonempty_stalkHigherDirectImageIso`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeVIII

/-- A strictly local scheme is its own strict localization at a geometric point over the closed point. -/
theorem isIso_fromSpecStrictLocalization {A : CommRingCat.{u}} [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (α : A ⟶ .of Ω) [IsLocalHom α.hom] :
    IsIso (Spec.map α).fromSpecStrictLocalization := by
  let ξ : Spec (.of Ω) ⟶ Spec A := Spec.map α
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ξ.fromSpecStrictLocalization
  have hloc : IsLocalHom φ.hom := by
    have h₃ : φ ≫ ξ.strictLocalizationToField = α := Spec.map_injective (by
      rw [Spec.map_comp, hφ]
      exact ξ.toSpecStrictLocalization_fromSpecStrictLocalization)
    have h₄ : IsLocalHom (ξ.strictLocalizationToField.hom.comp φ.hom) := by
      rw [← CommRingCat.hom_comp, h₃]
      infer_instance
    exact isLocalHom_of_comp φ.hom ξ.strictLocalizationToField.hom
  let : Algebra A ξ.strictLocalization := φ.hom.toAlgebra
  have h₄ : Algebra.WeaklyEtale A ξ.strictLocalization := (weaklyEtale_specMap_iff φ).1 (by
    rw [hφ]
    infer_instance)
  have h₅ : IsLocalHom (algebraMap A ξ.strictLocalization) := hloc
  have hb : Function.Bijective φ.hom := bijective_algebraMap_of_weaklyEtale_of_isLocalHom A ξ.strictLocalization h₄
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 hb
  change IsIso ξ.fromSpecStrictLocalization
  rw [← hφ]
  infer_instance

section Comparison

variable (B : BigEtaleSite.{u}) {S : Scheme.{u}} (hS : B.Contains S) (s : GeometricPoint S)

/-- The strict localization of the Stacks library and the one of this repository are the same. -/
theorem exists_strictLocalizationIso : ∃ e : strictHenselization B S hS s ≅ Spec s.hom.strictLocalization,
    e.hom ≫ s.hom.fromSpecStrictLocalization = strictHenselizationToBase B S hS s := by
  have hA : StrictlyHenselianLocalRing (etaleLocalRing B S hS s) := etaleLocalRing_strictHenselian B S hS s
  have hsep : IsSepClosed (ResidueField (etaleLocalRing B S hS s)) := hA.toIsSepClosed
  let α : CommRingCat.of (etaleLocalRing B S hS s) ⟶ CommRingCat.of s.residueField :=
    CommRingCat.ofHom (structureSheafStalkToGeometricField B S hS s)
  have hα : IsLocalHom α.hom := structureSheafStalkToGeometricField_isLocalHom B S hS s
  have hwe := strictHenselizationToBase_weaklyEtale B S hS s
  let t : Spec (.of s.residueField) ⟶ strictHenselization B S hS s := Spec.map α
  have ht : t ≫ strictHenselizationToBase B S hS s = s.hom := geometricPointToStrictHenselization_comp B S hS s
  have h1 : IsIso t.fromSpecStrictLocalization := isIso_fromSpecStrictLocalization α
  have h2 := (strictHenselizationToBase B S hS s).isIso_strictLocalizationMap_of_weaklyEtale t
  refine ⟨(asIso t.fromSpecStrictLocalization).symm ≪≫ asIso ((strictHenselizationToBase B S hS s).strictLocalizationMap t) ≪≫
    Scheme.Hom.strictLocalizationIsoOfEq ht, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc, Category.assoc,
    Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization,
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, IsIso.inv_hom_id_assoc]

/-- VIII.5.2: let `f : X ⟶ S` be quasi-compact and quasi-separated, `F` an abelian sheaf on `X`, and `s` a geometric point of `S`. The
stalk of `R^q f_* F` at `s` is isomorphic to `H^q(X ×_S Spec 𝒪^sh, F)`, for the repository's strict localization `Spec 𝒪^sh` of `S` at
`s`. This only says that an isomorphism exists. SGA says that the canonical map is one; that is not stated here. -/
theorem nonempty_stalkHigherDirectImageIso {X S : Scheme.{u}} (s : GeometricPoint S) (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    Nonempty ((Scheme.etaleStalkAb s).obj ((Scheme.etaleHigherDirectImage f q).obj F) ≅
      AddCommGrpCat.of (Sheaf.H.{u + 1}
        ((Scheme.etalePullbackAb (pullback.fst f s.hom.fromSpecStrictLocalization)).obj F) q)) := by
  let B := BigEtaleSite.containing S
  have hS : B.Contains S := BigEtaleSite.contains_containing S
  obtain ⟨e, he⟩ := exists_strictLocalizationIso B hS s
  -- The two fibre products are isomorphic over `X`.
  let ε : pullback f s.hom.fromSpecStrictLocalization ⟶ strictHenselizationBaseChange B hS f s :=
    pullback.map _ _ _ _ (𝟙 X) e.inv (𝟙 S) (by simp) (by rw [← he]; simp)
  have hε : IsIso ε := inferInstance
  have hεu : UniversalHomeomorphism ε := universalHomeomorphism_of_isIso ε
  have hfst : ε ≫ strictHenselizationBaseChangeToSource B hS f s = pullback.fst f s.hom.fromSpecStrictLocalization := by
    refine (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  let G := (Scheme.etalePullbackAb (strictHenselizationBaseChangeToSource B hS f s)).obj F
  let i₁ := stalkEtaleHigherDirectImageIsoStrictHenselization B hS f s F q
  let i₂ : Sheaf.H.{u + 1} G q ≃+ Sheaf.H.{u + 1} ((Scheme.etalePullbackAb ε).obj G) q :=
    AddEquiv.ofBijective (Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{u, 0, u + 1} ε G q)
      (bijective_etaleCohomologyRestrictionMap_of_universalHomeomorphism ε G q)
  let i₃ : (Scheme.etalePullbackAb ε).obj G ≅
      (Scheme.etalePullbackAb (pullback.fst f s.hom.fromSpecStrictLocalization)).obj F :=
    (Scheme.etalePullbackAbComp ε (strictHenselizationBaseChangeToSource B hS f s)).symm.app F ≪≫
      eqToIso (by rw [hfst])
  exact ⟨i₁ ≪≫ i₂.toAddCommGrpIso ≪≫ (Sheaf.functorH.{u + 1, u + 1} _ q).mapIso i₃⟩

end Comparison

end SGA.SGA4.ExposeVIII
