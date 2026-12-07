/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/SeparablyClosedFieldCohomology.lean
-- They were changed for this repository.
import SGA.Foundations.Etale.ConstructibleModules
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

/-!
# Constructible sheaves over a separably closed field

Let `k` be a separably closed field and `t : Spec Ω ⟶ Spec k` a geometric point. The only
connected étale neighbourhood of `t` is `Spec k`, so the stalk at `t` of an étale sheaf on
`Spec k` is its group of global sections. Hence the global sections of a constructible sheaf of
`Λ`-modules on `Spec k` are a finitely generated `Λ`-module
(`Scheme.module_finite_etaleModuleGlobalSections_of_isSepClosed`), and the cohomology groups of
`RΓ(Spec k, L)` are finitely generated if the cohomology sheaves of `L` are constructible
(`Scheme.module_finite_homology_etaleModuleDerivedGlobalSections_of_isSepClosed`). Stacks proves
this for `k` algebraically closed; only the choice of the geometric point changes. If moreover the
cohomology sheaves are torsion and `Λ = ℤ`, the groups are finite
(`Scheme.finite_homology_etaleModuleDerivedGlobalSections_int_of_isSepClosed`).
-/

universe u r

open CategoryTheory Limits Opposite Stacks.EtaleCohomology

namespace AlgebraicGeometry.Scheme

section Initial

variable {k Ω : Type u} [Field k] [IsSepClosed k] [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Spec (.of k))

/-- The point `t : Spec Ω ⟶ Spec k`, viewed as a lift of `t` to the final object of the small étale
site of `Spec k`. -/
noncomputable def pointSmallEtaleSpecElement :
    (pointSmallEtale t).fiber.obj (Scheme.Etale.mk (𝟙 (Spec (.of k)))) :=
  CategoryTheory.Over.homMk t (by
    change t ≫ 𝟙 (Spec (.of k)) = t
    simp)

omit [IsSepClosed Ω] in
/-- A lift `q : Spec Ω ⟶ U` of the geometric point `t` of `Spec k`, `k` separably closed, to an
étale `U` over `Spec k` factors through a section of `U`. -/
theorem exists_section_of_etale_of_isSepClosed {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) [Etale f]
    (q : Spec (.of Ω) ⟶ U) (hq : q ≫ f = t) :
    ∃ l : Spec (.of k) ⟶ U, l ≫ f = 𝟙 _ ∧ t ≫ l = q := by
  obtain ⟨l, hl, hlq⟩ := exists_fac_of_etale_of_isSepClosed f (𝟙 _) (q default)
    (Subsingleton.elim _ _)
  have : Etale (l ≫ f) := by rw [hl]; infer_instance
  have : Etale l := Etale.of_comp l f
  have : Mono l := by
    have : Mono (l ≫ f) := by rw [hl]; infer_instance
    exact mono_of_mono l f
  have : IsOpenImmersion l := IsOpenImmersion.of_flat_of_mono l
  have hr : Set.range q.base ⊆ Set.range l.base := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact ⟨default, hlq⟩
  refine ⟨l, hl, ?_⟩
  have h := IsOpenImmersion.lift_fac l q hr
  have h' : IsOpenImmersion.lift l q hr = t := by
    rw [← hq]
    conv_rhs => rw [← h]
    rw [Category.assoc, hl, Category.comp_id]
  rw [← h', h]

/-- The final object of the small étale site of `Spec k`, `k` separably closed, with the lift `t`,
is an initial étale neighbourhood of the geometric point `t`. -/
noncomputable def isInitialPointSmallEtaleSpecElement :
    IsInitial (show (pointSmallEtale t).fiber.Elements from
      ⟨Scheme.Etale.mk (𝟙 (Spec (.of k))), pointSmallEtaleSpecElement t⟩) := by
  have hex (U : (pointSmallEtale t).fiber.Elements) :
      ∃ l : Spec (.of k) ⟶ U.1.left, l ≫ U.1.hom = 𝟙 _ ∧ t ≫ l = U.2.left :=
    exists_section_of_etale_of_isSepClosed t U.1.hom U.2.left (CategoryTheory.Over.w U.2)
  have : Surjective t := ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : Epi t := Flat.epi_of_flat_of_surjective t
  apply IsInitial.ofUniqueHom
    (fun U : (pointSmallEtale t).fiber.Elements ↦
      CategoryOfElements.homMk _ U
      (MorphismProperty.Over.homMk (hex U).choose (hex U).choose_spec.1) ?_)
    (fun U morphism ↦ ?_)
  · apply CategoryTheory.Over.OverMorphism.ext
    exact (hex U).choose_spec.2
  · apply CategoryOfElements.ext
    apply MorphismProperty.Over.Hom.ext
    have h : t ≫ morphism.1.left = U.2.left := congrArg (fun b ↦ b.left) morphism.2
    exact (cancel_epi t).1 (h.trans (hex U).choose_spec.2.symm)

end Initial

section Finite

/-- A module isomorphic to a finitely generated module is finitely generated. -/
private theorem moduleFinite_of_iso {R : Type*} [Ring R] {M N : ModuleCat R} (e : M ≅ N)
    (h : Module.Finite R M) : Module.Finite R N :=
  Module.Finite.equiv e.toLinearEquiv

/-- A finitely generated `ℤ`-module in which every element is killed by a positive integer is
finite. -/
private theorem finite_of_forall_exists_nsmul_eq_zero (M : Type*) [AddCommGroup M] [i : Module ℤ M]
    [Module.Finite ℤ M] (hM : ∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x = 0) : Finite M := by
  obtain rfl : i = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  refine Module.finite_of_fg_torsion M fun x ↦ ?_
  obtain ⟨n, hn, hx⟩ := hM x
  refine ⟨⟨(n : ℤ), by simpa using hn.ne'⟩, ?_⟩
  rw [Submonoid.mk_smul, Nat.cast_smul_eq_nsmul]
  exact hx

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] SmallEtale.isRightAdjointPushforward_moduleCat
  SmallEtale.hasWeakSheafifyOver_moduleCat Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable {k : Type u} [Field k] [IsSepClosed k] (Λ : Type r) [CommRing Λ]

/-- The global sections of a constructible sheaf of `Λ`-modules on `Spec k`, `k` separably closed,
are a finitely generated `Λ`-module. -/
theorem module_finite_etaleModuleGlobalSections_of_isSepClosed
    (N : EtaleModules.{u, r} Λ (Spec (.of k))) (hN : IsConstructibleEtaleModule Λ N) :
    Module.Finite Λ ((etaleModuleGlobalSections.{u, r} Λ (Spec (.of k))).obj N) := by
  let B := BigEtaleSite.containing (Spec (.of k))
  have hk : B.Contains (Spec (.of k)) := BigEtaleSite.contains_containing _
  rw [isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hk] at hN
  have : HasColimitsOfSize.{u, u} (ModuleCat.{max (u + 1) r} Λ) :=
    hasColimitsOfSizeShrink.{u, u, max (u + 1) r, max (u + 1) r} _
  let E := SmallEtale.sheafEquiv B (Spec (.of k)) hk (ModuleCat.{max (u + 1) r} Λ)
  let t : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let s : GeometricPoint (Spec (.of k)) := ⟨AlgebraicClosure k, t⟩
  have h₁ : Module.Finite Λ (((etaleModuleStalkFunctor B (B.obj _ hk) Λ s :
      Sheaf _ (ModuleCat.{max (u + 1) r} Λ) ⥤ ModuleCat.{max (u + 1) r} Λ)).obj
        (E.inverse.obj N)) := by
    have h := stalk_prop_of_isStratifiedLocallyConstantWith B (B.obj _ hk) Λ
      (ModuleCat.isFG Λ : ModuleCat.{max (u + 1) r} Λ → Prop)
      (fun {_ _} e hE => by
        rw [ModuleCat.isFG_iff] at hE ⊢
        have := hE
        exact Module.Finite.equiv e.toLinearEquiv)
      (fun _ hE => by
        rw [ModuleCat.isFG_iff]
        have := hE
        infer_instance)
      _ hN s
    rwa [ModuleCat.isFG_iff] at h
  have h₂ := finite_sheafFiber_sheafEquiv B (B.obj _ hk) Λ s _ h₁
  let Φ := Scheme.pointSmallEtale t
  have h₃ : Module.Finite Λ ((Φ.sheafFiber (A := ModuleCat.{max (u + 1) r} Λ)).obj N) :=
    moduleFinite_of_iso ((Φ.sheafFiber (A := ModuleCat.{max (u + 1) r} Λ)).mapIso
      (E.counitIso.app N)) h₂
  have : IsIso ((Φ.presheafFiberCocone N.obj).ι.app
      (op ⟨Scheme.Etale.mk (𝟙 (Spec (.of k))), pointSmallEtaleSpecElement t⟩)) :=
    (Φ.isColimitPresheafFiberCocone N.obj).isIso_ι_app_of_isTerminal
      (op ⟨Scheme.Etale.mk (𝟙 (Spec (.of k))), pointSmallEtaleSpecElement t⟩)
      (isInitialPointSmallEtaleSpecElement t).op
  have h₄ : Module.Finite Λ (N.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))) :=
    moduleFinite_of_iso (asIso ((Φ.presheafFiberCocone N.obj).ι.app
      (op ⟨Scheme.Etale.mk (𝟙 (Spec (.of k))), pointSmallEtaleSpecElement t⟩))).symm h₃
  exact moduleFinite_of_iso ((Sheaf.ΓNatIsoSheafSections _ _
    (isTerminalEtaleMkId (Spec (.of k)))).app N).symm h₄

/-- The cohomology groups of `RΓ(Spec k, L)`, `k` separably closed, are finitely generated
`Λ`-modules if the cohomology sheaves of `L ∈ D⁺(Spec k_ét, Λ)` are constructible. -/
theorem module_finite_homology_etaleModuleDerivedGlobalSections_of_isSepClosed
    (L : DerivedCategory.Plus (EtaleModules.{u, r} Λ (Spec (.of k))))
    (hL : ∀ q : ℤ, IsConstructibleEtaleModule Λ
      ((DerivedCategory.Plus.homologyFunctor _ q).obj L)) (n : ℤ) :
    Module.Finite Λ ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{max (u + 1) r} Λ) n).obj
      ((etaleModuleDerivedGlobalSections.{u, r} Λ (Spec (.of k))).obj L)) :=
  moduleFinite_of_iso (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed k Λ L n).symm
    (module_finite_etaleModuleGlobalSections_of_isSepClosed Λ _ (hL n))

/-- A global section of a torsion sheaf of `Λ`-modules on `Spec k`, `k` separably closed, is killed
by a positive integer: every covering sieve of `Spec k` contains the identity. -/
theorem exists_nsmul_eq_zero_of_isTorsionEtaleModule_of_isSepClosed
    (N : EtaleModules.{u, r} Λ (Spec (.of k))) (hN : IsTorsionEtaleModule Λ (Spec (.of k)) N)
    (x : (etaleModuleGlobalSections.{u, r} Λ (Spec (.of k))).obj N) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let e := ((Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId (Spec (.of k)))).app
    N).toLinearEquiv
  obtain ⟨R, hR, h⟩ := hN (Scheme.Etale.mk (𝟙 (Spec (.of k)))) (e x)
  obtain ⟨W, g, hg, y, hy⟩ := (pointSmallEtale (𝟙 (Spec (.of k)))).jointly_surjective R hR
    (pointSmallEtaleIdElement k)
  let l : Scheme.Etale.mk (𝟙 (Spec (.of k))) ⟶ W :=
    MorphismProperty.Over.homMk y.left (CategoryTheory.Over.w y)
  have hl : l ≫ g = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    exact congrArg (fun b ↦ b.left) hy
  obtain ⟨n, hn, hx⟩ := h _ (l ≫ g) (R.downward_closed hg l)
  refine ⟨n, hn, e.injective ?_⟩
  rw [hl, op_id, N.obj.map_id] at hx
  rw [map_nsmul, map_zero]
  exact hx

/-- The cohomology groups of `RΓ(Spec k, L)`, `k` separably closed, are finite if the cohomology
sheaves of `L ∈ D⁺(Spec k_ét, ℤ)` are constructible torsion sheaves. -/
theorem finite_homology_etaleModuleDerivedGlobalSections_int_of_isSepClosed
    (L : DerivedCategory.Plus (EtaleModules.{u, 0} ℤ (Spec (.of k))))
    (hL : ∀ q : ℤ, IsConstructibleEtaleModule ℤ ((DerivedCategory.Plus.homologyFunctor _ q).obj L) ∧
      IsTorsionEtaleModule ℤ (Spec (.of k)) ((DerivedCategory.Plus.homologyFunctor _ q).obj L))
    (n : ℤ) :
    Finite ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} ℤ) n).obj
      ((etaleModuleDerivedGlobalSections.{u, 0} ℤ (Spec (.of k))).obj L)) := by
  have hf := module_finite_homology_etaleModuleDerivedGlobalSections_of_isSepClosed ℤ L
    (fun q ↦ (hL q).1) n
  let e := (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed.{u, 0} k ℤ L n).toLinearEquiv
  refine finite_of_forall_exists_nsmul_eq_zero _ fun x ↦ ?_
  obtain ⟨m, hm, hx⟩ := exists_nsmul_eq_zero_of_isTorsionEtaleModule_of_isSepClosed ℤ _
    (hL n).2 (e x)
  refine ⟨m, hm, e.injective ?_⟩
  rw [map_zero, map_nsmul]
  exact hx

end Finite

end AlgebraicGeometry.Scheme
