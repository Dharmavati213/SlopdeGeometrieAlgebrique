/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Sheaves.Flasque
import SGA.Foundations.Analytic.ModulesExactness
import SGA.Foundations.Analytic.ModulesLongExact
import SGA.Foundations.Cohomology.Leray
import SGA.SGA1.ExposeXII.RelativeComparison
import StacksFrontier.AlgebraicGeometry.RelativeLeray.Basic
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-!
# Vanishing of higher direct images of modules on locally ringed spaces

This is used in the proof of SGA 1, XII.4.2.

* `subsingleton_H'_of_isFlasque`: a flasque sheaf of abelian groups has no cohomology in positive degrees.
* `isZero_rightDerived_pushforward_pushforward`: if `I` is an injective `𝒪_X`-module, then `R^q g_* (f_* I) = 0` for
  `q > 0`.
* `isZero_rightDerived_pushforward_of_basis`: if `Hᵠ(f⁻¹ V, M) = 0` for `q ≥ p` and all `V` in a basis of open sets, then
  `Rᵖ f_* M = 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- A flasque sheaf of abelian groups has no cohomology in positive degrees. -/
theorem subsingleton_H'_of_isFlasque (q : ℕ) (V : Opens X) :
    ∀ (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [TopCat.Sheaf.IsFlasque F],
      Subsingleton (F.H' (q + 1) V) := by
  induction q with
  | zero =>
    intro F _
    let S := ShortComplex.cokernelSequence (Injective.ι F)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := inferInstanceAs (Mono (Injective.ι F))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι F))) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have : TopCat.Sheaf.IsFlasque S.X₁ := ‹_›
    exact subsingleton_H'_one_of_surjective hS V
      ((AddCommGrpCat.epi_iff_surjective _).mp (TopCat.Sheaf.IsFlasque.epi_of_shortExact hS))
  | succ q ih =>
    intro F _
    let S := ShortComplex.cokernelSequence (Injective.ι F)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := inferInstanceAs (Mono (Injective.ι F))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι F))) }
    have hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have : TopCat.Sheaf.IsFlasque S.X₁ := ‹_›
    have : TopCat.Sheaf.IsFlasque S.X₂ :=
      ⟨fun {_ _} i ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
        (@Stacks.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective _ S.X₂ hI _ _
          (leOfHom i.unop))⟩
    have : TopCat.Sheaf.IsFlasque S.X₃ := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
    exact (subsingleton_H'_succ_iff hS V q).mp (ih S.X₃)

end TopCat.Sheaf

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

open Stacks.Cohomology.RightDerivedDelta

variable {X Y Z : LocallyRingedSpace.{u}}

/-- An injective module is flasque. -/
lemma isFlasque_toAbSheaf_of_injective (I : X.Modules) [Injective I] : TopCat.Sheaf.IsFlasque I.toAbSheaf :=
  ⟨fun {_ _} i ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
    (@Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective _ _ X.ringCatSheaf I ‹_› _ _
      (leOfHom i.unop))⟩

/-- The direct image of an injective module is flasque. -/
lemma isFlasque_toAbSheaf_pushforward (f : X ⟶ Y) (I : X.Modules) [Injective I] :
    TopCat.Sheaf.IsFlasque ((pushforward f).obj I).toAbSheaf where
  epi {U V} i := (isFlasque_toAbSheaf_of_injective I).epi (U := op ((Opens.map f.base).obj U.unop))
      (V := op ((Opens.map f.base).obj V.unop)) ((Opens.map f.base).map i.unop).op

lemma subsingleton_H'_of_injective (I : X.Modules) [Injective I] (q : ℕ) (V : Opens X) :
    Subsingleton (I.toAbSheaf.H' (q + 1) V) :=
  have := isFlasque_toAbSheaf_of_injective I
  TopCat.Sheaf.subsingleton_H'_of_isFlasque q V _

/-- A map of modules is an epimorphism if it is surjective on sections over a basis of open sets. -/
lemma epi_of_surjective_of_basis {M N : X.Modules} (φ : M ⟶ N) {𝓑 : Set (Opens X)} (h𝓑 : Opens.IsBasis 𝓑)
    (h : ∀ V ∈ 𝓑, Function.Surjective (φ.val.app (op V))) : Epi φ := by
  let C : ShortComplex X.Modules := ShortComplex.mk φ (0 : N ⟶ (HasZeroObject.zero' X.Modules).1) comp_zero
  refine (ShortComplex.exact_iff_epi C rfl).mp ((exact_iff_stalkFunctor_map_exact C).mpr fun x ↦ ?_)
  rw [ShortComplex.moduleCat_exact_iff]
  intro n _
  obtain ⟨U, hxU, n, rfl⟩ := N.presheaf.exists_germ_eq n
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp h𝓑 hxU
  obtain ⟨m, hm⟩ := h V hV (N.presheaf.map (homOfLE hVU).op n)
  refine ⟨M.presheaf.germ V x hxV m, ?_⟩
  change stalkMap φ x (M.presheaf.germ V x hxV m) = N.presheaf.germ U x hxU n
  rw [stalkMap_germ]
  exact (congrArg (N.presheaf.germ V x hxV) hm).trans (N.presheaf.germ_res_apply (homOfLE hVU) x hxV n)

/-- If `Hᵠ(f⁻¹ V, M) = 0` for `q > p` and all `V` in a basis of open sets, then `Rᵖ⁺¹ f_* M = 0`. -/
theorem isZero_rightDerived_pushforward_of_basis (f : X ⟶ Y) {𝓑 : Set (Opens Y)} (h𝓑 : Opens.IsBasis 𝓑) (p : ℕ) :
    ∀ (M : X.Modules) (_ : ∀ V ∈ 𝓑, ∀ q, p ≤ q →
      Subsingleton (M.toAbSheaf.H' (q + 1) ((Opens.map f.base).obj V))),
      IsZero (((pushforward f).rightDerived (p + 1)).obj M) := by
  induction p with
  | zero =>
    intro M hM
    let S : ShortComplex X.Modules := ShortComplex.cokernelSequence (Injective.ι M)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := inferInstanceAs (Mono (Injective.ι M))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι M))) }
    have hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    have hep : Epi ((pushforward f).map S.g) := by
      refine epi_of_surjective_of_basis _ h𝓑 fun V hV ↦ ?_
      exact TopCat.Sheaf.surjective_app_of_subsingleton_H'_one (shortExact_map_toAbFunctor hS) _ (hM V hV 0 le_rfl)
    have hep₀ : Epi (((pushforward f).rightDerived 0).map S.g) := by
      have hnat := (pushforward f).rightDerivedZeroIsoSelf.hom.naturality S.g
      have : Epi (((pushforward f).rightDerived 0).map S.g ≫
          (pushforward f).rightDerivedZeroIsoSelf.hom.app S.X₃) :=
        (show _ = _ from hnat).symm ▸ epi_comp' inferInstance hep
      have e : ((pushforward f).rightDerived 0).map S.g = (((pushforward f).rightDerived 0).map S.g ≫
          (pushforward f).rightDerivedZeroIsoSelf.hom.app S.X₃) ≫
            (pushforward f).rightDerivedZeroIsoSelf.inv.app S.X₃ := by
        rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      rw [e]
      exact epi_comp' this inferInstance
    exact isZero_rightDerived_succ_X₁_of_epi hS (pushforward f) 0 hep₀
      ((pushforward f).isZero_rightDerived_obj_injective_succ 0 S.X₂)
  | succ p ih =>
    intro M hM
    let S : ShortComplex X.Modules := ShortComplex.cokernelSequence (Injective.ι M)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := inferInstanceAs (Mono (Injective.ι M))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι M))) }
    have hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under M))
    refine isZero_rightDerived_succ_X₁_of_injective hS (pushforward f) p (ih S.X₃ fun V hV q hq ↦ ?_)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have h₁ : H'.δ hS (q + 1) _ x = 0 := @Subsingleton.elim _ (hM V hV (q + 1) (by omega)) _ _
    obtain ⟨y, rfl⟩ := (H'.exact_map_δ hS (q + 1) _ x).mp h₁
    have hy : y = 0 := @Subsingleton.elim _ (subsingleton_H'_of_injective S.X₂ q _) _ _
    rw [hy, map_zero]

/-- If `I` is an injective module, then `Rᵠ g_* (f_* I) = 0` for `q > 0`. -/
theorem isZero_rightDerived_pushforward_pushforward (f : X ⟶ Y) (g : Y ⟶ Z) (I : X.Modules) [Injective I] (q : ℕ) :
    IsZero (((pushforward g).rightDerived (q + 1)).obj ((pushforward f).obj I)) := by
  refine isZero_rightDerived_pushforward_of_basis g (𝓑 := Set.univ)
    (Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ⟨U, trivial, hx, le_rfl⟩) q _ fun V _ r _ ↦ ?_
  have := isFlasque_toAbSheaf_pushforward f I
  exact TopCat.Sheaf.subsingleton_H'_of_isFlasque r _ _

/-- If the sections of `M` over the sets `f⁻¹ V` are `0`, for all `V` in a basis of open sets, then `R⁰ f_* M = 0`. -/
theorem isZero_rightDerived_zero_pushforward_of_basis (f : X ⟶ Y) {𝓑 : Set (Opens Y)} (h𝓑 : Opens.IsBasis 𝓑)
    (M : X.Modules) (hM : ∀ V ∈ 𝓑, Subsingleton (M.toAbSheaf.H' 0 ((Opens.map f.base).obj V))) :
    IsZero (((pushforward f).rightDerived 0).obj M) := by
  refine IsZero.of_iso ?_ ((pushforward f).rightDerivedZeroIsoSelf.app M)
  have hep : Epi (0 : (pushforward f).obj M ⟶ (pushforward f).obj M) := by
    refine epi_of_surjective_of_basis _ h𝓑 fun V hV m ↦ ⟨0, ?_⟩
    have := hM V hV
    have : Subsingleton (M.toAbSheaf.obj.obj (op ((Opens.map f.base).obj V))) :=
      (CategoryTheory.Sheaf.H'.equiv₀ M.toAbSheaf ((Opens.map f.base).obj V)).symm.injective.subsingleton
    exact Subsingleton.elim (α := M.toAbSheaf.obj.obj (op ((Opens.map f.base).obj V))) _ _
  exact IsZero.of_epi_zero ((pushforward f).obj M) _

end AlgebraicGeometry.LocallyRingedSpace.Modules
