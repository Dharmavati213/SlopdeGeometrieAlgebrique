/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Module.InjectiveHull.Basic.IndecomposableInjective
import StacksFrontier.AlgebraicGeometry.AffineVanishingUnbounded
import StacksFrontier.RingTheory.LocalCohomology.ModelComparison.Noetherian

/-!
# Maps from a finite module to a complex with torsion cohomology

Let `A` be a noetherian ring, `I` an ideal, `N` a finite `A`-module and `W` an object of `D(A)`,
bounded below, whose cohomology modules are `I`-power torsion. Every morphism `N[0] ⟶ W` factors
through `N/IⁿN` for some `n` (`DerivedCategory.exists_factorization_of_isIPowerTorsion`).

Proof: `W` is represented by a bounded below complex of injective modules, whose subcomplex of
`I`-power torsion elements is quasi-isomorphic to it and again consists of injective modules
([Stacks, Tag 08XW]). A morphism from `N[0]` is a cocycle `N → Wᵒ` of that subcomplex, and its
image is killed by a power of `I`, because `N` is finite.
-/

universe u

open CategoryTheory Limits

attribute [local instance 10000] HasDerivedCategory.standard

namespace DerivedCategory

variable {A : Type u} [CommRing A]

/-- The subcomplex of `I`-power torsion elements of a complex of modules. -/
noncomputable abbrev torsionComplex (I : Ideal A) (E : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  ((Dualizing.powerTorsionFunctor.{u, u} A I).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (ObjectProperty.ι (fun M : ModuleCat.{u} A => IsIPowerTorsion A M I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj E

/-- Being `I`-power torsion is invariant under isomorphism. -/
theorem isIPowerTorsion_of_iso {I : Ideal A} {M N : ModuleCat.{u} A} (e : M ≅ N)
    (h : IsIPowerTorsion A M I) : IsIPowerTorsion A N I := fun m => by
  obtain ⟨n, hn, hm⟩ := h (e.inv.hom m)
  refine ⟨n, hn, fun a ha => ?_⟩
  have h0 := congrArg e.hom.hom (hm a ha)
  rw [← map_smul, map_zero] at h0
  exact (ConcreteCategory.congr_hom e.inv_hom_id (a • m)).symm.trans h0

/-- Every morphism into a K-injective complex in the derived category is a chain map. -/
theorem exists_Q_map_eq {K E : CochainComplex (ModuleCat.{u} A) ℤ} [E.IsKInjective]
    (x : Q.obj K ⟶ Q.obj E) : ∃ f : K ⟶ E, Q.map f = x := by
  let i := quotientCompQhIso (ModuleCat.{u} A)
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ)).obj K) E).surjective
    (i.hom.app K ≫ x ≫ i.inv.app E)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{u} A)
    (ComplexShape.up ℤ)).map_surjective g
  refine ⟨f, ?_⟩
  have hnat := i.hom.naturality f
  rw [← cancel_epi (i.hom.app K), ← hnat]
  have h1 : (HomotopyCategory.quotient (ModuleCat.{u} A) (ComplexShape.up ℤ) ⋙
      (Qh : _ ⥤ DerivedCategory (ModuleCat.{u} A))).map f ≫ i.hom.app E =
      (i.hom.app K ≫ x ≫ i.inv.app E) ≫ i.hom.app E := congrArg (· ≫ i.hom.app E) hg
  refine h1.trans ?_
  simp

/-- A bounded below object with `I`-power torsion cohomology is represented by a K-injective
complex of `I`-power torsion modules. -/
theorem exists_kInjective_torsion_representative [IsNoetherianRing A] (I : Ideal A)
    (W : DerivedCategory (ModuleCat.{u} A)) (b : ℤ) (hb : W.IsGE b)
    (htors : ∀ i, IsIPowerTorsion A ((homologyFunctor (ModuleCat.{u} A) i).obj W) I) :
    ∃ E : CochainComplex (ModuleCat.{u} A) ℤ, E.IsKInjective ∧
      (∀ i, IsIPowerTorsion A (E.X i) I) ∧ Nonempty (Q.obj E ≅ W) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE W b
  obtain ⟨L, s, hs, hLinj, hLb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K b
  have hsiso : IsIso (Q.map s) := (isIso_Q_map_iff_quasiIso _ _).mpr hs
  let eL : Q.obj L ≅ W := (asIso (Q.map s)).symm ≪≫ e.symm
  have htorsL : ∀ i, IsIPowerTorsion A (L.homology i) I := fun i =>
    isIPowerTorsion_of_iso
      ((homologyFunctor (ModuleCat.{u} A) i).mapIso eL.symm ≪≫
        (homologyFunctorFactors (ModuleCat.{u} A) i).app L) (htors i)
  have hLinj' : ∀ i, Injective (L.X i) := hLinj
  have hq : QuasiIso ((Dualizing.TorsionCounit.powerTorsionSubcomplexι.{u, u} A I).app L) :=
    Dualizing.TorsionCounit.quasiIso_powerTorsionSubcomplexι_app_of_injective.{u, u} A I L htorsL
  let E : CochainComplex (ModuleCat.{u} A) ℤ := torsionComplex I L
  have hEinj : ∀ i, Injective (E.X i) := fun i => by
    have : Module.Injective A (L.X i) := Module.injective_module_of_injective_object A (L.X i)
    have h := Module.injective_primaryComponent (L.X i) I
    exact Module.injective_object_of_injective_module A (Ideal.primaryComponent (L.X i) I)
  have hEb : E.IsStrictlyGE b := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    have hz := L.isZero_of_isStrictlyGE b i hi
    have : Subsingleton (L.X i) := ModuleCat.subsingleton_of_isZero hz
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of A (Ideal.primaryComponent (L.X i) I))
  have hEK : E.IsKInjective := CochainComplex.isKInjective_of_injective E b
  have hiso : IsIso (Q.map ((Dualizing.TorsionCounit.powerTorsionSubcomplexι.{u, u} A I).app L)) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr hq
  exact ⟨E, hEK, fun i => ((Dualizing.powerTorsionFunctor.{u, u} A I).obj (L.X i)).property,
    ⟨asIso (Q.map ((Dualizing.TorsionCounit.powerTorsionSubcomplexι.{u, u} A I).app L)) ≪≫ eL⟩⟩

/-- **Maps from a finite module into a torsion complex.** Every morphism `N[0] ⟶ W` in `D(A)`, `N`
finite, `W` bounded below with `I`-power torsion cohomology, factors through `N/IⁿN` for some
`n`. -/
theorem exists_factorization_of_isIPowerTorsion [IsNoetherianRing A] (I : Ideal A)
    (W : DerivedCategory (ModuleCat.{u} A)) (b : ℤ) (hb : W.IsGE b)
    (htors : ∀ i, IsIPowerTorsion A ((homologyFunctor (ModuleCat.{u} A) i).obj W) I)
    (N : ModuleCat.{u} A) [Module.Finite A N]
    (x : (singleFunctor (ModuleCat.{u} A) 0).obj N ⟶ W) :
    ∃ (n : ℕ) (y : (singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (N ⧸ (I ^ n • ⊤ : Submodule A N))) ⟶ W),
      x = (singleFunctor (ModuleCat.{u} A) 0).map
        (ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ) ≫ y := by
  obtain ⟨E, hEK, hEtors, ⟨e⟩⟩ := exists_kInjective_torsion_representative I W b hb htors
  let S := CochainComplex.singleFunctor (ModuleCat.{u} A) 0
  let σ := singleFunctorIsoCompQ (ModuleCat.{u} A) 0
  -- a chain map representing `x`
  obtain ⟨f, hf⟩ : ∃ f : S.obj N ⟶ E, Q.map f = σ.inv.app N ≫ x ≫ e.inv :=
    exists_Q_map_eq _
  let φ : N ⟶ E.X 0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv ≫ f.f 0
  have hφd : ∀ k, φ ≫ E.d 0 k = 0 := by
    intro k
    have hc := f.comm 0 k
    have hz : (S.obj N).d 0 k = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
    rw [hz, zero_comp] at hc
    simp only [φ, Category.assoc, hc, comp_zero]
  -- a power of `I` kills the image of `N`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ I ^ n, ∀ m : N, a • φ.hom m = 0 := by
    obtain ⟨t, ht⟩ := (inferInstance : Module.Finite A N).fg_top
    choose k hk using fun m : N => hEtors 0 (φ.hom m)
    refine ⟨t.sup k, fun a ha m => ?_⟩
    have hm : m ∈ Submodule.span A (t : Set N) := ht ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hmt => exact (hk m).2 a (Ideal.pow_le_pow_right (Finset.le_sup hmt) ha)
    | zero => rw [map_zero, smul_zero]
    | add m m' _ _ h h' => rw [map_add, smul_add, h, h', add_zero]
    | smul r m _ h => rw [map_smul, smul_comm, h, smul_zero]
  have hle : (I ^ n • ⊤ : Submodule A N) ≤ LinearMap.ker φ.hom := by
    refine Submodule.smul_le.mpr fun a ha m _ => ?_
    rw [LinearMap.mem_ker, map_smul]
    exact hn a ha m
  let ψ : ModuleCat.of A (N ⧸ (I ^ n • ⊤ : Submodule A N)) ⟶ E.X 0 :=
    ModuleCat.ofHom ((I ^ n • ⊤ : Submodule A N).liftQ φ.hom hle)
  have hψ : ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ ≫ ψ = φ := by
    ext m
    rfl
  have hepi : Epi (ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ) :=
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
  let g : S.obj (ModuleCat.of A (N ⧸ (I ^ n • ⊤ : Submodule A N))) ⟶ E :=
    HomologicalComplex.mkHomFromSingle ψ fun k _ => by
      rw [← cancel_epi (ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ), ← Category.assoc, hψ,
        hφd, comp_zero]
  have hfg : f = S.map (ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ) ≫ g := by
    refine HomologicalComplex.from_single_hom_ext ?_
    have h1 : g.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫ ψ :=
      HomologicalComplex.mkHomFromSingle_f _ _
    have h2 : (S.map (ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ)).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom ≫
          ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv :=
      HomologicalComplex.single_map_f_self _ _ _
    rw [HomologicalComplex.comp_f, h1, h2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hψ, φ, Iso.hom_inv_id_assoc]
  refine ⟨n, σ.hom.app _ ≫ Q.map g ≫ e.hom, ?_⟩
  have hnat := σ.hom.naturality (ModuleCat.ofHom (I ^ n • ⊤ : Submodule A N).mkQ)
  have h1 : x = σ.hom.app N ≫ Q.map f ≫ e.hom := by
    rw [hf]; simp
  rw [h1, hfg, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hnat]

end DerivedCategory
