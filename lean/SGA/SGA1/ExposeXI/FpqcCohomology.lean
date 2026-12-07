/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology
import SGA.Foundations.Etale.CommutativeGroupSheaf
import SGA.SGA1.ExposeXI.GroupSchemeSequence

/-!
# SGA 1, Exposé XI, 4.8: the higher cohomology groups of a commutative group scheme

SGA considers the abelian sheaves ("Weil sheaves") for the faithfully flat and quasi-compact
morphisms between quasi-compact schemes over `S`. They form an abelian category with enough
injectives, and the derived functors of `F ↦ F(S)` are the groups `Hⁱ(S, F)`.

Here the sheaves are the abelian sheaves on the fpqc site of all schemes over `S`
(`fpqc S`), with values in the universe above the one of `S`; in that universe the site is small.

* `isGrothendieckAbelian_fpqcSheaf`, `enoughInjectives_fpqcSheaf`: exact inductive limits, a
  generator, enough injectives;
* `fpqcGrpSheaf G`: the sheaf given by a commutative group scheme `G`, and `fpqcH G n`, the group
  `Hⁿ(S, G)`;
* `fpqcHIsoRightDerived`: these are the right derived functors of `F ↦ F(S)`;
* `fpqcHZeroEquiv`, `fpqcHOneEquiv`: `H⁰(S, G)` is the group of sections of `G`, and `H¹(S, G)` is the
  group of classes of torsors under `G`, functorially (`fpqcHZeroEquiv_map`, `fpqcHOneEquiv_map`);
* `IsExactSeq.shortExact`: an exact sequence of group schemes gives an exact sequence of sheaves;
* `IsExactSeq.long_exact`: the exact sequence which continues XI.4.5.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Abelian

namespace SGA.SGA1.ExposeXI

variable (S : Scheme.{u})

/-- XI.4.8: the abelian sheaves on the fpqc site of `S` form an abelian category with exact
inductive limits and a generator. -/
instance isGrothendieckAbelian_fpqcSheaf :
    IsGrothendieckAbelian.{u + 1} (Sheaf (fpqc S) AddCommGrpCat.{u + 1}) := by
  have : EssentiallySmall.{u + 1} (Over S) :=
    essentiallySmallSelf.{u + 1} (Over S)
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall (fpqc S) AddCommGrpCat.{u + 1}

/-- XI.4.8: the abelian sheaves on the fpqc site of `S` have enough injectives. -/
instance enoughInjectives_fpqcSheaf :
    EnoughInjectives (Sheaf (fpqc S) AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.enoughInjectives

/-- The groups `Extⁿ` of abelian sheaves on the fpqc site of `S`. -/
instance hasExt_fpqcSheaf : HasExt.{u + 1} (Sheaf (fpqc S) AddCommGrpCat.{u + 1}) :=
  IsGrothendieckAbelian.hasExt _

instance additive_Γ_fpqcSheaf : (Sheaf.Γ (fpqc S) AddCommGrpCat.{u + 1}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- XI.4.8: `Hⁿ(S, F)` is the `n`-th right derived functor of `F ↦ F(S)`. -/
noncomputable def fpqcHIsoRightDerived (n : ℕ) :
    Sheaf.functorH.{u + 1, u + 1} (fpqc S) n ≅
      (Sheaf.Γ (fpqc S) AddCommGrpCat.{u + 1}).rightDerived n :=
  (Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0} (fpqc S) n).symm

variable {S} (G : Over S) [GrpObj G] [IsCommMonObj G]

/-- XI.4.8: the abelian sheaf given by a commutative group scheme `G` over `S`: its sections over `T`
are the points of `G` with values in `T`. -/
noncomputable abbrev fpqcGrpSheaf : Sheaf (fpqc S) AddCommGrpCat.{u + 1} :=
  PresheafOfGroups.toAbSheaf.{u + 1} (isCommutative_yonedaGrpObj (G := G)) (isSheaf_yonedaGrpObj G)

/-- XI.4.8: the group `Hⁿ(S, G)`, for a commutative group scheme `G` over `S`. -/
abbrev fpqcH (n : ℕ) : Type (u + 1) := Sheaf.H.{u + 1} (fpqcGrpSheaf G) n

/-- XI.4.8: `H⁰(S, G)` is the group of sections of `G` over `S`. -/
noncomputable def fpqcHZeroEquiv :
    fpqcH G 0 ≃+ Additive (yonedaGrpObj G |>.obj (op (Over.mk (𝟙 S)))) :=
  PresheafOfGroups.hZeroAddEquiv _ _ Over.mkIdTerminal

/-- XI.4.8: `H¹(S, G)` is the set of classes of torsors under `G`. -/
noncomputable def fpqcHOneEquiv : H1 (fpqc S) (yonedaGrpObj G) ≃ fpqcH G 1 :=
  PresheafOfGroups.h1EquivH _ _

/-- XI.4.8: the bijection of `H¹(S, G)` with the set of classes of torsors is an isomorphism of
groups. -/
theorem fpqcHOneEquiv_mul (a b : H1 (fpqc S) (yonedaGrpObj G)) :
    letI := H1.commGroupOfGrpObj (K := fpqc S) (G := G)
    fpqcHOneEquiv G (a * b) = fpqcHOneEquiv G a + fpqcHOneEquiv G b :=
  PresheafOfGroups.h1EquivH_mul _ _ a b

theorem fpqcHOneEquiv_trivialClass :
    fpqcHOneEquiv G (H1.trivialClass _ _ (isSheaf_yonedaGrpObj G)) = 0 :=
  PresheafOfGroups.h1EquivH_trivialClass _ _

variable {G} {H : Over S} [GrpObj H] [IsCommMonObj H] (w : G ⟶ H) [IsMonHom w]

/-- XI.4.8: a homomorphism of commutative group schemes gives a morphism of sheaves. -/
noncomputable def fpqcGrpSheafMap : fpqcGrpSheaf G ⟶ fpqcGrpSheaf H :=
  PresheafOfGroups.toAbSheafMap.{u + 1} _ _ _ _ (yonedaGrpObjMap w)

/-- XI.4.8: the map `Hⁿ(S, G) → Hⁿ(S, H)` given by a homomorphism `G → H`. -/
noncomputable def fpqcHMap (n : ℕ) : fpqcH G n →+ fpqcH H n :=
  ((Ext.mk₀ (fpqcGrpSheafMap w)).postcomp _ (add_zero n))

lemma fpqcHMap_apply (n : ℕ) (x : fpqcH G n) :
    fpqcHMap w n x = Sheaf.H.map (fpqcGrpSheafMap w) n x := rfl

/-- XI.4.8: on `H⁰`, the map is the composition of sections with `G → H`. -/
theorem fpqcHZeroEquiv_map (x : fpqcH G 0) :
    fpqcHZeroEquiv H (fpqcHMap w 0 x) =
      Additive.ofMul ((yonedaGrpObjMap w).app (op (Over.mk (𝟙 S))) (fpqcHZeroEquiv G x).toMul) :=
  PresheafOfGroups.hZeroAddEquiv_map _ _ _ _ (yonedaGrpObjMap w) Over.mkIdTerminal x

/-- XI.4.8: on `H¹`, the map is the map on classes of torsors of XI.4.4. -/
theorem fpqcHOneEquiv_map (c : H1 (fpqc S) (yonedaGrpObj G)) :
    fpqcHOneEquiv H (H1.map (yonedaGrpObjMap w) (isSheaf_yonedaGrpObj H) c) =
      fpqcHMap w 1 (fpqcHOneEquiv G c) :=
  PresheafOfGroups.h1EquivH_map _ _ _ _ (yonedaGrpObjMap w) c

namespace IsExactSeq

variable {G' G G'' : Over S} [GrpObj G'] [GrpObj G] [GrpObj G''] [IsCommMonObj G']
  [IsCommMonObj G] [IsCommMonObj G''] {u : G' ⟶ G} {v : G ⟶ G''} [IsMonHom u] [IsMonHom v]
  (h : IsExactSeq u v)

/-- The sequence of fpqc sheaves given by an exact sequence of commutative group schemes. -/
noncomputable abbrev fpqcShortComplex : ShortComplex (Sheaf (fpqc S) AddCommGrpCat.{u + 1}) :=
  PresheafOfGroups.toShortComplex.{u + 1} isCommutative_yonedaGrpObj isCommutative_yonedaGrpObj
    isCommutative_yonedaGrpObj (isSheaf_yonedaGrpObj G') (isSheaf_yonedaGrpObj G)
    (isSheaf_yonedaGrpObj G'') h.isShortExact

/-- XI.4.8: an exact sequence of commutative group schemes over `S` defines an exact sequence of
sheaves. -/
theorem shortExact : h.fpqcShortComplex.ShortExact :=
  PresheafOfGroups.IsShortExact.shortExact _ _ _ _ _ _ h.isShortExact

/-- XI.4.8: the coboundary `Hⁿ(S, G'') → Hⁿ⁺¹(S, G')`. -/
noncomputable def fpqcδ (n : ℕ) : fpqcH G'' n →+ fpqcH G' (n + 1) :=
  h.shortExact.extClass.postcomp _ rfl

/-- XI.4.8: the exact sequence
`0 → H⁰(S, G') → H⁰(S, G) → H⁰(S, G'') → H¹(S, G') → H¹(S, G) → H¹(S, G'') → H²(S, G') → ⋯`
which continues XI.4.5. In degrees `0` and `1` the groups and the maps given by functoriality are
those of XI.4.5 (`fpqcHZeroEquiv_map`, `fpqcHOneEquiv_map`). We do not compare the two coboundaries
`H⁰(S, G'') → H¹(S, G')`. -/
theorem long_exact :
    Function.Injective (fpqcHMap u 0) ∧
    (∀ (n : ℕ) (x : fpqcH G n), fpqcHMap v n x = 0 ↔ ∃ y, fpqcHMap u n y = x) ∧
    (∀ (n : ℕ) (x : fpqcH G'' n), h.fpqcδ n x = 0 ↔ ∃ y, fpqcHMap v n y = x) ∧
    (∀ (n : ℕ) (x : fpqcH G' (n + 1)), fpqcHMap u (n + 1) x = 0 ↔ ∃ y, h.fpqcδ n y = x) := by
  have hT := h.shortExact
  have := hT.mono_f
  refine ⟨?_, fun n x ↦ ⟨fun hx ↦ ?_, ?_⟩, fun n x ↦ ⟨fun hx ↦ ?_, ?_⟩,
    fun n x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · exact Ext.postcomp_mk₀_injective_of_mono _ (h.fpqcShortComplex.f)
  · exact Ext.covariant_sequence_exact₂ _ hT x hx
  · rintro ⟨y, rfl⟩
    exact (Ext.comp_assoc_of_second_deg_zero y (Ext.mk₀ h.fpqcShortComplex.f)
      (Ext.mk₀ h.fpqcShortComplex.g) (add_zero n)).trans (by
        rw [Ext.mk₀_comp_mk₀, h.fpqcShortComplex.zero, Ext.mk₀_zero, Ext.comp_zero])
  · exact Ext.covariant_sequence_exact₃ _ hT x rfl hx
  · rintro ⟨y, rfl⟩
    exact (Ext.comp_assoc_of_second_deg_zero y (Ext.mk₀ h.fpqcShortComplex.g)
      hT.extClass rfl).trans (by rw [hT.comp_extClass, Ext.comp_zero])
  · exact Ext.covariant_sequence_exact₁ _ hT x hx rfl
  · rintro ⟨y, rfl⟩
    exact (Ext.comp_assoc_of_third_deg_zero y hT.extClass (Ext.mk₀ h.fpqcShortComplex.f)
      rfl).trans (by rw [hT.extClass_comp, Ext.comp_zero])

end IsExactSeq

end SGA.SGA1.ExposeXI
