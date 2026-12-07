/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChangeUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula

/-!
# SGA 4, Exposé XVII, 5.4: the Künneth formula for `Rf_!`

Let `f : X' → X` and `g : Y' → Y` be separated morphisms of finite type of schemes over `S`. Put
`Z = X ×_S Y` and `Z' = X' ×_S Y'`, with `h : Z' → Z`. Then for complexes `K` on `X'` and `L` on
`Y'` (torsion coefficients)

`p^* Rf_! K ⊗ q^* Rg_! L ≅ Rh_! (p'^* K ⊗ q'^* L)`.

This is `nonempty_kunnethIso`.

The proof cuts `h` into two steps `Z' → X' ×_S Y → Z`, and uses base change (5.2.6) and the
projection formula (5.2.9) at each step.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVII

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

section

variable (Λ : Type) [CommRing Λ]

/-- Two equal morphisms have isomorphic derived inverse images. -/
noncomputable def derivedInverseImageIsoOfEq {X Y : Scheme.{u}} {a b : X ⟶ Y} (h : a = b)
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    (etaleModuleDerivedInverseImage.{u, 0} Λ a).obj K ≅
      (etaleModuleDerivedInverseImage.{u, 0} Λ b).obj K :=
  eqToIso (by subst h; rfl)

variable (n : ℕ) (hn : 0 < n) (hΛ : (n : Λ) = 0)

include hn hΛ

/-- The projection formula with the factors in the other order: `K ⊗ Rf_! E ≅ Rf_!(f^* K ⊗ E)`. -/
theorem nonempty_tensor_lowerShriek_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (E : DerivedCategory (EtaleModules.{u, 0} Λ X))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    Nonempty (((etaleDerivedTensor.{u, 0} Λ Y).obj K).obj
        ((derivedLowerShriekUnbounded.{u, 0} f j Λ).obj E) ≅
      (derivedLowerShriekUnbounded.{u, 0} f j Λ).obj
        (((etaleDerivedTensor.{u, 0} Λ X).obj
          ((etaleModuleDerivedInverseImage.{u, 0} Λ f).obj K)).obj E)) := by
  have := (Stacks.EtaleCohomology.isIso_derivedLowerShriekUnboundedTensorMap Λ n hn hΛ f).2 j E K
  exact ⟨etaleDerivedTensorBraidingIso.{u, 0} Λ Y _ _ ≪≫
    asIso (derivedLowerShriekUnboundedTensorMap.{u, 0} Λ j E K) ≪≫
    (derivedLowerShriekUnbounded.{u, 0} f j Λ).mapIso
      (etaleDerivedTensorBraidingIso.{u, 0} Λ X _ _)⟩

/-- `R(g ∘ f)_! K ≅ Rg_! (Rf_! K)`, for a composite given by an equation. -/
theorem nonempty_lowerShriek_comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] [CompactSpace Z] [QuasiSeparatedSpace Z] [IsSeparated f]
    [LocallyOfFiniteType f] [IsSeparated g] [LocallyOfFiniteType g]
    (jf : CompactificationOf (Over.mk f)) (jg : CompactificationOf (Over.mk g))
    (jh : CompactificationOf (Over.mk h)) (K : DerivedCategory (EtaleModules.{u, 0} Λ X)) :
    Nonempty ((derivedLowerShriekUnbounded.{u, 0} h jh Λ).obj K ≅
      (derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj
        ((derivedLowerShriekUnbounded.{u, 0} f jf Λ).obj K)) := by
  subst e
  exact ⟨(derivedLowerShriekUnboundedCompIso Λ ⟨n, hn, hΛ⟩ f g jf jg jh).app K⟩

/-- XVII.5.4.3, the Künneth formula. Let `f : X' → X` and `g : Y' → Y` be separated morphisms of
finite type of `S`-schemes, `Z = X ×_S Y`, `Z' = X' ×_S Y'` and `h : Z' → Z` the product of `f`
and `g`. Let `n > 0` be zero in `Λ`. For `K ∈ D(X', Λ)` and `L ∈ D(Y', Λ)` there is an isomorphism
`p^* Rf_! K ⊗ q^* Rg_! L ≅ Rh_! (p'^* K ⊗ q'^* L)`.

Differences with SGA. The ring `Λ` is constant and commutative; SGA has a torsion sheaf of rings on
`S`. The schemes are quasi-compact and quasi-separated. The complexes may be unbounded. The theorem
says that the two sides are isomorphic; it does not say that SGA's Künneth arrow is an isomorphism.
Each `R(-)_!` is computed with any compactification. -/
theorem nonempty_kunnethIso {S X Y Z X' Y' Z' : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} {p : Z ⟶ X}
    {q : Z ⟶ Y} (hZ : IsPullback p q a b) {f : X' ⟶ X} {g : Y' ⟶ Y} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y'}
    (hZ' : IsPullback p' q' (f ≫ a) (g ≫ b)) {h : Z' ⟶ Z} (hp : h ≫ p = p' ≫ f)
    (hq : h ≫ q = q' ≫ g) [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace Z]
    [QuasiSeparatedSpace Z] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g] (jf : CompactificationOf (Over.mk f))
    (jg : CompactificationOf (Over.mk g)) (jh : CompactificationOf (Over.mk h))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ X'))
    (L : DerivedCategory (EtaleModules.{u, 0} Λ Y')) :
    Nonempty (((etaleDerivedTensor.{u, 0} Λ Z).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ p).obj
          ((derivedLowerShriekUnbounded.{u, 0} f jf Λ).obj K))).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ q).obj
          ((derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj L)) ≅
      (derivedLowerShriekUnbounded.{u, 0} h jh Λ).obj
        (((etaleDerivedTensor.{u, 0} Λ Z').obj
          ((etaleModuleDerivedInverseImage.{u, 0} Λ p').obj K)).obj
          ((etaleModuleDerivedInverseImage.{u, 0} Λ q').obj L))) := by
  have hm : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0 := ⟨n, hn, hΛ⟩
  -- the middle scheme `W = X' ×_X Z`
  let W := pullback f p
  let p₁ : W ⟶ X' := pullback.fst f p
  let f₁ : W ⟶ Z := pullback.snd f p
  have hW : IsPullback p₁ f₁ f p := IsPullback.of_hasPullback f p
  have hW' : IsPullback p₁ (f₁ ≫ q) (f ≫ a) b := (hW.flip.paste_horiz hZ.flip).flip
  let k : Z' ⟶ W := pullback.lift p' h hp.symm
  have hk₁ : k ≫ p₁ = p' := pullback.lift_fst _ _ _
  have hk₂ : k ≫ f₁ = h := pullback.lift_snd _ _ _
  have hk : IsPullback k q' (f₁ ≫ q) g :=
    IsPullback.of_right (by rw [hk₁]; exact hZ') (by rw [← Category.assoc, hk₂, hq]) hW'
  have hsf : IsSeparated f₁ := MorphismProperty.of_isPullback hW ‹_›
  have hlf : LocallyOfFiniteType f₁ := MorphismProperty.of_isPullback hW ‹_›
  have hqf : QuasiCompact f₁ := MorphismProperty.of_isPullback hW ‹_›
  have hsk : IsSeparated k := MorphismProperty.of_isPullback hk.flip ‹_›
  have hlk : LocallyOfFiniteType k := MorphismProperty.of_isPullback hk.flip ‹_›
  have hqk : QuasiCompact k := MorphismProperty.of_isPullback hk.flip ‹_›
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace f₁
  have : QuasiSeparated f₁ := IsSeparated.instQuasiSeparated _
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated f₁
  have : CompactSpace Z' := QuasiCompact.compactSpace_of_compactSpace k
  have : QuasiSeparated k := IsSeparated.instQuasiSeparated _
  have : QuasiSeparatedSpace Z' := quasiSeparatedSpace_of_quasiSeparated k
  -- the induced compactifications
  let j₁ : CompactificationOf (Over.mk f₁) := jf.baseChange hW
  let j₂ : CompactificationOf (Over.mk k) := jg.baseChange hk.flip
  let K₁ := (etaleModuleDerivedInverseImage.{u, 0} Λ p₁).obj K
  let L₁ := (etaleModuleDerivedInverseImage.{u, 0} Λ q').obj L
  have e₁ : (etaleModuleDerivedInverseImage.{u, 0} Λ p).obj
      ((derivedLowerShriekUnbounded.{u, 0} f jf Λ).obj K) ≅
      (derivedLowerShriekUnbounded.{u, 0} f₁ j₁ Λ).obj K₁ :=
    (derivedLowerShriekUnboundedBaseChangeIso Λ hm hW jf).app K
  have e₂ : (etaleModuleDerivedInverseImage.{u, 0} Λ f₁).obj
      ((etaleModuleDerivedInverseImage.{u, 0} Λ q).obj
        ((derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj L)) ≅
      (derivedLowerShriekUnbounded.{u, 0} k j₂ Λ).obj L₁ :=
    ((etaleModuleDerivedInverseImageSchemeCompIso.{u, 0} Λ f₁ q).app _).symm ≪≫
      (derivedLowerShriekUnboundedBaseChangeIso Λ hm hk.flip jg).app L
  have e₃ : (etaleModuleDerivedInverseImage.{u, 0} Λ k).obj K₁ ≅
      (etaleModuleDerivedInverseImage.{u, 0} Λ p').obj K :=
    ((etaleModuleDerivedInverseImageSchemeCompIso.{u, 0} Λ k p₁).app K).symm ≪≫
      derivedInverseImageIsoOfEq Λ hk₁ K
  have := (Stacks.EtaleCohomology.isIso_derivedLowerShriekUnboundedTensorMap Λ n hn hΛ f₁).2 j₁ K₁
    ((etaleModuleDerivedInverseImage.{u, 0} Λ q).obj
      ((derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj L))
  obtain ⟨e₄⟩ := nonempty_tensor_lowerShriek_iso Λ n hn hΛ k j₂ L₁ K₁
  obtain ⟨e₅⟩ := nonempty_lowerShriek_comp_iso Λ n hn hΛ k f₁ h hk₂ j₂ j₁ jh
    (((etaleDerivedTensor.{u, 0} Λ Z').obj
      ((etaleModuleDerivedInverseImage.{u, 0} Λ k).obj K₁)).obj L₁)
  exact ⟨((etaleDerivedTensor.{u, 0} Λ Z).mapIso e₁).app _ ≪≫
    asIso (derivedLowerShriekUnboundedTensorMap.{u, 0} Λ j₁ K₁ _) ≪≫
    (derivedLowerShriekUnbounded.{u, 0} f₁ j₁ Λ).mapIso
      (((etaleDerivedTensor.{u, 0} Λ W).obj K₁).mapIso e₂ ≪≫ e₄) ≪≫ e₅.symm ≪≫
    (derivedLowerShriekUnbounded.{u, 0} h jh Λ).mapIso
      (((etaleDerivedTensor.{u, 0} Λ Z').mapIso e₃).app _)⟩

end

end SGA.SGA4.ExposeXVII
