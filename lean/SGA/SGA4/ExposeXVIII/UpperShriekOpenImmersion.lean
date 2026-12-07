/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CompactSupportFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.IndependenceCoefficientUniverse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DerivedAdjunctionUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekCompactification

/-!
# SGA 4 XVIII 3.1.8 (iii): `Rf^! = f^*` for an open immersion

SGA 4 XVIII 3.1.8 (iii): if `f` is étale, `Rf^!` is the inverse image `f^*`. Formalized here for a
quasi-compact open immersion `f : U ⟶ X` (`etaleDerivedUpperShriekIsoOfIsOpenImmersion`): `X` is a
compactification of `U` over `X`, so `Rf_!` is extension by zero
(`etaleDerivedLowerShriekIsoOfIsOpenImmersion`), and the right adjoint of extension by zero is
`f^*`.
Constant torsion ring `Λ`, unbounded derived categories.

Missing: 3.1.8 (iii) for other étale morphisms, (i) and (ii).
-/

universe u r

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

variable {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f] [QuasiCompact f] [CompactSpace X]
  [QuasiSeparatedSpace X]

omit [QuasiCompact f] [CompactSpace X] [QuasiSeparatedSpace X] in
/-- `X` is a compactification over `X` of an open subscheme `U` of `X`. -/
noncomputable def compactificationOfIsOpenImmersion : CompactificationOf (Over.mk f) :=
  ⟨StructuredArrow.mk (Y := Over.mk (𝟙 X)) (Over.homMk (U := Over.mk f) f
    (Category.comp_id f)),
    ⟨inferInstanceAs (IsOpenImmersion f), inferInstanceAs (IsProper (𝟙 X))⟩⟩

variable (Λ : Type r) [Ring Λ] (hΛ : ∃ m : ℕ, 0 < m ∧ (m : Λ) = 0)

/-- For a quasi-compact open immersion `f : U ⟶ X` and a torsion ring `Λ`, `Rf_!` is extension by
zero. -/
noncomputable def etaleDerivedLowerShriekIsoOfIsOpenImmersion :
    f.etaleDerivedLowerShriekUnbounded Λ ≅ etaleModuleDerivedExtensionByZeroUnbounded.{u, r} Λ f :=
  derivedLowerShriekUnboundedCompactificationIsoUniv.{u, r} f f.chosenCompactification
      (compactificationOfIsOpenImmersion f) Λ hΛ ≪≫
    Functor.isoWhiskerLeft (etaleModuleDerivedExtensionByZeroUnbounded.{u, r} Λ f)
      (etaleModuleDerivedDirectImageUnboundedIdIso.{u, r} Λ X) ≪≫ Functor.rightUnitor _

/-- XVIII.3.1.8 (iii), for a quasi-compact open immersion `f : U ⟶ X` into a quasi-compact
quasi-separated scheme and a constant torsion ring `Λ`: `Rf^! ≅ f^*` on `D(X_ét, Λ)`. SGA: `f` étale
and compactifiable, a sheaf of torsion rings on `X`. -/
noncomputable def etaleDerivedUpperShriekIsoOfIsOpenImmersion :
    f.etaleDerivedUpperShriek Λ hΛ ≅ etaleModuleDerivedInverseImageGeneral.{u, r} Λ f :=
  (f.etaleDerivedLowerShriekUpperShriekAdjunction Λ hΛ).rightAdjointUniq
    ((etaleModuleDerivedExtensionByZeroUnboundedAdj.{u, r} Λ f).ofNatIsoLeft
      (etaleDerivedLowerShriekIsoOfIsOpenImmersion f Λ hΛ).symm)

end SGA.SGA4.ExposeXVIII
