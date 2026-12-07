/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtColimitGlobal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite

/-!
# SGA 2, II.6 a): `ℋⁱ_Y(G)` is the limit of the `ℰxtⁱ(𝒪_X/Jⁿ, G)`

Let `X` be a locally noetherian scheme, `J` a coherent ideal, `Y` its closed set and `G` a quasi-coherent module. The map
`φ : lim ℰxtⁱ(𝒪_X/Jⁿ, G) → ℋⁱ_Y(G)` is an isomorphism. This is VI.2.3 a) for `F = 𝒪_X`, because `ℋom(𝒪_X, G) = G`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Algebraization (adicQuotientSystem)

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (J : X.IdealSheafData)

/-- `Γ_Z ℋom(𝒪_X, -) ≅ Γ_Z`. -/
def schemeClosedHomUnitIso (Z : Closeds X) :
    schemeClosedHomFunctor (SheafOfModules.unit X.ringCatSheaf : X.Modules) Z ≅ schemeGammaZFunctor Z :=
  Functor.isoWhiskerRight schemeHomUnitIso (schemeGammaZFunctor Z) ≪≫ Functor.leftUnitor _

/-- `ℰxtⁱ_Z(𝒪_X, G) ≅ ℋⁱ_Z(G)`. -/
def schemeClosedExtUnitIso (Z : Closeds X) (i : ℕ) :
    schemeClosedExt (SheafOfModules.unit X.ringCatSheaf : X.Modules) Z i ≅ schemeLocalCohomology Z i :=
  ExposeI.rightDerivedFunctorIso (schemeClosedHomUnitIso Z) i

instance isFinitePresentation_unit_modules :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsFinitePresentation :=
  Stacks.SheafOfModules.Site.unit_isFinitePresentation

/-- II.6, the map `φ` of SGA: the maps `ℰxtⁱ(𝒪_X/Jⁿ, G) → ℋⁱ_Y(G)`, for all `n` together. They are the derived maps of
`ℋom(𝒪_X/Jⁿ, -) → Γ_Y`, which sends a map to its value at `1`. -/
def localCohomologyCocone (i : ℕ) (G : X.Modules) :
    Cocone (derivedSystem (schemeHomFunctorSystem
      (adicQuotientSystem J (SheafOfModules.unit X.ringCatSheaf : X.Modules))) i G) :=
  (schemeClosedExtCocone J (SheafOfModules.unit X.ringCatSheaf : X.Modules) i G).extend
    ((schemeClosedExtUnitIso J.support i).hom.app G)

/-- The vertex of `localCohomologyCocone` is `ℋⁱ_Y(G)`. -/
theorem localCohomologyCocone_pt (i : ℕ) (G : X.Modules) :
    (localCohomologyCocone J i G).pt = (schemeLocalCohomology J.support i).obj G :=
  rfl

/-- **II.6 a)**: let `X` be a locally noetherian scheme, `J` a coherent ideal, `Y` its closed set and `G` quasi-coherent.
The map `φ : lim ℰxtⁱ(𝒪_X/Jⁿ, G) → ℋⁱ_Y(G)` is an isomorphism. SGA's system starts with `𝒪_X/J`; here it starts with
`𝒪_X/J⁰ = 0`. -/
theorem nonempty_isColimit_localCohomologyCocone [IsLocallyNoetherian X] (i : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] : Nonempty (IsColimit (localCohomologyCocone J i G)) := by
  obtain ⟨h⟩ := nonempty_isColimit_schemeClosedExtCocone J
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) i G
  let c := schemeClosedExtCocone J (SheafOfModules.unit X.ringCatSheaf : X.Modules) i G
  let f : c.pt ⟶ (schemeLocalCohomology J.support i).obj G := (schemeClosedExtUnitIso J.support i).hom.app G
  have hf : IsIso f := inferInstanceAs (IsIso ((schemeClosedExtUnitIso J.support i).hom.app G))
  exact ⟨IsColimit.extendIso f h⟩

end SGA.SGA2.ExposeVI
