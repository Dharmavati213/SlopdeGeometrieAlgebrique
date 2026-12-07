/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import SGA.SGA1.ExposeVIII.FlatModuleDescent

/-!
# SGA 1, Exposé IV, the remark after 6.6: such a morphism is universally open

IV.6.6 says: let `f : X ⟶ Y` be a morphism of finite type, with `Y` locally noetherian. Suppose that
there is a coherent sheaf `F` on `X`, with support `X`, which is flat over `Y`. Then `f` is open. SGA adds that
`f` is even universally open (`universallyOpen_of_flatAt`).

The file is in Exposé VIII, because it uses VIII.4.10: generizations lift along every base change of
`f`.
-/

universe u

open CategoryTheory CategoryTheory.MorphismProperty AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism locally of finite presentation, with a flat module of finite type and full support, is
universally open. -/
theorem HasFullFlatModule.universallyOpen [LocallyOfFinitePresentation f]
    (h : HasFullFlatModule f) : UniversallyOpen f := by
  refine ⟨fun X' Y' a b f' sq ↦ ?_⟩
  have : LocallyOfFinitePresentation f' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq.flip inferInstance
  exact AlgebraicGeometry.isOpenMap_of_generalizingMap f' (h.universally_generalizingMap _ _ _ sq)

/-- IV.6.6, the remark after it: let `f : X ⟶ Y` be locally of finite type, with `Y` locally
noetherian, and let `F` be a coherent sheaf on `X`, with support `X`, which is flat over `Y`. Then `f`
is universally open. -/
theorem universallyOpen_of_flatAt [IsLocallyNoetherian Y] [LocallyOfFiniteType f] (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (hsupp : ∀ x : X, Nontrivial (F.presheaf.stalk x))
    (hflat : ∀ x : X, F.FlatAt f x) : UniversallyOpen f :=
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  HasFullFlatModule.universallyOpen f ⟨F, inferInstance, inferInstance, hflat, hsupp⟩

end SGA.SGA1.ExposeVIII
