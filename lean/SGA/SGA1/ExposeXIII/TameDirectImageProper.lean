/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral
import SGA.SGA1.ExposeXIII.TameBaseChange

/-!
# SGA 1, Exposé XIII, 2.7 1) and 2.8 for sheaves of sets

Let `U` be the complement of a divisor with normal crossings in `X`, relative to `S`, and let `X ⟶ T` be a proper `S`-morphism.

* `isCohomologicallyProperLEZero_comp_of_isProper`: XIII 2.7 1) for sheaves of sets.
* `isCohomologicallyProperLEZero_restrict_of_isProper`: the case `T = S`, which is in XIII 2.8.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXIII

variable {X T S : Scheme.{u}} (g : X ⟶ T) [IsProper g] (sT : T ⟶ S) (Y : Set X) (U : X.Opens)

/-- XIII 2.7 1) for sheaves of sets: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`,
`U = X - Y`, `g : X ⟶ T` a proper `S`-morphism, and `F` a sheaf of sets on `U` which satisfies a) or b) of 2.4. Then `F` is
cohomologically proper for `U ⟶ X ⟶ T` relative to `S` in dimension `≤ 0`. SGA assumes that `X` and `T` are of finite
presentation over `S` and that `F` is constructible; this is not needed. -/
theorem isCohomologicallyProperLEZero_comp_of_isProper (hY : IsNormalCrossingsSupport (g ≫ sT) Y) (hU : (U : Set X) = Yᶜ)
    (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u))
    (hF : IsLocallyInverseImageFromBase (g ≫ sT) U F ∨
      (IsLocallyConstantConstructible F ∧ IsTamelyRamifiedSheaf (g ≫ sT) Y U F)) :
    IsCohomologicallyProperLEZero sT (U.ι ≫ g) F :=
  IsCohomologicallyProperLEZero.comp_isProper (tameBaseChangeStatement (g ≫ sT) Y U hY hU F hF)

/-- XIII 2.8, cohomological properness for sheaves of sets: let `f : X ⟶ S` be proper, `Y` the support of a divisor with normal
crossings relative to `S`, `U = X - Y`, and `F` a locally constant constructible sheaf of sets on `U`, tamely ramified along `Y`
relative to `S`. Then `F` is cohomologically proper for `U ⟶ S` in dimension `≤ 0`. (SGA also assumes `f` of finite
presentation. The other assertions of 2.8 are not here.) -/
theorem isCohomologicallyProperLEZero_restrict_of_isProper (f : X ⟶ S) [IsProper f] (hY : IsNormalCrossingsSupport f Y)
    (hU : (U : Set X) = Yᶜ) (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)) (hF : IsLocallyConstantConstructible F)
    (hFt : IsTamelyRamifiedSheaf f Y U F) : IsCohomologicallyProperLEZero (𝟙 S) (U.ι ≫ f) F := by
  have hf : f ≫ 𝟙 S = f := Category.comp_id f
  refine isCohomologicallyProperLEZero_comp_of_isProper f (𝟙 S) Y U ?_ hU F (Or.inr ⟨hF, ?_⟩)
  · rw [hf]; exact hY
  · rw [hf]; exact hFt

end SGA.SGA1.ExposeXIII
