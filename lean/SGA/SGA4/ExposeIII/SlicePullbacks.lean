/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.SlicesOfPresheaves
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# SGA 4, Exposé III, 5.1: `j_{X!}` commutes with fibre products

For a presheaf `X` on `C`, the functor `j_{X!}` from presheaves on `C/X` to presheaves on `C` is the
equivalence `e_X` followed by the functor that forgets the arrow to `X` (I 5.11, `lanProjIso`). The
forgetful functor `Ĉ/X ⥤ Ĉ` preserves connected limits, so `j_{X!}` commutes with fibre products
(`preservesPullbacks_sliceLowerShriek`, and for the left Kan extension itself, small `C`,
`preservesPullbacks_lan_proj`), and transforms monomorphisms into monomorphisms. The correspondence
of sieves that SGA deduces from it is `sieveEquiv` (`LargeSites`).
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section

variable {C : Type u} [Category.{v} C] (X : Cᵒᵖ ⥤ Type v)

/-- **III 5.1** (from I 5.11): `j_{X!}` commutes with fibre products. -/
instance preservesPullbacks_sliceLowerShriek :
    PreservesLimitsOfShape WalkingCospan (sliceLowerShriek X) := by
  have : PreservesLimitsOfShape WalkingCospan (Over.forget X) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (CostructuredArrow.proj (𝟭 (Cᵒᵖ ⥤ Type v)) X))
  exact comp_preservesLimitsOfShape _ _

/-- **III 5.1**: `j_{X!}` transforms monomorphisms into monomorphisms. -/
instance preservesMonomorphisms_sliceLowerShriek : (sliceLowerShriek X).PreservesMonomorphisms :=
  preservesMonomorphisms_of_preservesLimitsOfShape _

end

section

variable {C : Type w} [SmallCategory C] (X : Cᵒᵖ ⥤ Type w)

/-- **III 5.1**, for `j_{X!}` the left Kan extension along `j_X`, `C` small: it commutes with fibre
products. -/
instance preservesPullbacks_lan_proj :
    PreservesLimitsOfShape WalkingCospan
      ((CostructuredArrow.proj yoneda X).op.lan :
        ((CostructuredArrow yoneda X)ᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w)) :=
  preservesLimitsOfShape_of_natIso (lanProjIso X).symm

end

end SGA.SGA4.ExposeI
