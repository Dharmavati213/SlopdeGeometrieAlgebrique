/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# SGA 4, Exposé II, 4.1.1: a sheaf is a colimit of sheaves of objects

Let `F` be a sheaf of sets on a site `C`. For `X` in `C`, let `aX` be the sheaf associated with the
presheaf of `X`. Then `F` is the colimit of the `aX`, over all pairs of an object `X` and a section
of `F` on `X`: `nonempty_isColimit_sheafOfObjects`.
-/

universe v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J (Type v)] (F : Sheaf J (Type v))

/-- The maps `aX → F` given by the sections of `F`. -/
noncomputable def sheafOfObjectsCocone :
    Cocone ((CostructuredArrow.proj yoneda F.obj ⋙ yoneda) ⋙ presheafToSheaf J (Type v)) :=
  ((presheafToSheaf J (Type v)).mapCocone (Presheaf.tautologicalCocone F.obj)).extend
    ((sheafificationAdjunction J (Type v)).counit.app F)

/-- II.4.1.1: `F` is the colimit of the sheaves `aX`, over the category of pairs of an object `X`
and a section of `F` on `X`. -/
theorem nonempty_isColimit_sheafOfObjects : Nonempty (IsColimit (sheafOfObjectsCocone J F)) := by
  have h := isColimitOfPreserves (presheafToSheaf J (Type v))
    (Presheaf.isColimitTautologicalCocone F.obj)
  have hF : IsIso ((sheafificationAdjunction J (Type v)).counit.app F) := inferInstance
  let e : (presheafToSheaf J (Type v)).obj F.obj ≅ F :=
    @asIso _ _ _ _ ((sheafificationAdjunction J (Type v)).counit.app F) hF
  exact ⟨IsColimit.ofIsoColimit h (Cocone.ext e fun j => rfl)⟩

end SGA.SGA4.ExposeII
