/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Monomorphisms
import SGA.SGA3.ExposeIX.FreeQuotients

/-!
# SGA 3, Exposé IX, 6.6.1: closed immersions near a point

* `exists_opens_isClosedImmersion`: **6.6.1**, in 6.6 (`exists_opens_monoOver`), if `G` is affine
  over `S`, the homomorphism `u` is a closed immersion over a neighbourhood of `s`, by 2.5
  (`exists_quotient_of_mono_affine`).

Missing: the case "`G` of finite presentation" (2.6).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {H G : Grp (Over S)} {u : H ⟶ G}

/-- **IX.6.6.1**: in 6.6, if `G` is affine over `S`, then over a neighbourhood `U` of `s` the
homomorphism `H|U ⟶ G|U` is a closed immersion (6.6 and 2.5). -/
theorem exists_opens_isClosedImmersion (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    [IsAffineHom G.X.hom] (s : S) (h : MonoOver u (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧
      IsClosedImmersion ((GroupScheme.baseChange U.ι).map u).hom.hom.left := by
  obtain ⟨U, hs, hU⟩ := exists_opens_monoOver hH s h
  have := (monoOver_iff_mono U.ι).mp hU
  have : IsAffineHom ((GroupScheme.baseChange U.ι).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom U.ι) inferInstance
  exact ⟨U, hs, (exists_quotient_of_mono_affine (hH.baseChange U.ι)
    ((GroupScheme.baseChange U.ι).map u)).1⟩

end SGA.SGA3.ExposeIX
