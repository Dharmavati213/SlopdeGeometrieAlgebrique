/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableExact

/-!
# SGA 3, Exposé VIII, 2.1 a) and §3: exactness properties of the functor `D_S`

2.1 b)–e), 3.1 (ii), the converse of 3.2 a), 3.3 and 3.5 are in `DiagonalizableGroups`, with 3.4 in
local form.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}} {M M' M'' : Type u} [CommGroup M] [CommGroup M'] [CommGroup M'']

/-- VIII.2.1 a): `D_S(M)` is flat over `S`. -/
theorem flat_diagonalizable : Flat (diagonalizableGroup S M).hom := inferInstance

/-- VIII.2.1 a): `D_S(M)` is surjective over `S`. -/
theorem surjective_diagonalizable : Surjective (diagonalizableGroup S M).hom := inferInstance

/-- VIII.2.1 a): `D_S(M)` is affine over `S`. -/
theorem isAffineHom_diagonalizable : IsAffineHom (diagonalizableGroup S M).hom := inferInstance

/-- VIII.3.1 (i): if `v : M → M''` is surjective, `D_S(M'')(T) → D_S(M)(T)` is injective for
every `T`. -/
theorem injective_points {v : M →* M''} (hv : Function.Surjective v) (T : (Over S)ᵒᵖ) :
    Function.Injective ((characterFunctorMap (S := S) v).app T).hom :=
  characterFunctorMap_injective hv T

/-- VIII.3.1 (i): if `M' → M → M'' → 0` is exact, `D_S(M'')` is the kernel of
`D_S(M) ⟶ D_S(M')`. -/
theorem mem_ker_iff {u : M' →* M} {v : M →* M''} (hv : Function.Surjective v)
    (huv : v.ker = u.range) (T : (Over S)ᵒᵖ) (χ : (characterFunctor S M).obj T) :
    χ ∈ (SubgroupFunctor.ker (characterFunctorMap (S := S) u)).obj T ↔
      ∃ ψ : M'' →* Γ(T.unop.left, ⊤)ˣ, ψ.comp v = (show M →* Γ(T.unop.left, ⊤)ˣ from χ) :=
  mem_range_characterFunctorMap_iff hv huv T χ

/-- VIII.3.1 (i): the morphism `D_S(M) ⟶ D_S(M')` is always affine, so quasi-compact. -/
theorem isAffineHom_map (u : M' →* M) : IsAffineHom (diagonalizableMap S u).left := inferInstance

/-- VIII.3.1 (i) and VIII.3.2 a), "only if": if `u : M' → M` is injective, `D_S(u)` is flat. -/
theorem flat_map {u : M' →* M} (hu : Function.Injective u) : Flat (diagonalizableMap S u).left :=
  flat_diagonalizableMap S hu

/-- VIII.3.1 (i) and VIII.3.2 a), "only if": if `u : M' → M` is injective, `D_S(u)` is
surjective. -/
theorem surjective_map {u : M' →* M} (hu : Function.Injective u) :
    Surjective (diagonalizableMap S u).left :=
  surjective_diagonalizableMap S hu

/-- VIII.3.2 b), "only if": if `u` is surjective, `D_S(u)` is a closed immersion. -/
theorem isClosedImmersion_map {u : M' →* M} (hu : Function.Surjective u) :
    IsClosedImmersion (diagonalizableMap S u).left :=
  isClosedImmersion_diagonalizableMap S hu

/-- VIII.3.2 b), "if": if `S` is not empty and `D_S(u)` is a monomorphism (here: injective on the
points with values in every `S`-scheme), then `u` is surjective. -/
theorem surjective_of_mono [Nonempty S] {u : M' →* M}
    (h : ∀ T : (Over S)ᵒᵖ, Function.Injective ((characterFunctorMap (S := S) u).app T).hom) :
    Function.Surjective u :=
  surjective_of_injective_characterFunctorMap h

end SGA.SGA3.ExposeVIII
