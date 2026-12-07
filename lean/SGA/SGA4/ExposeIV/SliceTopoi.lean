/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Comma.Over.Pullback
import SGA.SGA4.ExposeIV.EpimorphicFamilies

/-!
# SGA 4 IV 5.3, 5.5, 5.6: slices of slices

Let `E` be a category with finite limits, for example a topos, and `X` an object. The functor `j_!`
from `E/X` to `E` forgets the map to `X`. For a map `f : X → Y`, the functor `f_!` from `E/X` to
`E/Y`
composes with `f`, and `f^*` is base change along `f`.

* `preservesFiniteLimits_forget_iff`: 5.3, `j_!` is left exact only if `X` is a final object, and
then
  it is an equivalence.
* `sliceOfSlice`: 5.5.1.
* `sliceAdjunction`: 5.5.3, `f_!` is left adjoint to `f^*`.
* `composeShriekIso`, `composePullbackIso`: 5.6.

Not here: the right adjoint `f_*` of `f^*` (5.5.3). For `Y` the final object it is in 5.2.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

variable {E : Type u} [Category.{v} E]

/-- IV.5.3: `j_!` keeps fibre products. -/
theorem preservesPullbacks_forget [HasPullbacks E] (X : E) :
    PreservesLimitsOfShape WalkingCospan (Over.forget X) :=
  inferInstance

/-- IV.5.3: `j_!` keeps monomorphisms. -/
theorem mono_left_of_mono [HasPullbacks E] {X : E} {A B : Over X} (f : A ⟶ B) [Mono f] :
    Mono f.left :=
  inferInstanceAs (Mono ((Over.forget X).map f))

/-- IV.5.3: if `X` is a final object, then `j_!` is an equivalence. -/
theorem isEquivalence_forget {X : E} (hX : IsTerminal X) : (Over.forget X).IsEquivalence where
  faithful := inferInstance
  full := ⟨fun {_ _} g ↦ ⟨Over.homMk g (hX.hom_ext _ _), rfl⟩⟩
  essSurj := ⟨fun Z ↦ ⟨Over.mk (hX.from Z), ⟨Iso.refl Z⟩⟩⟩

/-- IV.5.3: `j_!` is left exact if and only if `X` is a final object. -/
theorem preservesFiniteLimits_forget_iff (X : E) :
    PreservesFiniteLimits (Over.forget X) ↔ Nonempty (IsTerminal X) := by
  constructor
  · intro h
    have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Over.forget X) := inferInstance
    exact ⟨IsTerminal.isTerminalObj (Over.forget X) _ Over.mkIdTerminal⟩
  · rintro ⟨hX⟩
    have := isEquivalence_forget hX
    infer_instance

variable {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- IV.5.5.1: the slice of `E/Y` at `(X, f)` is `E/X`. -/
def sliceOfSlice : Over (Over.mk f) ≌ Over X := Over.iteratedSliceEquiv (Over.mk f)

/-- IV.5.5.3: `f_!`, composition with `f`, is left adjoint to `f^*`, base change along `f`. -/
noncomputable def sliceAdjunction [HasPullbacks E] : Over.map f ⊣ Over.pullback f :=
  Over.mapPullbackAdj f

/-- IV.5.6: `(g f)_! = g_! f_!`. -/
def composeShriekIso : Over.map (f ≫ g) ≅ Over.map f ⋙ Over.map g := Over.mapComp f g

/-- IV.5.6: `(g f)^* = f^* g^*`. -/
noncomputable def composePullbackIso [HasPullbacks E] :
    Over.pullback (f ≫ g) ≅ Over.pullback g ⋙ Over.pullback f := Over.pullbackComp f g

end SGA.SGA4.ExposeIV
