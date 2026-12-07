/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityFlatReduced
import SGA.Foundations.Etale.LocalAcyclicityMilnorOfBaseChange
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral
import SGA.SGA1.ExposeXIII.SpecializationSections

/-!
# SGA 1, Exposé XIII, 1.14 in degree `0` for proper morphisms (1.17)

Let `f : X ⟶ S` be proper, flat and of finite presentation, with geometrically reduced fibres. Then `f` satisfies the conditions of XIII
1.14 in degree `0` (XIII 1.4 and XIII 1.17). So a locally constant sheaf of sets on `X` has the same sections on all the geometric fibres
over a strictly local base (`restrictsBijectively_specialization_of_isProper`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- XIII 1.14 in degree `0`, for `f` proper, flat and of finite presentation, with geometrically reduced fibres: let `F` be a locally
constant sheaf of sets on `X`, `T = Spec A ⟶ S` with `A` strictly henselian, and `t : Spec K ⟶ T` with `K` separably closed. Then `F` has
the same sections on `X ×_S T` and on `X ×_S Spec K`. -/
theorem restrictsBijectively_specialization_of_isProper {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] [GeometricallyReduced f] {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : Scheme.IsLocallyConstantSheaf F) {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} {K : Type u} [Field K]
    [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A} {XA XK : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a)
    {m : XK ⟶ XA} {fK : XK ⟶ Spec (.of K)} (hK : IsPullback m fK fA t) : RestrictsBijectively m ((etalePullback gA).obj F) :=
  restrictsBijectively_specialization hF (isCohomologicallyProperLEZero_of_isProper f F)
    (f.isUniversallyZeroAcyclicBaseChange_of_flat_of_geometricallyReduced).isUniversallyLocallyZeroAcyclic hA hK

end SGA.SGA1.ExposeXIII
