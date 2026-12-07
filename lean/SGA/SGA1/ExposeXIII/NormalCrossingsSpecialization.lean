/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FiniteEtaleSpecializesProper
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence
import SGA.SGA1.ExposeXIII.SpecializationProL

/-!
# SGA 1, Exposé XIII, 2.10: two cases where the hypothesis holds

XIII 2.10 defines the specialization map of `π₁^L` if the constant sheaves of `L`-groups are cohomologically proper in dimension `≤ 1`. The map exists because
`π₁^L(U_s) → π₁^L(U)` is an isomorphism over a strictly henselian local ring (`bijective_proLMap_of_isStrictlyHenselian`).

* `bijective_proLMap_of_isNormalCrossingsSupport`: this is so for the complement of a divisor with normal crossings in a proper scheme, if `L` is the set of the
  primes which are invertible on the base.
* `bijective_proLMap_of_charZero`: this is so for `X × Spec A`, if `X` is any connected, quasi-compact and quasi-separated scheme over an algebraically closed field of
  characteristic `0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {α : A ⟶ .of Ω₀} [IsLocalHom α.hom] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω]

/-- **XIII 2.10** for the complement of a divisor with normal crossings: let `A` be a strictly henselian local ring, `p : Z ⟶ Spec A` proper, `X` the complement of a
divisor with normal crossings relative to `A`, with `X ⟶ Z` quasi-compact, and `X_s` the fibre of `X` at a geometric point over the closed point. Suppose that `X` and
`X_s` are connected. If `L` is the set of the primes which are invertible in `A`, then `π₁^L(X_s) → π₁^L(X)` is an isomorphism. -/
theorem bijective_proLMap_of_isNormalCrossingsSupport {Z : Scheme.{u}} {p : Z ⟶ Spec A} [IsProper p] {Y : Set Z} {X : Z.Opens} [QuasiCompact X.ι]
    (hY : IsNormalCrossingsSupport p Y) (hX : (X : Set Z) = Yᶜ) {Xs : Scheme.{u}} {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω₀)}
    (hXs : IsPullback m fs (X.ι ≫ p) (Spec.map α)) [ConnectedSpace X] [ConnectedSpace Xs] (a : Spec (.of Ω) ⟶ Xs) :
    Function.Bijective (proLMap (primesInvertibleOn (Spec A)) (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a)) :=
  bijective_proLMap_of_isStrictlyHenselian hXs (fun C _ hC ↦ isCohomologicallyProperLEOneGroup_locConstGroup hY hX C hC) a

/-- **XIII 2.10** for `X × Spec A`, in characteristic `0`: let `X` be a connected, quasi-compact and quasi-separated scheme over an algebraically closed field `k` of
characteristic `0`, and `A` a strictly henselian local `k`-algebra. If `P = X × Spec A` and its geometric fibre `P_s` over the closed point are connected, then
`π₁^L(P_s) → π₁^L(P)` is an isomorphism, for every set of primes `L`. -/
theorem bijective_proLMap_of_charZero {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX]
    [QuasiSeparated sX] [ConnectedSpace X] (L : Set ℕ) {P Ps : Scheme.{u}} {c : P ⟶ X} {f : P ⟶ Spec A} {r : Spec A ⟶ Spec (.of k)} (hP : IsPullback c f sX r)
    {m : Ps ⟶ P} {fs : Ps ⟶ Spec (.of Ω₀)} (hPs : IsPullback m fs f (Spec.map α)) [ConnectedSpace P] [ConnectedSpace Ps] (a : Spec (.of Ω) ⟶ Ps) :
    Function.Bijective (proLMap L (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a)) := by
  have : QuasiCompact f := MorphismProperty.of_isPullback hP inferInstance
  have : QuasiSeparated f := MorphismProperty.of_isPullback hP inferInstance
  refine bijective_proLMap_of_isStrictlyHenselian hPs (fun C _ hC ↦ ?_) a
  have := hC.1
  exact isCohomologicallyProperLEOneGroup_of_finiteEtaleSpecializes _ ((finiteEtaleSpecializes_of_charZero sX).of_isPullback hP) C

end SGA.SGA1.ExposeXIII
