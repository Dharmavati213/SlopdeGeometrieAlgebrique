/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.ChowQcqs.Basic

/-!
# SGA 4, Exposé XVII, 7.0.6, and Exposé XII, 7.1: Chow's lemma

Let `S` be quasi-compact and quasi-separated and let `f : X → S` be separated of finite type. There is
a proper surjective map `p : X' → X` such that `X'` is a subscheme of a projective space over `S`. If
`X` has finitely many irreducible components, `p` can be chosen so that it is an isomorphism over a
dense open subset.
-/

universe u

open AlgebraicGeometry

namespace SGA.SGA4.ExposeXVII

variable {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f]
  [LocallyOfFiniteType f] [QuasiCompact f]

/-- XVII.7.0.6, (i) and (iii) (Stacks 0202): there is a proper surjective `p : X' → X` such that `X'`
is a subscheme of some projective space over `S`. -/
theorem chowLemma : HasChowModification f :=
  hasChowModification_of_compactSpace_quasiSeparatedSpace f

/-- XVII.7.0.6 and XII.7.1 (Stacks 0203), if `X` has finitely many irreducible components: there are a
proper surjective `p : X' → X`, where `X'` is a subscheme of a projective space over `S`, and a dense
open subset `U` of `X` such that `p` is an isomorphism over `U`. SGA does not ask that the components
be finite in number. (In XII.7.1 the open set is only said to be nonempty, for `X` nonempty.) -/
theorem chowLemma_denseOpen (hX : (irreducibleComponents X).Finite) : HasDenseChowModification f :=
  hasDenseChowModification_of_finite_irreducibleComponents f hX

end SGA.SGA4.ExposeXVII
