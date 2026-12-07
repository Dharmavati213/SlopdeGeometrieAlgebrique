/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AffineLineScalarExtension

/-!
# SGA 1, IX.6.3: the fundamental group depends on the algebraically closed base field

Remark IX.6.3: in IX.6.1 one cannot replace the algebraic closure `k̄` by an arbitrary
algebraically closed extension of `k`, even if `k` is algebraically closed: the fundamental group
of a connected algebraic scheme over an algebraically closed field can change when the field is
replaced by an algebraically closed extension. SGA's example is the affine line in characteristic
`p > 0`. (For a proper scheme the fundamental group does not change, X.1.8.)

The example is proved in `SGA.SGA1.ExposeXIII.AffineLineScalarExtension`, where SGA comes back to
it (XIII.2.13), from [Stacks, Tag 0A47] in the Stacks Project in Lean. This file records it under
its number in Exposé IX.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace SGA.SGA1.ExposeIX

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsAlgClosed k] [IsAlgClosed k']

/-- IX.6.3 (remark; [Stacks, Tag 0A47]): let `k ⊆ k'` be an extension of algebraically closed
fields of characteristic `p > 0` with `k' ≠ k`. Then for every geometric point `t` of
`𝔸¹_{k'} = 𝔸¹_k ×_k k'`, the homomorphism `π₁(𝔸¹_{k'}, t) → π₁(𝔸¹_k, t)` is not bijective: the
fundamental group of the affine line changes with the algebraically closed base field. -/
theorem not_bijective_etaleFundamentalGroup_map_affineLine {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : ¬ Function.Surjective (algebraMap k k')) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :
    ¬ Function.Bijective
      (ExposeV.etaleFundamentalGroup.map Ω (ExposeXIII.affineLineScalarExtensionFst k k') t) :=
  ExposeXIII.not_bijective_etaleFundamentalGroup_map_affineLine k k' hk Ω t

/-- IX.6.3 (remark), complement: the homomorphism `π₁(𝔸¹_{k'}, t) → π₁(𝔸¹_k, t)` of
`not_bijective_etaleFundamentalGroup_map_affineLine` is surjective (IX.5.6), so it is its
injectivity which fails. -/
theorem not_injective_etaleFundamentalGroup_map_affineLine {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : ¬ Function.Surjective (algebraMap k k')) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :
    ¬ Function.Injective
      (ExposeV.etaleFundamentalGroup.map Ω (ExposeXIII.affineLineScalarExtensionFst k k') t) :=
  fun h ↦ not_bijective_etaleFundamentalGroup_map_affineLine k k' hk Ω t
    ⟨h, ExposeXIII.surjective_etaleFundamentalGroup_map_affineLine k k' Ω t⟩

end SGA.SGA1.ExposeIX
