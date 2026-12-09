/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import SGA.Foundations.GroupScheme.Quotient
import SGA.SGA1.ExposeVIII.MorphismDescent

/-!
# SGA 3, Exposé VI_A, 2.5.2: homomorphisms of group schemes over a field

Let `u : G ⟶ H` be a quasi-compact homomorphism of group schemes locally of finite type over a
field.

* If `u` is locally quasi-finite, it is finite.
* 2.5.2 (c): if `u` is a monomorphism, it is a closed immersion. (SGA states this over an artinian
  local ring.) This is also VI_B 1.4.2 over a field.

That the image is closed in general is `AlgebraicGeometry.GroupScheme.isClosed_range`
(`Foundations/GroupScheme/ImageOverField`), and over an artinian base VI_B's
`isClosed_range_of_isArtinianRing`. Missing: the rest of 2.5.2 (a) (the components of `u(G)`);
2.5.2 (b).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

/-- Over a field, a quasi-compact and locally quasi-finite homomorphism of group schemes locally of
finite type is finite. -/
theorem isFinite_of_locallyQuasiFinite [QuasiCompact u.left] [LocallyQuasiFinite u.left] :
    IsFinite u.left := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hsq := isPullback_pullback_map_left f u
  let v : (Over.pullback f).obj G ⟶ (Over.pullback f).obj H := (Over.pullback f).map u
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have hH : LocallyOfFiniteType ((Over.pullback f).obj H).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom f))
  have hqc : QuasiCompact v.left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq ‹_›
  have hqf : LocallyQuasiFinite v.left :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hsq ‹_›
  let _ : GrpObj ((Over.pullback f).obj G) := GroupScheme.grpObjPullbackObj f G
  let _ : GrpObj ((Over.pullback f).obj H) := GroupScheme.grpObjPullbackObj f H
  have hvm : IsMonHom v := GroupScheme.isMonHom_pullback_map f u
  have hv : IsFinite v.left :=
    GroupScheme.isFinite_of_finite_fibres v fun h ↦ v.left.finite_preimage_singleton h
  refine MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip
    ⟨⟨?_, ?_⟩, ?_⟩ hv
  · exact inferInstanceAs (Surjective (pullback.fst H.hom f))
  · exact inferInstanceAs (Flat (pullback.fst H.hom f))
  · exact inferInstanceAs (QuasiCompact (pullback.fst H.hom f))

/-- VI_A 2.5.2 (a), over a field, for `u` locally quasi-finite: the image of `u` is closed. -/
theorem isClosed_range_of_locallyQuasiFinite [QuasiCompact u.left] [LocallyQuasiFinite u.left] :
    IsClosed (Set.range u.left) := by
  have := isFinite_of_locallyQuasiFinite u
  exact u.left.isClosedMap.isClosed_range

/-- VI_A 2.5.2 (c) and VI_B 1.4.2, over a field: a quasi-compact monomorphism of group schemes
locally of finite type is a closed immersion. -/
theorem isClosedImmersion_of_mono [QuasiCompact u.left] [Mono u] : IsClosedImmersion u.left := by
  have hmono : Mono u.left := inferInstance
  have hlft : LocallyOfFiniteType u.left := by
    have : LocallyOfFiniteType (u.left ≫ H.hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp u.left H.hom
  have hqf : LocallyQuasiFinite u.left := inferInstance
  have := isFinite_of_locallyQuasiFinite u
  exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨this, hmono⟩

end SGA.SGA3.ExposeVIA
