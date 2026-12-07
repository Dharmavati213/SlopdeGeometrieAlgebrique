/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.Unramified

/-!
# SGA 1, Exposé I, I.3.1 at a point: the diagonal near an unramified point

Proposition I.3.1 says that, for `f : X ⟶ Y` of finite type and `x ∈ X`, `f` is unramified at `x`
iff the diagonal `Δ_{X/Y}` is an open immersion in a neighbourhood of `x`. The file `Unramified`
has the global form. Here is the form at a point: the stalk map at `x` is formally unramified iff
there is an open neighbourhood `U` of `x` such that `U ⟶ X ⟶ X ×_Y X` is an open immersion
(`formallyUnramified_stalkMap_iff_exists_isOpenImmersion_ι_comp_diagonal`), equivalently such
that the diagonal of `U ⟶ Y` is an open immersion
(`formallyUnramified_stalkMap_iff_exists_isOpenImmersion_diagonal`).
-/

universe u

namespace SGA.SGA1.ExposeI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The stalk map of `U ⟶ X ⟶ Y` at a point of the open `U` is formally unramified iff the stalk
map of `f` is. -/
lemma formallyUnramified_stalkMap_ι_comp_iff (U : X.Opens) (y : U.toScheme) :
    ((U.ι ≫ f).stalkMap y).hom.FormallyUnramified ↔
      (f.stalkMap (U.ι y)).hom.FormallyUnramified := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _

/-- I.3.3: an open `U ⊆ X` lies in the unramified locus of `f` iff `U ⟶ Y` is unramified. -/
theorem le_unramifiedLocusOpens_iff [LocallyOfFiniteType f] (U : X.Opens) :
    U ≤ unramifiedLocusOpens f ↔ FormallyUnramified (U.ι ≫ f) := by
  refine ⟨fun h ↦ ?_, fun _ x hx ↦ ?_⟩
  · refine HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
      fun y ↦ (formallyUnramified_stalkMap_ι_comp_iff f U y).mpr (h y.2)
  · exact (formallyUnramified_stalkMap_ι_comp_iff f U ⟨x, hx⟩).mp
      (FormallyUnramified.stalkMap _ _)

/-- I.3.3: the restriction of `f` to its unramified locus is unramified. -/
instance formallyUnramified_unramifiedLocusOpens_ι_comp [LocallyOfFiniteType f] :
    FormallyUnramified ((unramifiedLocusOpens f).ι ≫ f) :=
  (le_unramifiedLocusOpens_iff f _).mp le_rfl

/-- For an open `U ⊆ X`, the composite `U ⟶ X ⟶ X ×_Y X` is an open immersion iff the diagonal
of `U ⟶ Y` is one: the two differ by the open immersion `U ×_Y U ⟶ X ×_Y X`. -/
lemma isOpenImmersion_ι_comp_diagonal_iff (U : X.Opens) :
    IsOpenImmersion (U.ι ≫ pullback.diagonal f) ↔
      IsOpenImmersion (pullback.diagonal (U.ι ≫ f)) := by
  let j : pullback (U.ι ≫ f) (U.ι ≫ f) ⟶ pullback f f :=
    pullback.map (U.ι ≫ f) (U.ι ≫ f) f f U.ι U.ι (𝟙 Y) (Category.comp_id _) (Category.comp_id _)
  have hj : IsOpenImmersion j :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) (inferInstanceAs (IsOpenImmersion U.ι))
      (inferInstanceAs (IsOpenImmersion U.ι)) rfl rfl
  have h : pullback.diagonal (U.ι ≫ f) ≫ j = U.ι ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp only [j, Category.assoc]
      rw [pullback.lift_fst, pullback.diagonal_fst_assoc, pullback.diagonal_fst, Category.comp_id]
    · simp only [j, Category.assoc]
      rw [pullback.lift_snd, pullback.diagonal_snd_assoc, pullback.diagonal_snd, Category.comp_id]
  rw [← h]
  exact ⟨fun _ ↦ IsOpenImmersion.of_comp _ j, fun _ ↦ inferInstance⟩

/-- I.3.1, (i) ⇔ (iii), at a point: for `f : X ⟶ Y` locally of finite type, `f` is unramified at
`x` (the stalk map at `x` is formally unramified) iff the diagonal `X ⟶ X ×_Y X` restricts to an
open immersion on an open neighbourhood of `x`. -/
theorem formallyUnramified_stalkMap_iff_exists_isOpenImmersion_ι_comp_diagonal
    [LocallyOfFiniteType f] (x : X) :
    (f.stalkMap x).hom.FormallyUnramified ↔
      ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ pullback.diagonal f) := by
  refine ⟨fun hx ↦ ⟨unramifiedLocusOpens f, hx, ?_⟩, fun ⟨U, hxU, hU⟩ ↦ ?_⟩
  · rw [isOpenImmersion_ι_comp_diagonal_iff]
    infer_instance
  · rw [isOpenImmersion_ι_comp_diagonal_iff] at hU
    exact (le_unramifiedLocusOpens_iff f U).mpr inferInstance hxU

/-- I.3.1, (i) ⇔ (iii), at a point, with the diagonal of the restriction: for `f : X ⟶ Y` locally
of finite type, `f` is unramified at `x` iff `x` has an open neighbourhood `U` such that the
diagonal of `U ⟶ Y` is an open immersion. -/
theorem formallyUnramified_stalkMap_iff_exists_isOpenImmersion_diagonal
    [LocallyOfFiniteType f] (x : X) :
    (f.stalkMap x).hom.FormallyUnramified ↔
      ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (pullback.diagonal (U.ι ≫ f)) := by
  simp_rw [formallyUnramified_stalkMap_iff_exists_isOpenImmersion_ι_comp_diagonal,
    isOpenImmersion_ι_comp_diagonal_iff]

end SGA.SGA1.ExposeI
