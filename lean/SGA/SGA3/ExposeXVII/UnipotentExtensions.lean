/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.UnipotentSeries
import SGA.Foundations.GroupScheme.KernelScheme

/-!
# SGA 3, Exposé XVII, 2.2 (iv): extensions of groups with a unipotent series

* `HasUnipotentSeries.of_isKernel`: **2.2 (iv)**, over any base, for unipotent series
  (`HasUnipotentSeries`): if `N` is the kernel of `q : G ⟶ Q` and `N`, `Q` have unipotent series,
  so does `G`. No surjectivity of `q` is needed: the characters of the series of `Q`, composed with
  `q`, give the series of `G` down to `q⁻¹(1) = N`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj GroupScheme

namespace SGA.SGA3.ExposeXVII

variable {S : Scheme.{u}}

/-- **XVII 2.2 (iv)**, for unipotent series: let `i : N ⟶ G` be the kernel of `q : G ⟶ Q`. If `N`
and `Q` have unipotent series, so does `G`. The characters of a series of `Q`, pulled back along
`q`, cut out the preimages of the terms of the series; the last preimage is `N`. -/
theorem HasUnipotentSeries.of_isKernel {N G Q : Grp (Over S)} {i : N ⟶ G} {q : G ⟶ Q}
    (hi : IsKernel i q) (hN : HasUnipotentSeries N) (hQ : HasUnipotentSeries Q) :
    HasUnipotentSeries G := by
  induction hQ generalizing G with
  | trivial Q h =>
    have hmono := hi.mono_hom
    obtain ⟨j, hj⟩ := hi.exists_fac (𝟙 G.X) ((h G.X).elim _ _)
    have : IsIso i.hom.hom := ⟨⟨j, by rw [← cancel_mono i.hom.hom, Category.assoc, hj,
      Category.comp_id, Category.id_comp], hj⟩⟩
    let e : N.X ≅ G.X := asIso i.hom.hom
    have : IsMonHom e.hom := inferInstanceAs (IsMonHom i.hom.hom)
    have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget S).map e.inv))
    exact hN.subgroup G (Grp.homMk e.inv) (inferInstanceAs (IsClosedImmersion e.inv.left))
  | step Q K α n hn h hK ih =>
    let p₁ : pullback q n ⟶ G := pullback.fst q n
    let p₂ : pullback q n ⟶ K := pullback.snd q n
    have hpb : IsPullback p₁.hom.hom p₂.hom.hom q.hom.hom n.hom.hom :=
      (IsPullback.of_hasPullback q n).map (Grp.forget (Over S))
    have hpbS : IsPullback p₁.hom.hom.left p₂.hom.hom.left q.hom.hom.left n.hom.hom.left :=
      hpb.map (Over.forget S)
    have hp₁ : IsClosedImmersion p₁.hom.hom.left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpbS.flip hn
    -- `N` is the kernel of `G' ⟶ K`
    let c : N ⟶ K := Grp.homMk (toUnit N.X ≫ η[K.X])
    have hc : i ≫ q = c ≫ n := by
      refine Grp.hom_ext _ _ ?_
      change i.hom.hom ≫ q.hom.hom = (toUnit N.X ≫ η[K.X]) ≫ n.hom.hom
      rw [Category.assoc, IsMonHom.one_hom]
      exact hi.w
    let i' : N ⟶ pullback q n := pullback.lift i c hc
    have hi'₁ : i'.hom.hom ≫ p₁.hom.hom = i.hom.hom := congr($(pullback.lift_fst i c hc).hom.hom)
    have hi'₂ : i'.hom.hom ≫ p₂.hom.hom = toUnit N.X ≫ η[K.X] :=
      congr($(pullback.lift_snd i c hc).hom.hom)
    have : Mono i.hom.hom := hi.mono_hom
    have : Mono i'.hom.hom := mono_of_mono_fac hi'₁
    have hi' : IsKernel i' p₂ := by
      refine IsKernel.of_points (by rw [hi'₂, Hom.one_def]) fun T x hx ↦ ?_
      have h1 : (x ≫ p₁.hom.hom) ≫ q.hom.hom = 1 := by
        rw [Category.assoc, hpb.w, ← Category.assoc, hx, MonObj.one_comp]
      obtain ⟨y, hy⟩ := hi.exists_fac _ h1
      refine ⟨y, hpb.hom_ext ?_ ?_⟩
      · rw [Category.assoc, hi'₁, hy]
      · rw [Category.assoc, hi'₂, hx, ← Category.assoc, Hom.one_def,
          toUnit_unique (y ≫ toUnit N.X) (toUnit T)]
    -- the character pulled back along `q`
    have h' : ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), (α.comp q).app x = 0 ↔
        ∃ y : T ⟶ (pullback q n).X, y ≫ p₁.hom.hom = x := by
      intro T x
      refine (h (x ≫ q.hom.hom)).trans ⟨?_, ?_⟩
      · rintro ⟨w, hw⟩
        exact ⟨hpb.lift x w hw.symm, hpb.lift_fst _ _ _⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y ≫ p₂.hom.hom, by rw [Category.assoc, Category.assoc, hpb.w]⟩
    exact .step G (pullback q n) (α.comp q) p₁ hp₁ h' (ih hi')

end SGA.SGA3.ExposeXVII
