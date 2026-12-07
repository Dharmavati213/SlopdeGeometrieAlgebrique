/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Cover.Directed
import StacksFrontier.AlgebraicGeometry.Pushout.SchemePushout

/-!
# Pushout squares of schemes can be checked over affine opens

* `AlgebraicGeometry.isPushout_of_isAffine`: a commutative square of affine schemes is a pushout
  square in the category of all schemes if its functions form a pullback square of rings and one of
  the two maps of rings is surjective (this is Stacks 0ET0).
* `AlgebraicGeometry.AffineLocal.hom_ext`, `AlgebraicGeometry.AffineLocal.exists_glue`: maps out
  of a scheme `Y` over `T` can be glued from maps out of its parts over the affine opens of `T`.
  No condition on overlaps is needed, only one for `U ≤ V`.
* `AlgebraicGeometry.AffineLocal.exists_desc`: a square of schemes over `T` has the property of a
  pushout square if it has it over every affine open of `T`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A commutative square of affine schemes is a pushout square in the category of all schemes if its
functions form a pullback square of rings and `i₁` is surjective on functions. -/
lemma isPushout_of_isAffine {Y₀ Y₁ Y₂ Y : Scheme.{u}} [IsAffine Y₀] [IsAffine Y₁] [IsAffine Y₂]
    [IsAffine Y] {i₁ : Y₀ ⟶ Y₁} {i₂ : Y₀ ⟶ Y₂} {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y}
    (w : i₁ ≫ j₁ = i₂ ≫ j₂)
    (hinj : ∀ a b : Γ(Y, ⊤), j₁.appTop a = j₁.appTop b → j₂.appTop a = j₂.appTop b → a = b)
    (hex : ∀ (a : Γ(Y₁, ⊤)) (b : Γ(Y₂, ⊤)), i₁.appTop a = i₂.appTop b →
      ∃ c : Γ(Y, ⊤), j₁.appTop c = a ∧ j₂.appTop c = b)
    (hsurj : Function.Surjective i₁.appTop) : IsPushout i₁ i₂ j₁ j₂ := by
  have hw : j₂.appTop ≫ i₂.appTop = j₁.appTop ≫ i₁.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, w]
  have h : IsPullback j₂.appTop j₁.appTop i₂.appTop i₁.appTop := by
    refine IsPullback.of_map (forget CommRingCat) hw ?_
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, hw]
    · intro a b hab
      exact hinj a b hab.2 hab.1
    · intro a b hab
      obtain ⟨c, hc⟩ := hex b a hab.symm
      exact ⟨c, hc.2, hc.1⟩
  have key := Stacks.Pushout.isPushout_spec_map_of_isPullback_of_surjective i₁.appTop i₂.appTop
    j₂.appTop j₁.appTop h hsurj
  exact key.of_iso Y₀.isoSpec.symm Y₁.isoSpec.symm Y₂.isoSpec.symm Y.isoSpec.symm
    (by simp [Scheme.isoSpec_inv_naturality]) (by simp [Scheme.isoSpec_inv_naturality])
    (by simp [Scheme.isoSpec_inv_naturality]) (by simp [Scheme.isoSpec_inv_naturality])

namespace AffineLocal

variable {T Y X : Scheme.{u}} (p : Y ⟶ T) {Z : T.affineOpens → Scheme.{u}}
  {a : ∀ U, Z U ⟶ Y} {b : ∀ U, Z U ⟶ U.1} (h : ∀ U, IsPullback (a U) (b U) p U.1.ι)

include h

lemma mono_a (U : T.affineOpens) : Mono (a U) :=
  (MorphismProperty.monomorphisms Scheme.{u}).of_isPullback (h U).flip
    (inferInstanceAs (Mono U.1.ι))

/-- The part of the cover over the affine open `U`. -/
lemma cover_f (U : T.affineOpens) :
    (T.directedAffineCover.pullback₁ p).f U = (h U).isoPullback.inv ≫ a U :=
  ((h U).isoPullback_inv_fst).symm

/-- Two maps that agree over every affine open of `T` are equal. -/
lemma hom_ext {f g : Y ⟶ X} (hfg : ∀ U, a U ≫ f = a U ≫ g) : f = g := by
  refine Scheme.Cover.hom_ext (T.directedAffineCover.pullback₁ p) _ _ fun U ↦ ?_
  have e := cover_f p h U
  exact (congrArg (· ≫ f) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (hfg U)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) e).symm)))

/-- Maps over the affine opens of `T` that agree for `U ≤ V` glue. -/
lemma exists_glue (g : ∀ U, Z U ⟶ X)
    (hg : ∀ (U V : T.affineOpens) (_ : U ≤ V) (k : Z U ⟶ Z V), k ≫ a V = a U → k ≫ g V = g U) :
    ∃ f : Y ⟶ X, ∀ U, a U ≫ f = g U := by
  have hc {U V : (T.directedAffineCover.pullback₁ p).I₀} (hUV : U ⟶ V) :
      Scheme.Cover.trans (T.directedAffineCover.pullback₁ p) hUV ≫ (h V).isoPullback.inv ≫ g V =
        (h U).isoPullback.inv ≫ g U := by
    have hk := hg U V (leOfHom (X := T.affineOpens) hUV) ((h U).isoPullback.hom ≫
      Scheme.Cover.trans (T.directedAffineCover.pullback₁ p) hUV ≫ (h V).isoPullback.inv) (by
        have h₁ := Scheme.Cover.trans_map (T.directedAffineCover.pullback₁ p) hUV
        rw [cover_f p h U, cover_f p h V] at h₁
        exact (Category.assoc _ _ _).trans ((congrArg ((h U).isoPullback.hom ≫ ·)
          ((Category.assoc _ _ _).trans h₁)).trans (Iso.hom_inv_id_assoc _ _)))
    refine (Iso.eq_inv_comp _).mpr (Eq.trans ?_ hk)
    exact ((Category.assoc _ _ _).trans
      (congrArg ((h U).isoPullback.hom ≫ ·) (Category.assoc _ _ _))).symm
  refine ⟨Scheme.OpenCover.glueMorphismsOfLocallyDirected (T.directedAffineCover.pullback₁ p)
    (fun U ↦ (h U).isoPullback.inv ≫ g U) hc, fun U ↦ ?_⟩
  have := Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
    (T.directedAffineCover.pullback₁ p) (fun U ↦ (h U).isoPullback.inv ≫ g U) hc U
  rw [cover_f p h U] at this
  exact (cancel_epi (h U).isoPullback.inv).mp ((Category.assoc _ _ _).symm.trans this)

omit h in
/-- A square of schemes over `T` has the existence property of a pushout square if it has the
pushout property over every affine open of `T`. -/
lemma exists_desc {Y₀ Y₁ Y₂ : Scheme.{u}} {i₁ : Y₀ ⟶ Y₁} {i₂ : Y₀ ⟶ Y₂} {j₁ : Y₁ ⟶ Y}
    {j₂ : Y₂ ⟶ Y} {Z₀ Z₁ Z₂ : T.affineOpens → Scheme.{u}} {i₁' : ∀ U, Z₀ U ⟶ Z₁ U}
    {i₂' : ∀ U, Z₀ U ⟶ Z₂ U} {j₁' : ∀ U, Z₁ U ⟶ Z U} {j₂' : ∀ U, Z₂ U ⟶ Z U}
    {a₀ : ∀ U, Z₀ U ⟶ Y₀} {a₁ : ∀ U, Z₁ U ⟶ Y₁} {a₂ : ∀ U, Z₂ U ⟶ Y₂}
    {b₁ : ∀ U, Z₁ U ⟶ U.1} {b₂ : ∀ U, Z₂ U ⟶ U.1}
    (h : ∀ U, IsPullback (a U) (b U) p U.1.ι)
    (h₁ : ∀ U, IsPullback (a₁ U) (b₁ U) (j₁ ≫ p) U.1.ι)
    (h₂ : ∀ U, IsPullback (a₂ U) (b₂ U) (j₂ ≫ p) U.1.ι)
    (hi₁ : ∀ U, i₁' U ≫ a₁ U = a₀ U ≫ i₁) (hi₂ : ∀ U, i₂' U ≫ a₂ U = a₀ U ≫ i₂)
    (hj₁ : ∀ U, j₁' U ≫ a U = a₁ U ≫ j₁) (hj₂ : ∀ U, j₂' U ≫ a U = a₂ U ≫ j₂)
    (hP : ∀ U, IsPushout (i₁' U) (i₂' U) (j₁' U) (j₂' U))
    (x₁ : Y₁ ⟶ X) (x₂ : Y₂ ⟶ X) (hx : i₁ ≫ x₁ = i₂ ≫ x₂) :
    ∃ x : Y ⟶ X, j₁ ≫ x = x₁ ∧ j₂ ≫ x = x₂ := by
  have hl (U : T.affineOpens) : ∃ g : Z U ⟶ X, j₁' U ≫ g = a₁ U ≫ x₁ ∧ j₂' U ≫ g = a₂ U ≫ x₂ :=
    ⟨(hP U).desc (a₁ U ≫ x₁) (a₂ U ≫ x₂) (by
      rw [reassoc_of% hi₁, hx, reassoc_of% hi₂]),
      (hP U).inl_desc .., (hP U).inr_desc ..⟩
  choose g hg₁ hg₂ using hl
  -- the transition maps of `Z₁` and `Z₂`
  have ht {Y' : Scheme.{u}} {p' : Y' ⟶ T} {Z' : T.affineOpens → Scheme.{u}} {a' : ∀ U, Z' U ⟶ Y'}
      {b' : ∀ U, Z' U ⟶ U.1} (h' : ∀ U, IsPullback (a' U) (b' U) p' U.1.ι) {U V : T.affineOpens}
      (hUV : U ≤ V) : ∃ k : Z' U ⟶ Z' V, k ≫ a' V = a' U :=
    ⟨(h' V).lift (a' U) (b' U ≫ T.homOfLE hUV) (by
      rw [Category.assoc, Scheme.homOfLE_ι]; exact (h' U).w), (h' V).lift_fst ..⟩
  obtain ⟨x, hx'⟩ := exists_glue p h g (fun U V hUV k hk ↦ by
    have := mono_a p h V
    obtain ⟨k₁, hk₁⟩ := ht h₁ hUV
    obtain ⟨k₂, hk₂⟩ := ht h₂ hUV
    have e₁ : j₁' U ≫ k = k₁ ≫ j₁' V := by
      rw [← cancel_mono (a V), Category.assoc, hk, hj₁, Category.assoc, hj₁, ← Category.assoc, hk₁]
    have e₂ : j₂' U ≫ k = k₂ ≫ j₂' V := by
      rw [← cancel_mono (a V), Category.assoc, hk, hj₂, Category.assoc, hj₂, ← Category.assoc, hk₂]
    refine (hP U).hom_ext ?_ ?_
    · rw [← Category.assoc, e₁, Category.assoc, hg₁, hg₁, ← Category.assoc, hk₁]
    · rw [← Category.assoc, e₂, Category.assoc, hg₂, hg₂, ← Category.assoc, hk₂])
  refine ⟨x, hom_ext _ h₁ fun U ↦ ?_, hom_ext _ h₂ fun U ↦ ?_⟩
  · rw [← Category.assoc, ← hj₁, Category.assoc, hx', hg₁]
  · rw [← Category.assoc, ← hj₂, Category.assoc, hx', hg₂]

omit h in
/-- Maps out of `Y` are determined by their restrictions to `Y₁` and `Y₂` if this holds over every
affine open of `T`. -/
lemma hom_ext_of_isPushout {Y₁ Y₂ : Scheme.{u}} {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y}
    {Z₀ Z₁ Z₂ : T.affineOpens → Scheme.{u}} {i₁' : ∀ U, Z₀ U ⟶ Z₁ U}
    {i₂' : ∀ U, Z₀ U ⟶ Z₂ U} {j₁' : ∀ U, Z₁ U ⟶ Z U} {j₂' : ∀ U, Z₂ U ⟶ Z U}
    {a₁ : ∀ U, Z₁ U ⟶ Y₁} {a₂ : ∀ U, Z₂ U ⟶ Y₂}
    (h : ∀ U, IsPullback (a U) (b U) p U.1.ι)
    (hj₁ : ∀ U, j₁' U ≫ a U = a₁ U ≫ j₁) (hj₂ : ∀ U, j₂' U ≫ a U = a₂ U ≫ j₂)
    (hP : ∀ U, IsPushout (i₁' U) (i₂' U) (j₁' U) (j₂' U))
    {x y : Y ⟶ X} (hx₁ : j₁ ≫ x = j₁ ≫ y) (hx₂ : j₂ ≫ x = j₂ ≫ y) : x = y :=
  hom_ext p h fun U ↦ (hP U).hom_ext
    (by rw [← Category.assoc, hj₁, Category.assoc, hx₁, ← Category.assoc, ← hj₁, Category.assoc])
    (by rw [← Category.assoc, hj₂, Category.assoc, hx₂, ← Category.assoc, ← hj₂, Category.assoc])

end AffineLocal

end AlgebraicGeometry
