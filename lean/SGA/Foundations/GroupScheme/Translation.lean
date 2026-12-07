/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Translating properties of homomorphisms of group schemes

Let `u : G ⟶ H` be a homomorphism of group schemes over `S`. For every `S`-scheme `T` and every
point `t : T ⟶ G`, the morphism `u × T` is the base change of `u` in two ways: along the projection
`H × T ⟶ H`, and along `(h, t) ↦ h u(t)`. So a condition on points which is compatible with these
base changes is stable under translations.

* `GroupScheme.isPullback_fst_left`, `GroupScheme.isPullback_translate_left`: the two squares.
* `GroupScheme.mem_locus_translate_iff`: stability under translations.
* `GroupScheme.mem_locus_of_hom_eq`: if the condition is compatible with base changes along `G ⟶ S`,
  it depends only on the image of the point in `S`.

## References

* SGA 3, Exposé VI_B, 1.3, 2.1, 2.2.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}} {G H : Over S}

/-- The square of the first projections `G × T ⟶ G`, `H × T ⟶ H` is cartesian. -/
lemma isPullback_fst_left (u : G ⟶ H) (T : Over S) :
    IsPullback (fst G T).left (u ▷ T).left u.left (fst H T).left := by
  have : IsPullback (fst G T) (u ▷ T) u (fst H T) := by
    refine IsPullback.of_isLimit' ⟨(whiskerRight_fst _ _).symm⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ lift s.fst (s.snd ≫ snd H T)) (fun s ↦ lift_fst _ _) (fun s ↦ ?_)
      (fun s m h₁ h₂ ↦ ?_))
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
      · rw [Category.assoc, whiskerRight_snd, lift_snd]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [h₁, lift_fst]
      · rw [lift_snd, ← h₂, Category.assoc, whiskerRight_snd]
  exact this.map (Over.forget _)

variable [GrpObj G] [GrpObj H]

/-- The automorphism `(g, t) ↦ (g a(t), t)` of `G × T`, for `a : T ⟶ G`. -/
noncomputable def shearRight {T : Over S} (a : T ⟶ G) : G ⊗ T ≅ G ⊗ T where
  hom := lift (fst G T * (snd G T ≫ a)) (snd G T)
  inv := lift (fst G T * (snd G T ≫ a)⁻¹) (snd G T)
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd_assoc,
        mul_inv_cancel_right, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, MonObj.comp_mul, lift_fst, lift_snd_assoc,
        inv_mul_cancel_right, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]

/-- The translation `(g, t) ↦ g a(t)`. -/
noncomputable abbrev translate {T : Over S} (a : T ⟶ G) : G ⊗ T ⟶ G := fst G T * (snd G T ≫ a)

lemma shearRight_hom_fst {T : Over S} (a : T ⟶ G) : (shearRight a).hom ≫ fst G T = translate a :=
  lift_fst _ _

lemma shearRight_hom_snd {T : Over S} (a : T ⟶ G) : (shearRight a).hom ≫ snd G T = snd G T :=
  lift_snd _ _

lemma shearRight_inv_fst {T : Over S} (a : T ⟶ G) :
    (shearRight a).inv ≫ fst G T = translate a⁻¹ := by
  rw [translate, GrpObj.comp_inv]
  exact lift_fst _ _

lemma shearRight_inv_snd {T : Over S} (a : T ⟶ G) : (shearRight a).inv ≫ snd G T = snd G T :=
  lift_snd _ _

/-- The square of the translations by `a` and `u(a)` is cartesian. -/
lemma isPullback_translate_left (u : G ⟶ H) [IsMonHom u] {T : Over S} (a : T ⟶ G) :
    IsPullback (translate a).left (u ▷ T).left u.left (translate (a ≫ u)).left := by
  have hcomm : (shearRight a).hom ≫ u ▷ T = u ▷ T ≫ (shearRight (a ≫ u)).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, shearRight_hom_fst, Category.assoc,
        shearRight_hom_fst, translate, translate, MonObj.mul_comp, MonObj.comp_mul,
        whiskerRight_fst, whiskerRight_snd_assoc, Category.assoc]
    · rw [Category.assoc, whiskerRight_snd, shearRight_hom_snd, Category.assoc, shearRight_hom_snd,
        whiskerRight_snd]
  have h1 : IsPullback (shearRight a).hom.left (u ▷ T).left (u ▷ T).left
      (shearRight (a ≫ u)).hom.left :=
    (IsPullback.of_horiz_isIso ⟨hcomm⟩).map (Over.forget _)
  have h2 := h1.paste_horiz (isPullback_fst_left u T)
  rwa [← Over.comp_left, ← Over.comp_left, shearRight_hom_fst, shearRight_hom_fst] at h2

section Locus

variable (u : G ⟶ H) [IsMonHom u]

/-- Let `Φ` be a condition on the points of the sources of morphisms, which is compatible with the
base changes of `u` along morphisms with property `Q`. If `T ⟶ S` has property `Q`, then for every
`a : T ⟶ G` and every point `(g, t)` of `G × T`, `g` satisfies the condition for `u` iff `g a(t)`
does. -/
theorem mem_locus_translate_iff (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    (Φ : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Set X)
    (hΦ : ∀ {X' Y' : Scheme.{u}} {p : X' ⟶ G.left} {f' : X' ⟶ Y'} {q : Y' ⟶ H.left},
      IsPullback p f' u.left q → Q q → ∀ x' : X', x' ∈ Φ f' ↔ p x' ∈ Φ u.left)
    {T : Over S} (hT : Q T.hom) (a : T ⟶ G) (p : (G ⊗ T).left) :
    (fst G T).left p ∈ Φ u.left ↔ (translate a).left p ∈ Φ u.left := by
  have hfst : Q (fst H T).left := Q.pullback_fst H.hom T.hom hT
  have htr : Q (translate (a ≫ u)).left := by
    rw [← shearRight_hom_fst, Over.comp_left]
    exact (Q.cancel_left_of_respectsIso _ _).mpr hfst
  rw [← hΦ (isPullback_fst_left u T) hfst, ← hΦ (isPullback_translate_left u a) htr]

omit [GrpObj H] in
/-- Two points of `G` over the same point of `S` differ by a translation. -/
lemma exists_fst_eq_translate_eq (x y : G.left) (h : G.hom x = G.hom y) :
    ∃ p : (G ⊗ G).left, (fst G G).left p = x ∧ (translate (𝟙 G)).left p = y := by
  let e : G ⊗ G ≅ G ⊗ G :=
    { hom := lift (fst G G) (fst G G * snd G G)
      inv := lift (fst G G) ((fst G G)⁻¹ * snd G G)
      hom_inv_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, lift_fst, Category.id_comp]
        · rw [Category.assoc, lift_snd, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
            inv_mul_cancel_left, Category.id_comp]
      inv_hom_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, lift_fst, Category.id_comp]
        · rw [Category.assoc, lift_snd, MonObj.comp_mul, lift_fst, lift_snd,
            mul_inv_cancel_left, Category.id_comp] }
  obtain ⟨q, hq₁, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x y h
  let q' : (G ⊗ G).left := q
  refine ⟨e.inv.left q', ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
    exact hq₁
  · have : e.inv ≫ translate (𝟙 G) = snd G G := by
      rw [translate, Category.comp_id, MonObj.comp_mul, lift_fst, lift_snd, mul_inv_cancel_left]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, this]
    exact hq₂

/-- Let `Φ` be a condition on the points of the sources of morphisms, which is compatible with the
base changes of `u` along morphisms with property `Q`. If `G ⟶ S` has property `Q`, then whether a
point `x` of `G` satisfies the condition for `u` depends only on the image of `x` in `S`. -/
theorem mem_locus_of_hom_eq (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    (Φ : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Set X)
    (hΦ : ∀ {X' Y' : Scheme.{u}} {p : X' ⟶ G.left} {f' : X' ⟶ Y'} {q : Y' ⟶ H.left},
      IsPullback p f' u.left q → Q q → ∀ x' : X', x' ∈ Φ f' ↔ p x' ∈ Φ u.left)
    (hG : Q G.hom) {x y : G.left} (h : G.hom x = G.hom y) (hx : x ∈ Φ u.left) : y ∈ Φ u.left := by
  obtain ⟨p, rfl, rfl⟩ := exists_fst_eq_translate_eq x y h
  exact (mem_locus_translate_iff u Q Φ hΦ hG (𝟙 G) p).mp hx

end Locus

end AlgebraicGeometry.GroupScheme
