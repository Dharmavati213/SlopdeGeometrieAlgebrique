/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ArtinianGroups
import SGA.Foundations.GroupScheme.HomomorphismsOverField

/-!
# SGA 3, Exposé VI_A, 0.4: translations by a strictly rational point

Let `G` be a group over an artinian local ring `A` with residue field `k`. A strictly rational
point of `G` is the image of a section `g : Spec A → G`.

* `rightTranslation_apply_eq`, `leftTranslation_apply_eq`: **0.4**, the translations by two
  sections with the same image point are the same map of underlying spaces, so one may write
  `P · g` and `g · P` for a subset `P`.
* `image_rightTranslation_preimage_fst`: **0.4.1**, second half (over any base): if `P'` is the
  inverse image of `P` in `G_{S'}`, then `P' · g_{S'}` is the inverse image of `P · g`
  (`rightTranslation_baseChangeSection_comp_fst`: translations commute with base change).

SGA: `G ⊗_A k` has the same space as `G`, and `g ⊗ k = g' ⊗ k` (`comp_residue_eq_of_section`).
Here: the two translations agree after composition with `G_k → G`, which is surjective.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

section Artinian

variable {A : Type u} [CommRing A] [IsArtinianRing A] [IsLocalRing A]
  (G : Over (Spec (.of A))) [GrpObj G]

omit [GrpObj G] in
/-- Two sections `g`, `g'` of `G` over `A` with the same image point give the same points of `G`
over every `T` whose structure map factors through `Spec k ⟶ Spec A` (VI_A 0.4,
`comp_residue_eq_of_section`). -/
lemma toUnit_comp_eq_of_apply_eq {g g' : 𝟙_ (Over (Spec (.of A))) ⟶ G}
    (h : g.left (closedPoint A) = g'.left (closedPoint A)) {T : Over (Spec (.of A))}
    (hT : ∃ t : T.left ⟶ Spec (.of (ResidueField A)),
      t ≫ Spec.map (CommRingCat.ofHom (residue A)) = T.hom) :
    toUnit T ≫ g = toUnit T ≫ g' := by
  obtain ⟨t, ht⟩ := hT
  have e := comp_residue_eq_of_section G.hom g.left g'.left (Over.w g) (Over.w g') h
  ext
  change (toUnit T).left ≫ g.left = (toUnit T).left ≫ g'.left
  have hu : (toUnit T).left = T.hom := by simp
  rw [hu, ← ht, Category.assoc, Category.assoc, e]

/-- **VI_A 0.4**: the right translations by two strictly rational points `g`, `g'` of an `A`-group
with the same image point are the same map of underlying spaces. (SGA: they are those of
`G ⊗_A k`, which has the same space, and `g ⊗ k = g' ⊗ k`.) -/
theorem rightTranslation_apply_eq {g g' : 𝟙_ (Over (Spec (.of A))) ⟶ G}
    (h : g.left (closedPoint A) = g'.left (closedPoint A)) (x : G.left) :
    (rightTranslation g).hom.left x = (rightTranslation g').hom.left x := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have : Surjective q := ⟨fun y ↦ ⟨closedPoint _, Subsingleton.elim _ _⟩⟩
  let Gk : Over (Spec (.of A)) := Over.mk (pullback.snd G.hom q ≫ q)
  let j : Gk ⟶ G := Over.homMk (pullback.fst G.hom q) pullback.condition
  have hj : Surjective j.left := MorphismProperty.pullback_fst _ _ this
  obtain ⟨y, rfl⟩ := hj.surj x
  have e : j ≫ (rightTranslation g).hom = j ≫ (rightTranslation g').hom := by
    change j ≫ (𝟙 G * (toUnit G ≫ g)) = j ≫ (𝟙 G * (toUnit G ≫ g'))
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      toUnit_unique (j ≫ toUnit G) (toUnit Gk),
      toUnit_comp_eq_of_apply_eq G h ⟨pullback.snd G.hom q, rfl⟩]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e, Over.comp_left, Scheme.Hom.comp_apply]

/-- **VI_A 0.4**: the left translations by two strictly rational points `g`, `g'` of an `A`-group
with the same image point are the same map of underlying spaces. (SGA: they are those of
`G ⊗_A k`, which has the same space, and `g ⊗ k = g' ⊗ k`.) -/
theorem leftTranslation_apply_eq {g g' : 𝟙_ (Over (Spec (.of A))) ⟶ G}
    (h : g.left (closedPoint A) = g'.left (closedPoint A)) (x : G.left) :
    (leftTranslation g).hom.left x = (leftTranslation g').hom.left x := by
  let q := Spec.map (CommRingCat.ofHom (residue A))
  have := subsingleton_spec_of_isArtinianRing_of_isLocalRing (A := A)
  have : Surjective q := ⟨fun y ↦ ⟨closedPoint _, Subsingleton.elim _ _⟩⟩
  let Gk : Over (Spec (.of A)) := Over.mk (pullback.snd G.hom q ≫ q)
  let j : Gk ⟶ G := Over.homMk (pullback.fst G.hom q) pullback.condition
  have hj : Surjective j.left := MorphismProperty.pullback_fst _ _ this
  obtain ⟨y, rfl⟩ := hj.surj x
  have e : j ≫ (leftTranslation g).hom = j ≫ (leftTranslation g').hom := by
    change j ≫ ((toUnit G ≫ g) * 𝟙 G) = j ≫ ((toUnit G ≫ g') * 𝟙 G)
    rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
      toUnit_unique (j ≫ toUnit G) (toUnit Gk),
      toUnit_comp_eq_of_apply_eq G h ⟨pullback.snd G.hom q, rfl⟩]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e, Over.comp_left, Scheme.Hom.comp_apply]

end Artinian

section BaseChange

variable {S S' : Scheme.{u}} (f : S' ⟶ S) (G : Over S) [GrpObj G]

/-- The base change `g_{S'}` of a section `g` of `G`, as a section of `G_{S'}`. -/
noncomputable def baseChangeSection (g : 𝟙_ (Over S) ⟶ G) :
    𝟙_ (Over S') ⟶ (Over.pullback f).obj G :=
  (pointsMulEquiv f G (𝟙_ _)).symm (toUnit _ ≫ g)

/-- Translations commute with base change: `r_{g_{S'}}` followed by `G_{S'} → G` is `G_{S'} → G`
followed by `r_g`. -/
lemma rightTranslation_baseChangeSection_comp_fst (g : 𝟙_ (Over S) ⟶ G) :
    (rightTranslation (baseChangeSection f G g)).hom.left ≫ pullback.fst G.hom f =
      pullback.fst G.hom f ≫ (rightTranslation g).hom.left := by
  let G' := (Over.pullback f).obj G
  have h := pointsMulEquiv_apply_left f G G' (rightTranslation (baseChangeSection f G g)).hom
  rw [← h]
  change (pointsMulEquiv f G G' (𝟙 G' * (toUnit G' ≫ baseChangeSection f G g))).left = _
  rw [map_mul, pointsMulEquiv_comp, baseChangeSection, MulEquiv.apply_symm_apply,
    ← Category.assoc, toUnit_unique ((Over.map f).map (toUnit G') ≫ toUnit _) (toUnit _)]
  have h1 : (pointsMulEquiv f G G' (𝟙 G')) =
      Over.homMk (pullback.fst G.hom f) pullback.condition := by
    ext
    rw [pointsMulEquiv_apply_left, Over.id_left, Category.id_comp]
    rfl
  let J : (Over.map f).obj G' ⟶ G := Over.homMk (pullback.fst G.hom f) pullback.condition
  rw [h1, ← toUnit_unique (J ≫ toUnit G) (toUnit _), Category.assoc]
  have e : J * (J ≫ toUnit G ≫ g) = J ≫ (rightTranslation g).hom := by
    change _ = J ≫ (𝟙 G * (toUnit G ≫ g))
    rw [MonObj.comp_mul, Category.comp_id]
  rw [e, Over.comp_left]
  rfl

omit [GrpObj G] in
lemma inv_apply_hom_apply (e : G ≅ G) (y : G.left) : e.inv.left (e.hom.left y) = y := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.hom_inv_id]
  rfl

omit [GrpObj G] in
lemma hom_apply_inv_apply (e : G ≅ G) (y : G.left) : e.hom.left (e.inv.left y) = y := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.inv_hom_id]
  rfl

/-- **VI_A 0.4.1**, second half, over any base: let `P'` be the inverse image of `P ⊂ G` in
`G_{S'}`. Then `P' · g_{S'}` is the inverse image of `P · g`. (Over artinian local rings, `g_{S'}`
is the unique point over `g`, `existsUnique_fst_eq_of_section`, and translations depend only on
the point, `rightTranslation_apply_eq`.) -/
theorem image_rightTranslation_preimage_fst (g : 𝟙_ (Over S) ⟶ G) (P : Set G.left) :
    (rightTranslation (baseChangeSection f G g)).hom.left '' (pullback.fst G.hom f ⁻¹' P) =
      pullback.fst G.hom f ⁻¹' ((rightTranslation g).hom.left '' P) := by
  have hc (y) : pullback.fst G.hom f ((rightTranslation (baseChangeSection f G g)).hom.left y) =
      (rightTranslation g).hom.left (pullback.fst G.hom f y) := by
    rw [← Scheme.Hom.comp_apply, rightTranslation_baseChangeSection_comp_fst,
      Scheme.Hom.comp_apply]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, (hc y).symm⟩
  · rintro ⟨p, hp, hpx⟩
    let e := rightTranslation (baseChangeSection f G g)
    refine ⟨e.inv.left x, ?_, hom_apply_inv_apply _ e x⟩
    have h1 := hc (e.inv.left x)
    rw [hom_apply_inv_apply, ← hpx] at h1
    change pullback.fst G.hom f (e.inv.left x) ∈ P
    rw [← inv_apply_hom_apply G (rightTranslation g) (pullback.fst G.hom f (e.inv.left x)), ← h1,
      inv_apply_hom_apply]
    exact hp

end BaseChange

end SGA.SGA3.ExposeVIA
