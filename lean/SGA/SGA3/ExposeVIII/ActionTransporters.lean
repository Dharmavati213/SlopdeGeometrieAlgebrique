/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.GroupsOverField
import SGA.SGA3.ExposeVIII.EssentiallyFreeExamples
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# SGA 3, Exposé VIII, 6.5 e): an action of a group on any scheme

Let `G` be a group over `S` acting on `X` (`ModObj G X`, action `γ[G, X]`). The examples 6.5 a)–d)
(`EssentiallyFreeExamples`) give:

* `exists_closed_kernel_action`: the kernel of the action is closed, for `X` essentially projective
  and separated;
* `exists_closed_invariants_action`: `X^G` is closed in `X`, for `G` essentially projective and `X`
  separated;
* `exists_closed_transporter_action`: the transporter of `Y` into a closed `Z` is closed, for `Y`
  essentially projective;
* `exists_closed_strictTransporter_action`: the strict transporter (`g Y ⊆ Z` and `g⁻¹ Z ⊆ Y`) is
  closed, for `Y` and `Z` closed and essentially projective.

SGA's "essentially free" is replaced by "essentially projective", which is weaker. The
centralizers and normalizers (the action by conjugation) are in `ClosedSubgroups`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- VIII.6.5 e), the transporter, for an action of a group `G` on `X`: for subschemes `y : Y ⟶ X`,
with `Y` essentially projective over `S` (SGA: essentially free), and `z : Z ⟶ X` a closed
subscheme, the points `g` of `G` with `g Y ⊆ Z` are the points of a closed subscheme of `G`. -/
theorem exists_closed_transporter_action {Y Z : Over S} (y : Y ⟶ X) (z : Z ⟶ X)
    [IsClosedImmersion z.left] (hY : IsEssentiallyProjective Y.hom) :
    ∃ (C : Over S) (c : C ⟶ G), IsClosedImmersion c.left ∧ ∀ ⦃W : Over S⦄ (g : W ⟶ G),
      (∃ l : W ⊗ Y ⟶ Z, l ≫ z = g ▷ Y ≫ G ◁ y ≫ γ[G, X]) ↔ ∃ l : W ⟶ C, l ≫ c = g :=
  exists_closed_transporter hY (G ◁ y ≫ γ[G, X]) z

/-- VIII.6.5 e), the strict transporter, for an action of a group `G` on `X`: for closed subschemes
`y : Y ⟶ X` and `z : Z ⟶ X`, essentially projective over `S` (SGA: essentially free), the points
`g` of `G` with `g Y = Z`, that is `g Y ⊆ Z` and `g⁻¹ Z ⊆ Y`, are the points of a closed subscheme
of `G`. -/
theorem exists_closed_strictTransporter_action {Y Z : Over S} (y : Y ⟶ X) (z : Z ⟶ X)
    [IsClosedImmersion y.left] [IsClosedImmersion z.left] (hY : IsEssentiallyProjective Y.hom)
    (hZ : IsEssentiallyProjective Z.hom) :
    ∃ (C : Over S) (c : C ⟶ G), IsClosedImmersion c.left ∧ ∀ ⦃W : Over S⦄ (g : W ⟶ G),
      ((∃ l : W ⊗ Y ⟶ Z, l ≫ z = g ▷ Y ≫ G ◁ y ≫ γ[G, X]) ∧
        ∃ l : W ⊗ Z ⟶ Y, l ≫ y = g⁻¹ ▷ Z ≫ G ◁ z ≫ γ[G, X]) ↔ ∃ l : W ⟶ C, l ≫ c = g := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := exists_closed_transporter_action (G := G) y z hY
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := exists_closed_transporter_action (G := G) z y hZ
  have hιι : (ι : G ⟶ G) ≫ ι = 𝟙 G := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id, inv_inv]
  have : IsClosedImmersion (c₂ ≫ (ι : G ⟶ G)).left := by
    have : IsIso (ι : G ⟶ G) := ⟨ι, hιι, hιι⟩
    have : IsIso (ι : G ⟶ G).left := (Over.forget _).map_isIso ι
    change IsClosedImmersion (c₂.left ≫ (ι : G ⟶ G).left)
    infer_instance
  obtain ⟨C, c, hc, h⟩ := ExposeVIB.exists_closed_inter c₁ (c₂ ≫ (ι : G ⟶ G))
  refine ⟨C, c, hc, fun W g ↦ ?_⟩
  rw [← h, h₁, h₂]
  refine and_congr_right' ⟨fun ⟨l, hl⟩ ↦ ⟨l, ?_⟩, fun ⟨l, hl⟩ ↦ ⟨l, ?_⟩⟩
  · rw [← Category.assoc, ← Hom.inv_def, hl, inv_inv]
  · rw [← inv_inv (l ≫ c₂), Hom.inv_def (l ≫ c₂), Category.assoc, hl]

/-- VIII.6.5 e), the kernel of an action: if `X` is essentially projective (SGA: essentially free)
and separated over `S`, the points of `G` acting trivially on `X` are the points of a closed
subscheme of `G`. -/
theorem exists_closed_kernel_action (hX : IsEssentiallyProjective X.hom) [IsSeparated X.hom] :
    ∃ (K : Over S) (t : K ⟶ G), IsClosedImmersion t.left ∧ ∀ ⦃W : Over S⦄ (g : W ⟶ G),
      g ▷ X ≫ γ[G, X] = snd W X ↔ ∃ l : W ⟶ K, l ≫ t = g :=
  exists_closed_kernel hX γ[G, X]

/-- VIII.6.5 e), the invariants of an action: if `G` is essentially projective (SGA: essentially
free) and `X` separated over `S`, the points of `X` fixed by `G` are the points of a closed
subscheme `X^G` of `X`. -/
theorem exists_closed_invariants_action (hG : IsEssentiallyProjective G.hom)
    [IsSeparated X.hom] :
    ∃ (Y : Over S) (t : Y ⟶ X), IsClosedImmersion t.left ∧ ∀ ⦃W : Over S⦄ (x : W ⟶ X),
      G ◁ x ≫ γ[G, X] = snd G W ≫ x ↔ ∃ l : W ⟶ Y, l ≫ t = x :=
  exists_closed_invariants hG γ[G, X]

end SGA.SGA3.ExposeVIII
