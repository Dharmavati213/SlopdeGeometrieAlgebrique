/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Multiplication

/-!
# SGA 3, Exposé VI_A, 0.5: the product of two dense open subsets

Over a field: if `U` and `V` are dense open subsets of a group scheme `G`, every point of `G` is the
product of a point of `U` and a point of `V`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]

variable {G} in
/-- The map `T × G ⟶ G`, `(t, y) ↦ ψ(t) y`, is open, for every `k`-scheme `T` and `ψ : T ⟶ G`. -/
lemma isOpenMap_translate (T : Over (Spec (.of k))) (ψ : T ⟶ G) :
    IsOpenMap (lift (fst T G ≫ ψ) (snd T G) ≫ μ[G]).left := by
  let e : T ⊗ G ≅ T ⊗ G :=
    { hom := lift (fst T G) ((fst T G ≫ ψ) * snd T G)
      inv := lift (fst T G) ((fst T G ≫ ψ)⁻¹ * snd T G)
      hom_inv_id := by apply hom_ext <;> simp [GrpObj.comp_inv, MonObj.comp_mul]
      inv_hom_id := by apply hom_ext <;> simp [MonObj.comp_mul] }
  have h : lift (fst T G ≫ ψ) (snd T G) ≫ μ[G] = e.hom ≫ snd T G := by
    rw [lift_snd]
    rfl
  rw [h]
  exact (show IsOpenMap (pullback.snd T.hom G.hom) from Scheme.Hom.isOpenMap _).comp
    ((Over.forget _).mapIso e).hom.homeomorph.isOpenMap

/-- VI_A 0.5, over a field: if `U` and `V` are dense open subsets of a group scheme `G`, then
`U V = G`: every point `g` of `G` is the image by the multiplication of a point of `G × G` whose
projections are in `U` and in `V`. -/
theorem exists_mul_eq_of_dense {U V : G.left.Opens} (hU : Dense (U : Set G.left))
    (hV : Dense (V : Set G.left)) (g : G.left) :
    ∃ p : (G ⊗ G).left, μ[G].left p = g ∧ (fst G G).left p ∈ U ∧ (snd G G).left p ∈ V := by
  let T : Over (Spec (.of k)) := Over.mk (G.left.fromSpecResidueField g ≫ G.hom)
  let ψ : T ⟶ G := Over.homMk (G.left.fromSpecResidueField g)
  let a : T ⊗ G ⟶ G := lift (fst T G ≫ ψ) (snd T G) ≫ μ[G]
  let b : T ⊗ G ⟶ G := snd T G ≫ ι[G]
  have ha : IsOpenMap a.left := isOpenMap_translate T ψ
  have hι : IsIso (ι[G] : G ⟶ G) := ⟨ι[G], by simp, by simp⟩
  have hι' : IsIso (ι[G] : G ⟶ G).left := (Over.forget _).map_isIso ι[G]
  have hb : IsOpenMap b.left :=
    (ι[G] : G ⟶ G).left.homeomorph.isOpenMap.comp
      (show IsOpenMap (pullback.snd T.hom G.hom) from Scheme.Hom.isOpenMap _)
  let t₀ : T.left := (⊥ : PrimeSpectrum (G.left.residueField g))
  have hT : ∀ t : T.left, ψ.left t = g := fun t ↦
    (AlgebraicGeometry.Scheme.fromSpecResidueField_apply _ t)
  have : Nonempty (T ⊗ G).left := ⟨(lift (𝟙 T) ψ).left t₀⟩
  obtain ⟨w, hwU, hwV⟩ := ((hU.preimage ha).inter_of_isOpen_left (hV.preimage hb)
    (U.isOpen.preimage a.left.continuous)).nonempty
  let c : T ⊗ G ⟶ G ⊗ G := lift a b
  have hc : c ≫ μ[G] = fst T G ≫ ψ := by
    change lift a b ≫ μ[G] = _
    rw [← Hom.mul_def]
    change (fst T G ≫ ψ) * snd T G * (snd T G ≫ ι[G]) = _
    rw [← Hom.inv_def, mul_inv_cancel_right]
  refine ⟨c.left w, ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hc]
    exact hT _
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
    exact hwU
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
    exact hwV

end SGA.SGA3.ExposeVIA
