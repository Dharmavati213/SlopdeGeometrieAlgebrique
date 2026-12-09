/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.Products
import SGA.SGA3.ExposeXXI.WeylDuality

/-!
# SGA 3, Exposé XXI, 6.4.2: the Weyl group of a product

The reflections of `𝓡 × 𝓡'` are `s_α × id` and `id × s_β` (`prodDatum_reflection_inl`,
`prodDatum_reflection_inr`). So the Weyl group of the product is the image of
`W(𝓡) × W(𝓡')` under `(u, v) ↦ u × v` (`reflectionGroup_prodDatum`), and
`W(𝓡 × 𝓡') ≃ W(𝓡) × W(𝓡')` (`reflectionGroupProdEquiv`).
-/

namespace SGA.SGA3.ExposeXXI

variable {ι ι' M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M']
  [AddCommGroup N'] (P : RootDatum ι M N) (Q : RootDatum ι' M' N')

omit [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] in
lemma map_inl_sup_map_inr {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    A.map (MonoidHom.inl G H) ⊔ B.map (MonoidHom.inr G H) = A.prod B := by
  refine le_antisymm (sup_le ?_ ?_) (Subgroup.prod_le_iff.2 ⟨le_sup_left, le_sup_right⟩)
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨ha, one_mem B⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨one_mem A, hb⟩

variable (M M') in
/-- The homomorphism `(u, v) ↦ u × v` from `Aut(M) × Aut(M')` to `Aut(M × M')`. -/
def prodCongrHom : (M ≃ₗ[ℤ] M) × (M' ≃ₗ[ℤ] M') →* ((M × M') ≃ₗ[ℤ] (M × M')) where
  toFun f := f.1.prodCongr f.2
  map_one' := LinearEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ rfl

lemma prodCongrHom_injective : Function.Injective (prodCongrHom M M') := by
  intro f g h
  refine Prod.ext (LinearEquiv.ext fun x ↦ ?_) (LinearEquiv.ext fun y ↦ ?_)
  · exact congrArg Prod.fst (LinearEquiv.congr_fun h (x, 0))
  · exact congrArg Prod.snd (LinearEquiv.congr_fun h (0, y))

/-- The reflection of `𝓡 × 𝓡'` along a root of `𝓡` is `s_α × id`. -/
lemma prodDatum_reflection_inl (i : ι) :
    (prodDatum P Q).reflection (Sum.inl i) = prodCongrHom M M' (P.reflection i, 1) := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [RootPairing.reflection_apply]
  change x - (P.toLinearMap x.1 (P.coroot i) + Q.toLinearMap x.2 0) • ((P.root i, 0) : M × M') =
    (P.reflection i x.1, x.2)
  rw [map_zero, add_zero, P.reflection_apply]
  ext <;> simp

/-- The reflection of `𝓡 × 𝓡'` along a root of `𝓡'` is `id × s_β`. -/
lemma prodDatum_reflection_inr (j : ι') :
    (prodDatum P Q).reflection (Sum.inr j) = prodCongrHom M M' (1, Q.reflection j) := by
  refine LinearEquiv.ext fun x ↦ ?_
  rw [RootPairing.reflection_apply]
  change x - (P.toLinearMap x.1 0 + Q.toLinearMap x.2 (Q.coroot j)) • ((0, Q.root j) : M × M') =
    (x.1, Q.reflection j x.2)
  rw [map_zero, zero_add, Q.reflection_apply]
  ext <;> simp

/-- **XXI.6.4.2**: the Weyl group of `𝓡 × 𝓡'` is the image of `W(𝓡) × W(𝓡')` under
`(u, v) ↦ u × v`. -/
theorem reflectionGroup_prodDatum :
    reflectionGroup (prodDatum P Q) =
      ((reflectionGroup P).prod (reflectionGroup Q)).map (prodCongrHom M M') := by
  have hrange : Set.range (prodDatum P Q).reflection = prodCongrHom M M' ''
      (MonoidHom.inl _ _ '' Set.range P.reflection ∪
        MonoidHom.inr _ _ '' Set.range Q.reflection) := by
    ext w
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact ⟨(P.reflection i, 1), Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩,
          (prodDatum_reflection_inl P Q i).symm⟩
      · exact ⟨(1, Q.reflection j), Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩,
          (prodDatum_reflection_inr P Q j).symm⟩
    · rintro ⟨_, (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩), rfl⟩
      · exact ⟨Sum.inl i, prodDatum_reflection_inl P Q i⟩
      · exact ⟨Sum.inr j, prodDatum_reflection_inr P Q j⟩
  rw [reflectionGroup, hrange, ← MonoidHom.map_closure, Subgroup.closure_union,
    ← MonoidHom.map_closure, ← MonoidHom.map_closure, map_inl_sup_map_inr]
  rfl

/-- **XXI.6.4.2**: `W(𝓡 × 𝓡') ≃ W(𝓡) × W(𝓡')`. -/
noncomputable def reflectionGroupProdEquiv :
    (reflectionGroup P).prod (reflectionGroup Q) ≃* reflectionGroup (prodDatum P Q) :=
  (((reflectionGroup P).prod (reflectionGroup Q)).equivMapOfInjective _
    prodCongrHom_injective).trans (MulEquiv.subgroupCongr (reflectionGroup_prodDatum P Q).symm)

end SGA.SGA3.ExposeXXI
