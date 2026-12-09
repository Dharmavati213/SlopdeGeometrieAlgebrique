/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SemisimpleData
import SGA.SGA3.ExposeXXI.IrreducibleProducts

/-!
# SGA 3, Exposé XXI, 6.5.7–6.5.9: `ss(𝓡) × corad(𝓡) → 𝓡`

* `corad P` (6.3.2): the trivial root datum `trivialDatum (coradical P)` (`IrreducibleProducts`), with
  `coradical P = ⋂_α Ker(α^*)`.
* `ssCoradHom` (6.5.7): the morphism `h₁ : ss(𝓡) × corad(𝓡) → 𝓡`, `(x, y) ↦ x + y` on the groups.
* `isIsogeny_ssCoradHom`, `ssCoradEquivIsogenyK` (6.5.8): `h₁` is an isogeny, and `K(h₁) ≅ N(𝓡)`.
* `subsingleton_nGroup_iff_bijective_ssCoradHom` (6.5.9, (i) ⇔ (iii)): `N(𝓡) = 0` iff `h₁` is an
  isomorphism; then `𝓡` is the product of the semisimple datum `ss(𝓡)` and a trivial datum (one half of
  (v), `exists_equiv_prodDatum_of_subsingleton_nGroup`).
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

variable [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

variable (P) in
/-- XXI.6.3.2: the coradical `corad(𝓡) = (N, N^*, ∅, ∅)`, `N = ⋂_α Ker(α^*)`. -/
noncomputable abbrev corad : RootDatum Empty (coradical P) (Module.Dual ℤ (coradical P)) :=
  trivialDatum (coradical P)

/-- The restriction `M^* → A^*` to a subgroup `A` of `M`. -/
noncomputable abbrev restrictDual (P : RootDatum ι M M') (A : Submodule ℤ M) :
    M' →ₗ[ℤ] Module.Dual ℤ A :=
  A.subtype.dualMap ∘ₗ P.toLinearMap.flip

variable (P) in
/-- XXI.6.5.7: the morphism `h₁ : ss(𝓡) × corad(𝓡) → 𝓡`. On the groups it is `(x, y) ↦ x + y`, from
`(V(R) ∩ M) × ⋂_α Ker(α^*)` to `M`. -/
noncomputable def ssCoradHom : RootPairing.Hom (prodDatum (ss P) (corad P)) P where
  weightMap := (saturation (P.rootSpan ℤ)).subtype.coprod (coradical P).subtype
  coweightMap := (restrictDual P (saturation (P.rootSpan ℤ))).prod (restrictDual P (coradical P))
  indexEquiv := Equiv.sumEmpty ι Empty
  weight_coweight_transpose := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun x ↦ ?_
    change P.toLinearMap ((x.1 : M) + (x.2 : M)) u =
      P.toLinearMap (x.1 : M) u + P.toLinearMap (x.2 : M) u
    rw [map_add, LinearMap.add_apply]
  root_weightMap := by
    ext (i | i)
    · change (P.root i : M) + 0 = P.root i
      rw [add_zero]
    · exact i.elim
  coroot_coweightMap := by
    ext i : 1
    refine Prod.ext rfl (LinearMap.ext fun y ↦ ?_)
    change P.toLinearMap (y : M) (P.coroot i) = 0
    exact mem_coradical.mp y.2 i

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
lemma ssCoradHom_weightMap_apply (x : saturation (P.rootSpan ℤ) × coradical P) :
    (ssCoradHom P).weightMap x = (x.1 : M) + x.2 := rfl

omit [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- `V(R) ∩ M` and the coradical meet in `0`. -/
lemma eq_zero_of_mem_saturation_of_mem_coradical {x : M} (hx : x ∈ saturation (P.rootSpan ℤ))
    (hx' : x ∈ coradical P) : x = 0 := by
  obtain ⟨d, hd, hdx⟩ := hx
  have := eq_zero_of_mem_coradical_of_mem_rootSpan P ((coradical P).smul_mem d hx') hdx
  exact (smul_eq_zero.mp this).resolve_left hd

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- The image of `h₁` is `(V(R) ∩ M) + ⋂_α Ker(α^*)`. -/
lemma range_ssCoradHom_weightMap :
    LinearMap.range (ssCoradHom P).weightMap = saturation (P.rootSpan ℤ) ⊔ coradical P := by
  change LinearMap.range ((saturation (P.rootSpan ℤ)).subtype.coprod (coradical P).subtype) = _
  rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- **XXI.6.5.8**: `h₁ : ss(𝓡) × corad(𝓡) → 𝓡` is an isogeny. -/
theorem isIsogeny_ssCoradHom : IsIsogeny (ssCoradHom P) := by
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · rw [ssCoradHom_weightMap_apply, ssCoradHom_weightMap_apply] at hxy
    have h1 : (x.1 : M) - y.1 = y.2 - x.2 := by
      rw [sub_eq_sub_iff_add_eq_add, hxy, add_comm]
    have h2 : (x.1 : M) - y.1 = 0 := eq_zero_of_mem_saturation_of_mem_coradical
      (sub_mem x.1.2 y.1.2) (h1 ▸ sub_mem y.2.2 x.2.2)
    have h3 : (y.2 : M) - x.2 = 0 := h1 ▸ h2
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp h2)) (Subtype.ext (sub_eq_zero.mp h3).symm)
  · have := Fintype.ofFinite ι
    have h' : IsAddTorsion (M ⧸ LinearMap.range (ssCoradHom P).weightMap) := fun y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [isOfFinAddOrder_iff_zsmul_eq_zero]
      obtain ⟨n, hn, hnx⟩ := exists_smul_mem_sup P x
      refine ⟨n, hn, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, range_ssCoradHom_weightMap]
      have hle : coradical P ⊔ P.rootSpan ℤ ≤ saturation (P.rootSpan ℤ) ⊔ coradical P :=
        sup_le le_sup_right ((le_saturation _).trans le_sup_left)
      exact hle hnx
    have : AddGroup.FG (M ⧸ LinearMap.range (ssCoradHom P).weightMap) :=
      Module.Finite.iff_addGroup_fg.mp inferInstance
    exact AddCommGroup.finite_of_fg_isAddTorsion _ h'

/-- **XXI.6.5.8**: `K(h₁) ≅ N(𝓡)`. -/
noncomputable def nGroupEquivIsogenyKSsCorad : nGroup P ≃ₗ[ℤ] isogenyK (ssCoradHom P) :=
  Submodule.quotEquivOfEq _ _ range_ssCoradHom_weightMap.symm

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- **XXI.6.5.9**, (i) ⇔ (iii): `N(𝓡) = 0` if and only if `h₁ : ss(𝓡) × corad(𝓡) → 𝓡` is an
isomorphism. -/
theorem subsingleton_nGroup_iff_bijective_ssCoradHom :
    Subsingleton (nGroup P) ↔ Function.Bijective (ssCoradHom P).weightMap := by
  rw [Submodule.Quotient.subsingleton_iff, ← range_ssCoradHom_weightMap, LinearMap.range_eq_top]
  exact ⟨fun h ↦ ⟨isIsogeny_ssCoradHom.injective, h⟩, fun h ↦ h.2⟩

/-- XXI.6.5.9, (i) ⇒ (v): if `N(𝓡) = 0`, `𝓡` is isomorphic to the product of the semisimple datum
`ss(𝓡)` (`isSemisimple_ss`) and the trivial datum `corad(𝓡)`. -/
theorem nonempty_equiv_prodDatum_of_subsingleton_nGroup (h : Subsingleton (nGroup P)) :
    Nonempty (RootPairing.Equiv (prodDatum (ss P) (corad P)) P) :=
  ⟨equivOfBijective _ (subsingleton_nGroup_iff_bijective_ssCoradHom.mp h)⟩

end SGA.SGA3.ExposeXXI
