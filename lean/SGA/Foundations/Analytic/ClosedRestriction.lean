/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesBaseChangeStalk

/-!
# Restricting a module to a closed subspace

Let `i : Z → Y` be a morphism of locally ringed spaces which is a closed embedding with surjective
maps on stalks, and `M` a module on `Y`. The map `M → i_* i^* M` is surjective on stalks
(`surjective_stalkMap_unit`). At a point `i z`, a germ in its kernel lies in `J M`, where `J` is the
kernel of `𝒪_{Y, i z} → 𝒪_{Z, z}` (`mem_ker_smul_of_stalkMap_unit_eq_zero`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Z Y : LocallyRingedSpace.{u}} (i : Z ⟶ Y)

/-- The map `M → i_* i^* M`. -/
abbrev closedUnit (M : Y.Modules) : M ⟶ (pushforward i).obj ((pullback i).obj M) :=
  (pullbackPushforwardAdjunction i).unit.app M

/-- The germ at `i z` of `M → i_* i^* M` is `m ↦ 1 ⊗ m`. -/
lemma closedUnit_stalk (hi : Topology.IsInducing i.base) (M : Y.Modules) (z : Z)
    (m : M.presheaf.stalk (i.base z)) :
    letI := (i.stalkMap z).hom.toAlgebra
    pullbackStalkLinearEquiv z i M (pushforwardStalkAddEquiv i hi ((pullback i).obj M) z
      (i.base z) rfl (stalkMap (closedUnit i M) (i.base z) m)) =
      (1 : Z.presheaf.stalk z) ⊗ₜ[Y.presheaf.stalk (i.base z)] m := by
  let := (i.stalkMap z).hom.toAlgebra
  obtain ⟨V, hV, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMap_germ, pushforwardStalkAddEquiv_germ]
  exact pullbackStalkLinearEquiv_germ_unit i M z V hV s

/-- `M → i_* i^* M` is surjective on stalks, for `i` a closed embedding with surjective maps on
stalks. -/
theorem surjective_stalkMap_unit (hi : Topology.IsClosedEmbedding i.base)
    (hs : ∀ z, Function.Surjective (i.stalkMap z).hom) (M : Y.Modules) (y : Y) :
    Function.Surjective (stalkMap (closedUnit i M) y) := by
  by_cases hy : y ∈ Set.range i.base
  · obtain ⟨z, rfl⟩ := hy
    let := (i.stalkMap z).hom.toAlgebra
    intro t
    obtain ⟨m, hm⟩ := TensorProduct.mk_surjective (Y.presheaf.stalk (i.base z))
      (M.presheaf.stalk (i.base z)) (Z.presheaf.stalk z) (hs z)
      (pullbackStalkLinearEquiv z i M (pushforwardStalkAddEquiv i hi.isInducing
        ((pullback i).obj M) z (i.base z) rfl t))
    refine ⟨m, ?_⟩
    apply (pushforwardStalkAddEquiv i hi.isInducing ((pullback i).obj M) z (i.base z) rfl).injective
    apply (pullbackStalkLinearEquiv z i M).injective
    rw [closedUnit_stalk]
    exact hm
  · have := subsingleton_pushforward_stalk i hi.isClosed_range ((pullback i).obj M) y hy
    exact fun t ↦ ⟨0, Subsingleton.elim _ _⟩

/-- `M → i_* i^* M` is an epimorphism, for `i` a closed embedding with surjective maps on stalks. -/
theorem epi_closedUnit (hi : Topology.IsClosedEmbedding i.base)
    (hs : ∀ z, Function.Surjective (i.stalkMap z).hom) (M : Y.Modules) : Epi (closedUnit i M) :=
  (epi_iff_stalkFunctor_map_epi _).mpr fun y ↦
    (ModuleCat.epi_iff_surjective _).mpr (surjective_stalkMap_unit i hi hs M y)

/-- A germ of `M` at `i z` which dies in `i_* i^* M` lies in `J M`, for `J` the kernel of
`𝒪_{Y, i z} → 𝒪_{Z, z}`. -/
theorem mem_ker_smul_of_stalkMap_unit_eq_zero (hi : Topology.IsInducing i.base)
    (M : Y.Modules) (z : Z) (hs : Function.Surjective (i.stalkMap z).hom)
    (m : M.presheaf.stalk (i.base z)) (hm : stalkMap (closedUnit i M) (i.base z) m = 0) :
    m ∈ RingHom.ker (i.stalkMap z).hom •
      (⊤ : Submodule (Y.presheaf.stalk (i.base z)) (M.presheaf.stalk (i.base z))) := by
  let := (i.stalkMap z).hom.toAlgebra
  have h := closedUnit_stalk i hi M z m
  rw [hm, map_zero, map_zero] at h
  let R := Y.presheaf.stalk (i.base z)
  let S := Z.presheaf.stalk z
  let J : Ideal R := RingHom.ker (i.stalkMap z).hom
  let e : S ≃ₐ[R] R ⧸ J :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs).symm
  have h' : TensorProduct.mk R (R ⧸ J) (M.presheaf.stalk (i.base z)) 1 m = 0 := by
    have h₁ := congrArg (LinearMap.rTensor (M.presheaf.stalk (i.base z)) e.toLinearMap) h
    rw [map_zero, LinearMap.rTensor_tmul] at h₁
    have h₂ : e.toLinearMap 1 = 1 := map_one e
    rw [h₂] at h₁
    exact h₁.symm
  have h₃ : m ∈ LinearMap.ker (TensorProduct.mk R (R ⧸ J) (M.presheaf.stalk (i.base z)) 1) := h'
  rwa [LinearMap.ker_tensorProductMk] at h₃

end AlgebraicGeometry.LocallyRingedSpace.Modules
