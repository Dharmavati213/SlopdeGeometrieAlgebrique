/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.NormalizationConstant
import SGA.SGA1.ExposeXIII.ConstructibleSubsheaf
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic

/-!
# The direct image of a finite constant sheaf is constructible

* `nonempty_constantValue_pushforward_of_isIso_fromNormalization`: let `N` be its own normalization in `T`. The direct image on `N` of a finite constant sheaf on `T` is
  constant, with the same value.
* `isConstructibleSheaf_pushforward_of_constantValue`: let `Y` be a noetherian Nagata scheme, and `f : X ⟶ Y` of finite type. The direct image of a finite constant sheaf is
  constructible.

In XIII 3.1 1) a), SGA uses a compactification of `X` which is normal over the base. It is not needed for "constructible": let `N` be the normalization of `Y` in the
reduction of `X`. It is finite over `Y` (Stacks 03GR), and the direct image on `Y` of the constant sheaf on `X` is the one of the constant sheaf on `N`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleAdjunction etaleAgreementLocus IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Normalization

variable {T N : Scheme.{u}} (t : T ⟶ N) [QuasiCompact t] [QuasiSeparated t] [IsIso t.fromNormalization]

/-- The direct image on `N` of a finite constant sheaf on `T` is constant, with the same value, if `N` is its own normalization in `T`. -/
theorem nonempty_constantValue_pushforward_of_isIso_fromNormalization {A : Sheaf T.smallEtaleTopology (Type u)} {E : Type u} [Finite E] (κ : ConstantValue A E) :
    Nonempty (ConstantValue ((etalePushforward t).obj A) E) := by
  have hdom : IsDominant t := by
    rw [← t.toNormalization_fromNormalization]
    infer_instance
  refine ⟨{ γ := fun W e ↦ κ.γ ((Scheme.Etale.pullback t).obj W) e, map_γ := fun a e ↦ κ.map_γ ((Scheme.Etale.pullback t).map a) e, exists_local := ?_,
            γ_injective := fun W w ↦ ?_ }⟩
  · intro W x w
    let x' : A.obj.obj (op ((Scheme.Etale.pullback t).obj W)) := x
    obtain ⟨V, a, c, hw, hc⟩ := Scheme.exists_nbhd_of_locallyConstant t (κ.val x') (κ.isLocallyConstant_val x') w
    refine ⟨V, a, c, hw, ?_⟩
    change A.obj.map ((Scheme.Etale.pullback t).map a).op x' = _
    refine κ.ext fun u ↦ ?_
    rw [κ.val_map, hc]
    exact (κ.val_γ c u).symm
  · have hW : Etale W.hom := W.prop
    obtain ⟨_, ⟨w', hw'⟩, ⟨x, hx⟩⟩ := hdom.denseRange.inter_open_nonempty _ W.hom.isOpenMap.isOpen_range ⟨_, w, rfl⟩
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := t) w' x (hw'.trans hx.symm)
    exact κ.γ_injective ((Scheme.Etale.pullback t).obj W) z

end Normalization

section Surjective

variable {X₀ X : Scheme.{u}} (r : X₀ ⟶ X) [Surjective r] (A : Sheaf X.smallEtaleTopology (Type u))

/-- A sheaf embeds in the direct image of its inverse image by a surjective morphism. -/
theorem mono_unit_of_surjective : Mono ((etaleAdjunction r).unit.app A) := by
  have h₁ (W : X.Etaleᵒᵖ) : Mono (((etaleAdjunction r).unit.app A).hom.app W) := by
    refine (mono_iff_injective _).2 fun x y hxy ↦ ?_
    obtain ⟨W, rfl⟩ : ∃ W' : X.Etale, W = op W' := ⟨W.unop, rfl⟩
    refine Scheme.eq_of_etaleAgreementLocus_eq_univ fun w ↦ ?_
    obtain ⟨z, hz⟩ := (inferInstance : Surjective (pullback.fst W.hom r)).surj w
    obtain ⟨W', b, w', hw', hb⟩ := (isInverseImage_sheafUnitMap r A).eq_local W x y ((Scheme.Etale.pullback r).obj W) (pullback.fst W.hom r) pullback.condition
      (by
        have h₂ (x : A.obj.obj (op W)) : (sheafUnitMap r A).app (W := W) (V := (Scheme.Etale.pullback r).obj W) (pullback.fst W.hom r) pullback.condition x =
            ((etaleAdjunction r).unit.app A).hom.app (op W) x := by
          refine (Scheme.SectionMap.ofFamily_app (Scheme.etaleUnitApp r A) (Scheme.isInverseImageMap_unit r A).naturality _ _ (𝟙 _) (Category.id_comp _) x).trans ?_
          rw [op_id, Functor.map_id_apply]
          rfl
        rw [h₂, h₂]
        exact hxy) z
    exact ⟨W', b, w', hb, hw'.trans hz⟩
  have h₂ : Mono ((etaleAdjunction r).unit.app A).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf _ _).mono_of_mono_map h₂

end Surjective

section Nagata

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]

/-- Let `Y` be a noetherian Nagata scheme, and `f : X ⟶ Y` of finite type. The direct image of a finite constant sheaf is constructible. -/
theorem isConstructibleSheaf_pushforward_of_constantValue [IsNoetherian Y] (hY : IsNagataScheme Y) {A : Sheaf X.smallEtaleTopology (Type u)} {E : Type u} [Finite E]
    (κ : ConstantValue A E) : IsConstructibleSheaf ((etalePushforward f).obj A) := by
  have hYn := isLocallyNoetherian_of_isNoetherian Y
  let X₀ := (Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds X)).subscheme
  let r : X₀ ⟶ X := (Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds X)).subschemeι
  let q : X₀ ⟶ Y := r ≫ f
  have hrs : Surjective r := by
    refine ⟨fun x ↦ ?_⟩
    have h₁ : Set.range r = ((⊤ : TopologicalSpace.Closeds X) : Set X) := Scheme.IdealSheafData.range_vanishingIdeal_subschemeι _
    exact h₁.ge trivial
  have hrc : IsClosedImmersion r := inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))
  have hrf : LocallyOfFiniteType r := inferInstance
  have hrq : QuasiCompact r := inferInstance
  have hqf : LocallyOfFiniteType q := MorphismProperty.comp_mem _ _ _ hrf ‹_›
  have hqq : QuasiCompact q := MorphismProperty.comp_mem _ _ _ hrq ‹_›
  have hX₀n : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian q
  have hX₀q : QuasiSeparatedSpace X₀ := IsLocallyNoetherian.quasiSeparatedSpace
  have hqs : QuasiSeparated q := QuasiSeparated.of_quasiSeparatedSpace q
  have hX₀r : IsReduced X₀ := Scheme.IdealSheafData.isReduced_vanishingIdeal_subscheme _
  have hfin : IsFinite q.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType q hY
  let t := q.toNormalization
  have κ₀ : ConstantValue ((etalePullback r).obj A) E := constantValuePullback κ r
  obtain ⟨κ₁⟩ := nonempty_constantValue_pushforward_of_isIso_fromNormalization t κ₀
  obtain ⟨i⟩ := nonempty_iso_of_constantValue κ₁
  have hlc : IsLocallyConstantFiniteSheaf ((etalePushforward t).obj ((etalePullback r).obj A)) := (Scheme.isLocallyConstantFiniteSheaf_constantSheaf _ E).of_iso i.symm
  have h₁ : IsConstructibleSheaf ((etalePushforward q.fromNormalization).obj ((etalePushforward t).obj ((etalePullback r).obj A))) :=
    isConstructibleSheaf_pushforward_of_isProper _ hlc
  have e₁ : (etalePushforward q.fromNormalization).obj ((etalePushforward t).obj ((etalePullback r).obj A)) ≅
      (etalePushforward f).obj ((etalePushforward r).obj ((etalePullback r).obj A)) :=
    ((Scheme.etalePushforwardComp t q.fromNormalization).app _).symm ≪≫
      eqToIso (congrArg (fun k ↦ (etalePushforward k).obj ((etalePullback r).obj A)) (q.toNormalization_fromNormalization)) ≪≫ (Scheme.etalePushforwardComp r f).app _
  have hm := mono_unit_of_surjective r A
  have hm' : Mono ((etalePushforward f).map ((etaleAdjunction r).unit.app A)) := inferInstance
  exact isConstructibleSheaf_of_mono ((etalePushforward f).map ((etaleAdjunction r).unit.app A)) (h₁.of_iso e₁)

end Nagata

end SGA.SGA1.ExposeXIII
