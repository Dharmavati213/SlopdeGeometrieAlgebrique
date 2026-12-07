/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.InertiaSpecializationTame
import SGA.SGA1.ExposeXIII.TameSpecializationMapProper

/-!
# SGA 1, Exposé XIII, 2.11: inertia groups under specialization, without "smooth"

* `isTameInertiaSubgroupAt_map_tameSpecializationMapOfIsProper`: 2.11, corrected, for a proper morphism. The specialization map of tame fundamental groups sends inertia groups
  onto inertia groups, if the same branches of the divisor pass through both points.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing PreGaloisCategory
open scoped Pointwise
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV LoopInertia

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {k : Type u} [Field k] [IsSepClosed k] {α : A ⟶ .of k} [IsLocalHom α.hom] {X : Scheme.{u}} {f : X ⟶ Spec A}
  [IsProper f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map α)) [ConnectedSpace (U : Scheme.{u})] [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec A} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
  (sq₁ : IsPullback e₁ f₁ f t) {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
  (ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})) (δ : etalePaths Ω₁ Ω (ξ₁ ≫ e₁ ∣_ U) (ξ ≫ e₀ ∣_ U))

include hY in
/-- **XIII 2.11, corrected**, for proper `f`: let `X` be proper over a strictly henselian local ring, `U` the complement of a divisor with normal crossings, `X₁` a geometric fibre and
`X₀` the geometric closed fibre. Let `y₁` be a geometric point of `X₁` and `y₂` a geometric point of `X₀`. Suppose that, on some scheme `W` étale over `X`, the divisor has strictly
normal crossings, defined by functions `gᵢ`; that `y₁` and `y₂` lift to points `w₁` and `w₂` of `W`, and `w₁` is a generization of `w₂`; and that the same `gᵢ` vanish at both
points. Then the specialization map `π₁^tame(U₁) → π₁^tame(U₀)` sends each inertia group at `y₁` onto an inertia group at `y₂`.

Difference from SGA: SGA does not ask that the same `gᵢ` vanish at both points; without this, the statement is false. The fibres are connected, as they must be for the fundamental
groups. As in SGA, `f` need not be smooth. -/
theorem isTameInertiaSubgroupAt_map_tameSpecializationMapOfIsProper {W : Scheme.{u}} (v : W ⟶ X) [Etale v] {ι : Type} [Finite ι] {g : ι → Γ(W, ⊤)}
    (hg : IsStrictNormalCrossings (v ≫ f) g) (hgU : v ⁻¹' (U : Set X)ᶜ = ⋃ i, W.zeroLocus {g i}) {K₁ K₂ : Type u} [Field K₁] [IsAlgClosed K₁] [Field K₂] [IsAlgClosed K₂]
    (y₁ : Spec (.of K₁) ⟶ X₁) (y₂ : Spec (.of K₂) ⟶ X₀) (w₁ : Spec (.of K₁) ⟶ W) (hw₁ : w₁ ≫ v = y₁ ≫ e₁) (w₂ : Spec (.of K₂) ⟶ W) (hw₂ : w₂ ≫ v = y₂ ≫ e₀)
    (hs : w₁.imagePoint ⤳ w₂.imagePoint) (hw : w₂.imagePoint ∈ ⋃ i, W.zeroLocus {g i})
    (hI : ∀ i, w₁.imagePoint ∈ W.zeroLocus {g i} ↔ w₂.imagePoint ∈ W.zeroLocus {g i}) {I : Subgroup (TameFundamentalGroup f₁ (e₁ ⁻¹ᵁ U) ξ₁)}
    (hI₁ : IsTameInertiaSubgroupAt f₁ (e₁ ⁻¹ᵁ U) y₁ ξ₁ I) :
    IsTameInertiaSubgroupAt f₀ (e₀ ⁻¹ᵁ U) y₂ ξ (I.map (tameSpecializationMapOfIsProper hY sq₀ ξ sq₁ ξ₁ δ)) := by
  obtain ⟨H₁, hH₁, rfl⟩ := hI₁
  obtain ⟨H, hH, hH'⟩ := exists_isInertiaSubgroupAt_map_tameMap hY sq₁ v hg hgU y₁ w₁ hw₁ w₂ hs hw hI hH₁
  -- an inertia group at `y₂`
  obtain ⟨H₂, hH₂⟩ : ∃ H₂, IsInertiaSubgroupAt (e₀ ⁻¹ᵁ U) y₂ ξ H₂ := by
    let w' : Spec (.of K₂) ⟶ pullback e₀ v := pullback.lift y₂ w₂ hw₂.symm
    have h₁ : w' ≫ pullback.fst e₀ v = y₂ := pullback.lift_fst _ _ _
    have h₂ : w' ≫ pullback.snd e₀ v = w₂ := pullback.lift_snd _ _ _
    have hf' : IsStrictNormalCrossings (pullback.fst e₀ v ≫ f₀) (pullbackFunctions (pullback.snd e₀ v) g) :=
      hg.of_isPullback ((IsPullback.of_hasPullback e₀ v).flip.paste_vert sq₀)
    have hp : w₂.imagePoint = pullback.snd e₀ v w'.imagePoint := by
      rw [← h₂]
      exact Scheme.Hom.comp_apply _ _ _
    have hw' : w'.imagePoint ∈ ⋃ i, (pullback e₀ v).zeroLocus {pullbackFunctions (pullback.snd e₀ v) g i} := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      exact Set.mem_iUnion.2 ⟨i, (mem_zeroLocus_appTop_iff (g i) _).2 (hp ▸ hi)⟩
    have hfU' : pullback.fst e₀ v ⁻¹' ((e₀ ⁻¹ᵁ U : X₀.Opens) : Set X₀)ᶜ = ⋃ i, (pullback e₀ v).zeroLocus {pullbackFunctions (pullback.snd e₀ v) g i} := by
      ext y
      have h₃ : e₀ (pullback.fst e₀ v y) = v (pullback.snd e₀ v y) := congr($(pullback.condition (f := e₀) (g := v)) y)
      have h₄ : v (pullback.snd e₀ v y) ∈ (U : Set X)ᶜ ↔ pullback.snd e₀ v y ∈ ⋃ i, W.zeroLocus {g i} := by
        rw [← hgU]
        rfl
      change e₀ (pullback.fst e₀ v y) ∈ (U : Set X)ᶜ ↔ _
      rw [h₃, h₄, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun i ↦ (mem_zeroLocus_appTop_iff (g i) y).symm
    have hc' := connectedSpace_complementOpens w' hf' hw'
    obtain ⟨z⟩ := hc'.toNonempty
    obtain ⟨γ⟩ := etalePaths.nonempty _ Ω (geometricPointAt _ z ≫ complementChart (pullback.fst e₀ v) w' hfU') ξ
    rw [← h₁]
    exact ⟨_, (isInertiaSubgroupAt_iff_of_isPullback (isPullback_complementChart (pullback.fst e₀ v) w' hfU') _).2 ⟨_, _, inferInstance, geometricPointAt _ z, γ, rfl⟩⟩
  obtain ⟨H₃, hH₃, hH₃'⟩ := exists_isInertiaSubgroupAt_map_tameMap hY sq₀ v hg hgU y₂ w₂ hw₂ w₂ (specializes_refl _) hw (fun _ ↦ Iff.rfl) hH₂
  -- the two inertia groups of the total space are conjugate
  have hconn : ConnectedSpace ↥(pullback U.ι (w₂ ≫ v).fromSpecStrictLocalization) := by
    have hc := connectedSpace_complementOpens w₂ hg hw
    exact Scheme.connectedSpace_of_iso (isPullback_complementChart v w₂ hgU).isoPullback.symm
  obtain ⟨c, hc⟩ := hH₃.exists_conj_eq (hH.map_path δ)
  have hb := bijective_tameMap_closedFibre_of_isProper hY sq₀ ξ
  obtain ⟨d, hd⟩ := hb.2 (QuotientGroup.mk c)
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
  refine ⟨_, hH₂.conj d, ?_⟩
  refine Subgroup.map_injective hb.1 ?_
  have h₁ : ((H₁.map (QuotientGroup.mk' (tameKernel f₁ (e₁ ⁻¹ᵁ U) ξ₁))).map (tameSpecializationMapOfIsProper hY sq₀ ξ sq₁ ξ₁ δ)).map (tameMap hY sq₀ ξ) =
      ((H₁.map (QuotientGroup.mk' (tameKernel f₁ (e₁ ⁻¹ᵁ U) ξ₁))).map (tameMap hY sq₁ ξ₁)).map (tamePath δ) := by
    refine (Subgroup.map_map _ _ _).trans (Eq.trans ?_ (Subgroup.map_map _ _ _).symm)
    exact congrArg (fun φ ↦ Subgroup.map φ _) (MonoidHom.ext fun x ↦ tameMap_tameSpecializationMapOfIsProper hY sq₀ ξ sq₁ ξ₁ δ x)
  have h₂ : (H.map (QuotientGroup.mk' (tameKernel f U (ξ₁ ≫ e₁ ∣_ U)))).map (tamePath δ) =
      (H.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω δ).toMonoidHom).map (QuotientGroup.mk' (tameKernel f U (ξ ≫ e₀ ∣_ U))) := by
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have h₃ : ((MulAut.conj d • H₂).map (QuotientGroup.mk' (tameKernel f₀ (e₀ ⁻¹ᵁ U) ξ))).map (tameMap hY sq₀ ξ) =
      (MulAut.conj c • H₃).map (QuotientGroup.mk' (tameKernel f U (ξ ≫ e₀ ∣_ U))) := by
    rw [map_conj_smul, map_conj_smul, map_conj_smul, hH₃']
    exact congrArg (fun a ↦ MulAut.conj a • _) hd
  rw [h₁, hH', h₂, ← hc, h₃]

end SGA.SGA1.ExposeXIII
