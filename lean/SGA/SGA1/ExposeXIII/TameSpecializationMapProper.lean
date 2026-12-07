/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.NormalCrossingsExactAnyBase
import SGA.SGA1.ExposeXIII.SpecializationFromBase
import SGA.SGA1.ExposeXIII.TameSpecializationMap

/-!
# SGA 1, Exposé XIII, 2.10: the specialization map of tame fundamental groups, without "smooth"

Let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` a proper morphism, and `U` the complement of a divisor with normal crossings relative to `A`. Let `U₀` be the
geometric closed fibre of `U`, and `U₁` another geometric fibre. As in SGA, `f` need not be smooth away from the divisor.

* `connectedSpace_of_closedFibre_of_tame`: if `U₀` is connected, then `U` is connected.
* `exists_section_of_tame_closedFibre`: a tame covering of `U` which has a section over `U₀` has a section.
* `bijective_tameMap_closedFibre_of_isProper`: the map `π₁^tame(U₀) → π₁^tame(U)` is an isomorphism.
* `tameSpecializationMapOfIsProper`: the specialization map `π₁^tame(U₁) → π₁^tame(U₀)`. Another path changes it by an inner automorphism
  (`exists_tameSpecializationMapOfIsProper_eq_conj`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda RestrictsBijectively locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {k : Type u} [Field k] [IsSepClosed k] {α : A ⟶ .of k} [IsLocalHom α.hom] {X : Scheme.{u}} {f : X ⟶ Spec A}
  [IsProper f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map α))

omit [IsStrictlyHenselian A] in
include hY in
/-- The constant sheaves are cohomologically proper in dimension `≤ 0`, because they are tame. -/
lemma isCohomologicallyProperLEZero_locConstGroup_of_isProper (C : Type u) [Group C] [Finite C] :
    IsCohomologicallyProperLEZero (𝟙 (Spec A)) (U.ι ≫ f) (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C)) :=
  isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm _ (isLocallyConstantConstructible_locConstGroup C _)
    (isTamelyRamifiedSheaf_locConstGroup hY C)

include hY sq₀ in
/-- **XIII 2.10**: if the closed fibre `U₀` is connected, then `U` is connected. -/
theorem connectedSpace_of_closedFibre_of_tame [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})] : ConnectedSpace (U : Scheme.{u}) := by
  have hZ : IsPullback (e₀ ∣_ U) ((e₀ ⁻¹ᵁ U).ι ≫ f₀) (U.ι ≫ f) (Spec.map α) := (isPullback_morphismRestrict e₀ U).paste_vert sq₀
  exact connectedSpace_of_closedFibre hZ (isCohomologicallyProperLEZero_locConstGroup_of_isProper hY (ULift.{u} (Multiplicative (ZMod 2))))

include hY sq₀ in
/-- **XIII 2.10**: a tame covering of `U` which has a section over the closed fibre `U₀` has a section. -/
theorem exists_section_of_tame_closedFibre {E : FEt (U : Scheme.{u})} (hE : IsTamelyRamifiedCovering f (U : Set X)ᶜ U (fEtObj E))
    (σ : (e₀ ⁻¹ᵁ U : Scheme.{u}) ⟶ E.left) (hσ : σ ≫ E.hom = e₀ ∣_ U) : ∃ τ : (U : Scheme.{u}) ⟶ E.left, τ ≫ E.hom = 𝟙 _ := by
  let F := (etaleYoneda (U : Scheme.{u})).obj (fEtObj E)
  have hEf : IsFinite (fEtObj E).hom := E.prop.1
  have hF : Scheme.IsLocallyConstantFiniteSheaf F := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)
  have hcp : IsCohomologicallyProperLEZero (𝟙 (Spec A)) (U.ι ≫ f) F := isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm F hF hE
  have hZ : IsPullback (e₀ ∣_ U) ((e₀ ⁻¹ᵁ U).ι ≫ f₀) (U.ι ≫ f) (Spec.map α) := (isPullback_morphismRestrict e₀ U).paste_vert sq₀
  have hΩ : IsStrictlyHenselian (CommRingCat.of k) := isStrictlyHenselian_of_isSepClosed k
  have hiso := hcp.isIso_etaleBaseChangeMap hZ
  have hb : RestrictsBijectively (e₀ ∣_ U) F := RestrictsBijectively.of_isIso_etaleBaseChangeMap hZ.w _ (RestrictsBijectively.of_isLocalHom α _)
  -- a section over the fibre
  let i₁ : (etalePullback (e₀ ∣_ U)).obj F ≅ (etaleYoneda _).obj ((Scheme.Etale.pullback (e₀ ∣_ U)).obj (fEtObj E)) := Scheme.etalePullbackYonedaIso (e₀ ∣_ U) (fEtObj E)
  let z : Scheme.Etale.top (e₀ ⁻¹ᵁ U : Scheme.{u}) ⟶ (Scheme.Etale.pullback (e₀ ∣_ U)).obj (fEtObj E) :=
    MorphismProperty.Over.homMk (pullback.lift σ (𝟙 _) (hσ.trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
  obtain ⟨x, -⟩ := hb.2 (i₁.inv.hom.app (op (Scheme.Etale.top _)) z)
  -- it comes from a section over `U`
  let y : Scheme.Etale.top (U : Scheme.{u}) ⟶ fEtObj E := x
  exact ⟨y.left, MorphismProperty.Over.w y⟩

variable [ConnectedSpace (U : Scheme.{u})] [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u}))

include hY sq₀ in
/-- **XIII 2.10, tame, the isomorphism `π₂`**: for the closed fibre, the map `π₁^tame(U₀) → π₁^tame(U)` is an isomorphism. As in SGA, `f` is proper, but it need not be smooth. (SGA
also asks that `f` is of finite presentation.) -/
theorem bijective_tameMap_closedFibre_of_isProper : Function.Bijective (tameMap hY sq₀ ξ) := by
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  constructor
  · refine (injective_iff_map_eq_one _).2 fun q hq ↦ ?_
    induction q using QuotientGroup.induction_on with
    | H γ =>
      refine (QuotientGroup.eq_one_iff γ).2 ?_
      have h₁ : etaleFundamentalGroup.map Ω (e₀ ∣_ U) ξ γ ∈ tameKernel f U (ξ ≫ e₀ ∣_ U) :=
        (QuotientGroup.eq_one_iff (etaleFundamentalGroup.map Ω (e₀ ∣_ U) ξ γ)).1 hq
      rw [tameKernel_eq_comap_closedFibre hY sq₀ ξ]
      exact h₁
  · intro q
    induction q using QuotientGroup.induction_on with
    | H γ =>
      obtain ⟨δ, hδ⟩ := exists_inv_mul_mem_tameKernel hY ξ (fun E hE ⟨σ, hσ⟩ ↦ exists_section_of_tame_closedFibre hY sq₀ hE σ hσ) γ
      exact ⟨QuotientGroup.mk δ, QuotientGroup.eq.2 hδ⟩

variable {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec A} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
  (sq₁ : IsPullback e₁ f₁ f t) {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
  (ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})) (δ : etalePaths Ω₁ Ω (ξ₁ ≫ e₁ ∣_ U) (ξ ≫ e₀ ∣_ U))

/-- **XIII 2.10, the specialization map** `π = π₂⁻¹ π₁₂ π₁ : π₁^tame(U_{s₁}) → π₁^tame(U_{s₂})`. Here `A` is the strict localization of the base at `s₂`, `U` is the complement of a
divisor with normal crossings in a proper scheme `X` over `A`, `U₀` is its geometric closed fibre, and `U₁` is another geometric fibre. The class of paths `π₁₂` is given by an
isomorphism `δ` of fibre functors; one exists (`etalePaths.nonempty`). As in SGA, `X` need not be smooth. (SGA does not say that `U` and `U₀` are connected, but this is needed for the
fundamental groups. If `U₀` is connected, so is `U`, by `connectedSpace_of_closedFibre_of_tame`.) -/
noncomputable def tameSpecializationMapOfIsProper : TameFundamentalGroup f₁ (e₁ ⁻¹ᵁ U) ξ₁ →* TameFundamentalGroup f₀ (e₀ ⁻¹ᵁ U) ξ :=
  (MulEquiv.ofBijective _ (bijective_tameMap_closedFibre_of_isProper hY sq₀ ξ)).symm.toMonoidHom.comp ((tamePath δ).comp (tameMap hY sq₁ ξ₁))

/-- The specialization map is the only map that gives `π₁₂ π₁` after the isomorphism `π₂`. -/
theorem tameMap_tameSpecializationMapOfIsProper (x : TameFundamentalGroup f₁ (e₁ ⁻¹ᵁ U) ξ₁) :
    tameMap hY sq₀ ξ (tameSpecializationMapOfIsProper hY sq₀ ξ sq₁ ξ₁ δ x) = tamePath δ (tameMap hY sq₁ ξ₁ x) :=
  (MulEquiv.ofBijective _ (bijective_tameMap_closedFibre_of_isProper hY sq₀ ξ)).apply_symm_apply _

/-- XIII 2.10: another path changes the specialization map by an inner automorphism of `π₁^tame(U_{s₂})`. -/
theorem exists_tameSpecializationMapOfIsProper_eq_conj (δ' : etalePaths Ω₁ Ω (ξ₁ ≫ e₁ ∣_ U) (ξ ≫ e₀ ∣_ U)) :
    ∃ c : TameFundamentalGroup f₀ (e₀ ⁻¹ᵁ U) ξ, ∀ x,
      tameSpecializationMapOfIsProper hY sq₀ ξ sq₁ ξ₁ δ' x = c * tameSpecializationMapOfIsProper hY sq₀ ξ sq₁ ξ₁ δ x * c⁻¹ := by
  have hb := bijective_tameMap_closedFibre_of_isProper hY sq₀ ξ
  obtain ⟨c, hc⟩ := exists_tamePath_eq_conj (p := f) δ δ'
  obtain ⟨d, rfl⟩ := hb.2 c
  refine ⟨d, fun x ↦ hb.1 ?_⟩
  rw [tameMap_tameSpecializationMapOfIsProper, map_mul, map_mul, map_inv, tameMap_tameSpecializationMapOfIsProper, hc]

end SGA.SGA1.ExposeXIII
