/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveTameFull
import SGA.SGA1.ExposeXIII.FundamentalGroupFibres
import SGA.SGA1.ExposeXIII.TameKernelSpecialization

/-!
# SGA 1, Exposé XIII, 2.10: the specialization map of tame fundamental groups

Let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` proper and smooth, and `U` the complement of a divisor with normal crossings relative to `A`. Let `U₀` be the fibre
of `U` at a geometric point over the closed point, and `U₁` another geometric fibre.

* `TameFundamentalGroup`: the group `π₁^tame(U) = π₁(U) / tameKernel`.
* `bijective_tameMap_closedFibre`: the map `π₁^tame(U₀) → π₁^tame(U)` is an isomorphism.
* `tameSpecializationMap`: the map `π₁^tame(U₁) → π₁^tame(U₀)`.
* `surjective_tameSpecializationMap`: it is surjective.
* `exists_tameSpecializationMap_eq_conj`: it is defined up to an inner automorphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Group

variable {X S : Scheme.{u}} (p : X ⟶ S) (U : X.Opens) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u}))

instance : (tameKernel p U ξ).Normal := normal_tameKernel_opens p U ξ

/-- **XIII 2.1.3**: the tame fundamental group `π₁^tame(U, ξ)`. -/
abbrev TameFundamentalGroup := etaleFundamentalGroup Ω ξ ⧸ tameKernel p U ξ

end Group

section Maps

variable {X S X₁ S₁ : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S₁} {t : S₁ ⟶ S}
  (sq : IsPullback g p₁ p t) {Ω Ω₁ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω₁] [IsSepClosed Ω₁]

/-- **XIII 2.1.5.2**: the map of tame fundamental groups given by a change of base. -/
noncomputable def tameMap (ξ : Spec (.of Ω) ⟶ (g ⁻¹ᵁ U : Scheme.{u})) : TameFundamentalGroup p₁ (g ⁻¹ᵁ U) ξ →* TameFundamentalGroup p U (ξ ≫ g ∣_ U) :=
  QuotientGroup.map _ _ (etaleFundamentalGroup.map Ω (g ∣_ U) ξ) (tameKernel_le_comap hY sq ξ)

lemma tameMap_mk (ξ : Spec (.of Ω) ⟶ (g ⁻¹ᵁ U : Scheme.{u})) (σ : etaleFundamentalGroup Ω ξ) :
    tameMap hY sq ξ (QuotientGroup.mk σ) = QuotientGroup.mk (etaleFundamentalGroup.map Ω (g ∣_ U) ξ σ) := rfl

/-- The map of tame fundamental groups given by a path. -/
noncomputable def tamePath {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})} {ξ₁ : Spec (.of Ω₁) ⟶ (U : Scheme.{u})} (δ : etalePaths Ω₁ Ω ξ₁ ξ) :
    TameFundamentalGroup p U ξ₁ →* TameFundamentalGroup p U ξ :=
  QuotientGroup.map _ _ δ.conjAut.toMonoidHom fun _ hγ ↦ mem_tameKernel_path δ hγ

lemma tamePath_mk {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})} {ξ₁ : Spec (.of Ω₁) ⟶ (U : Scheme.{u})} (δ : etalePaths Ω₁ Ω ξ₁ ξ) (σ : etaleFundamentalGroup Ω₁ ξ₁) :
    tamePath (p := p) δ (QuotientGroup.mk σ) = QuotientGroup.mk (δ.conjAut σ) := rfl

/-- The map given by a path is surjective. -/
lemma surjective_tamePath {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})} {ξ₁ : Spec (.of Ω₁) ⟶ (U : Scheme.{u})} (δ : etalePaths Ω₁ Ω ξ₁ ξ) :
    Function.Surjective (tamePath (p := p) δ) := fun q ↦ by
  induction q using QuotientGroup.induction_on with
  | H σ => exact ⟨QuotientGroup.mk (δ.conjAut.symm σ), congrArg QuotientGroup.mk (δ.conjAut.apply_symm_apply σ)⟩

/-- Another path changes the map by an inner automorphism. -/
lemma exists_tamePath_eq_conj {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})} {ξ₁ : Spec (.of Ω₁) ⟶ (U : Scheme.{u})} (δ δ' : etalePaths Ω₁ Ω ξ₁ ξ) :
    ∃ c : TameFundamentalGroup p U ξ, ∀ x, tamePath δ' x = c * tamePath δ x * c⁻¹ := by
  let ε : etaleFundamentalGroup Ω ξ := δ.symm ≪≫ δ'
  refine ⟨QuotientGroup.mk ε, fun x ↦ ?_⟩
  induction x using QuotientGroup.induction_on with
  | H σ =>
    have h₁ : δ'.conjAut σ = ε * δ.conjAut σ * ε⁻¹ := by
      refine Iso.ext ?_
      change δ'.inv ≫ σ.hom ≫ δ'.hom = (δ.symm ≪≫ δ').inv ≫ (δ.inv ≫ σ.hom ≫ δ.hom) ≫ (δ.symm ≪≫ δ').hom
      simp
    exact congrArg (QuotientGroup.mk (s := tameKernel p U ξ)) h₁

end Maps

section Specialization

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {k : Type u} [Field k] [IsSepClosed k] {α : A ⟶ .of k} [IsLocalHom α.hom] {X : Scheme.{u}} {f : X ⟶ Spec A}
  [IsProper f] [Smooth f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map α)) [ConnectedSpace (U : Scheme.{u})] [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u}))

omit [QuasiCompact U.ι] in
include hY in
/-- **XIII 2.10, tame**: for each connected geometric fibre `U_t` the map `π₁^tame(U_t) → π₁^tame(U)` is surjective. -/
theorem surjective_tameMap {K : Type u} [Field K] [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
    (sq₁ : IsPullback e₁ f₁ f t) [ConnectedSpace (e₁ ⁻¹ᵁ U : Scheme.{u})] {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
    (ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})) : Function.Surjective (tameMap hY sq₁ ξ₁) := fun q ↦ by
  induction q using QuotientGroup.induction_on with
  | H γ =>
    have hZ : IsPullback (e₁ ∣_ U) ((e₁ ⁻¹ᵁ U).ι ≫ f₁) (U.ι ≫ f) t := (isPullback_morphismRestrict e₁ U).paste_vert sq₁
    obtain ⟨δ, hδ⟩ := exists_inv_mul_mem_tameKernel hY ξ₁ (fun E hE ⟨σ, hσ⟩ ↦ exists_section_of_tame hY hE hZ σ hσ) γ
    exact ⟨QuotientGroup.mk δ, QuotientGroup.eq.2 hδ⟩

include hY sq₀ in
/-- **XIII 2.10, tame, the isomorphism `π₂`**: for the closed fibre, the map `π₁^tame(U₀) → π₁^tame(U)` is an isomorphism. (SGA does not suppose that `f` is smooth.) -/
theorem bijective_tameMap_closedFibre : Function.Bijective (tameMap hY sq₀ ξ) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun q hq ↦ ?_, surjective_tameMap hY sq₀ ξ⟩
  induction q using QuotientGroup.induction_on with
  | H γ =>
    refine (QuotientGroup.eq_one_iff γ).2 ?_
    have h₁ : etaleFundamentalGroup.map Ω (e₀ ∣_ U) ξ γ ∈ tameKernel f U (ξ ≫ e₀ ∣_ U) := (QuotientGroup.eq_one_iff (etaleFundamentalGroup.map Ω (e₀ ∣_ U) ξ γ)).1 hq
    rw [tameKernel_eq_comap_closedFibre hY sq₀ ξ]
    exact h₁

variable {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec A} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
  (sq₁ : IsPullback e₁ f₁ f t) {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
  (ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})) (δ : etalePaths Ω₁ Ω (ξ₁ ≫ e₁ ∣_ U) (ξ ≫ e₀ ∣_ U))

/-- **XIII 2.10, the specialization map** `π = π₂⁻¹ π₁₂ π₁ : π₁^tame(U_{s₁}) → π₁^tame(U_{s₂})`. Here `A` is the strict localization of the base at `s₂`, `U` is the complement of a
divisor with normal crossings in a proper smooth scheme `X` over `A`, `U₀` is its geometric closed fibre, and `U₁` is another geometric fibre. The class of paths `π₁₂` is given by
an isomorphism `δ` of fibre functors; one exists (`etalePaths.nonempty`). (SGA does not suppose that `f` is smooth. SGA does not say that the fibres are connected, but this is
needed for the fundamental groups.) -/
noncomputable def tameSpecializationMap : TameFundamentalGroup f₁ (e₁ ⁻¹ᵁ U) ξ₁ →* TameFundamentalGroup f₀ (e₀ ⁻¹ᵁ U) ξ :=
  (MulEquiv.ofBijective _ (bijective_tameMap_closedFibre hY sq₀ ξ)).symm.toMonoidHom.comp ((tamePath δ).comp (tameMap hY sq₁ ξ₁))

/-- The specialization map is the only map that gives `π₁₂ π₁` after the isomorphism `π₂`. -/
theorem tameMap_tameSpecializationMap (x : TameFundamentalGroup f₁ (e₁ ⁻¹ᵁ U) ξ₁) :
    tameMap hY sq₀ ξ (tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ x) = tamePath δ (tameMap hY sq₁ ξ₁ x) :=
  (MulEquiv.ofBijective _ (bijective_tameMap_closedFibre hY sq₀ ξ)).apply_symm_apply _

/-- XIII 2.10: another path changes the specialization map by an inner automorphism of `π₁^tame(U_{s₂})`. -/
theorem exists_tameSpecializationMap_eq_conj (δ' : etalePaths Ω₁ Ω (ξ₁ ≫ e₁ ∣_ U) (ξ ≫ e₀ ∣_ U)) :
    ∃ c : TameFundamentalGroup f₀ (e₀ ⁻¹ᵁ U) ξ, ∀ x, tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ' x = c * tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ x * c⁻¹ := by
  have hb := bijective_tameMap_closedFibre hY sq₀ ξ
  obtain ⟨c, hc⟩ := exists_tamePath_eq_conj (p := f) δ δ'
  obtain ⟨d, rfl⟩ := hb.2 c
  refine ⟨d, fun x ↦ hb.1 ?_⟩
  rw [tameMap_tameSpecializationMap, map_mul, map_mul, map_inv, tameMap_tameSpecializationMap, hc]

/-- The specialization map of tame fundamental groups is surjective (this is used in the proof of XIII 2.12). -/
theorem surjective_tameSpecializationMap [IsSepClosed K] [ConnectedSpace (e₁ ⁻¹ᵁ U : Scheme.{u})] :
    Function.Surjective (tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ) := by
  have h₁ := (MulEquiv.ofBijective _ (bijective_tameMap_closedFibre hY sq₀ ξ)).symm.surjective
  exact h₁.comp ((surjective_tamePath δ).comp (surjective_tameMap hY sq₁ ξ₁))

end Specialization

end SGA.SGA1.ExposeXIII
