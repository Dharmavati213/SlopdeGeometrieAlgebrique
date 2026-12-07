/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.InertiaSpecializationBranches
import SGA.SGA1.ExposeXIII.InertiaSpecializationLe
import SGA.SGA1.ExposeXIII.TameSpecializationMap

/-!
# SGA 1, Exposé XIII, 2.11, corrected: the specialization map and the inertia groups

Let `X` be proper and smooth over a strictly henselian local ring, and `U` the complement of a divisor with normal crossings. Let `y₁` be a geometric point of a geometric fibre
`X₁`, and `y₂` a geometric point of the geometric closed fibre `X₀`. Suppose that the image of `y₁` in `X` is a generization of the image of `y₂`, and that the same branches of
the divisor pass through both points.

* `exists_isInertiaSubgroupAt_map_sup`: modulo the kernel of `π₁(U) → π₁^tame(U)`, the image of an inertia group at `y₁` is an inertia group at `y₂`.
* `isTameInertiaSubgroupAt_map_tameSpecializationMap`: the specialization map `π₁^tame(U₁) → π₁^tame(U₀)` sends the inertia groups at `y₁` onto inertia groups at `y₂`.

SGA does not ask that the same branches pass through both points. Without this, the statement is false (see `SGA.SGA1.ExposeXIII.InertiaSpecializationLe`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing PreGaloisCategory
open scoped Pointwise
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV LoopInertia

section Iso

variable {X : Scheme.{u}} {U : X.Opens} {Ω₀ Ω : Type u} [Field Ω₀] [IsSepClosed Ω₀] [Field Ω] [IsSepClosed Ω] {xb : Spec (.of Ω₀) ⟶ X} {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})}
  {T : Scheme.{u}} {c : T ⟶ (U : Scheme.{u})} {d : T ⟶ Spec xb.strictLocalization}

omit [IsSepClosed Ω] in
/-- The image of a fundamental group does not change under an isomorphism. -/
lemma exists_path_map_range_iso {T₁ T₂ : Scheme.{u}} [ConnectedSpace T₁] [ConnectedSpace T₂] (j : T₁ ⟶ T₂) [IsIso j] (c : T₂ ⟶ (U : Scheme.{u})) {Ω' : Type u} [Field Ω']
    [IsSepClosed Ω'] (η : Spec (.of Ω') ⟶ T₁) (γ : etalePaths Ω' Ω (η ≫ j ≫ c) ξ) : ∃ γ' : etalePaths Ω' Ω ((η ≫ j) ≫ c) ξ,
      (etaleFundamentalGroup.map Ω' (j ≫ c) η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω γ).toMonoidHom =
        (etaleFundamentalGroup.map Ω' c (η ≫ j)).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω γ').toMonoidHom := by
  obtain ⟨γ₁, hγ₁⟩ := exists_map_range_map_comp j c η (η ≫ j) (Iso.refl _)
  have h₁ : ((etaleFundamentalGroup.map Ω' j η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl _)).toMonoidHom) = ⊤ := by
    rw [MonoidHom.range_eq_top.2 (surjective_map_of_isIso j η), ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' _).surjective
  rw [h₁, ← MonoidHom.range_eq_map] at hγ₁
  refine ⟨γ₁.symm ≪≫ γ, ?_⟩
  rw [hγ₁, map_continuousMulEquivOfPath_trans, Iso.self_symm_id_assoc]

/-- Inertia subgroups may be computed on any scheme that represents the fibre product of `U` with the strict localization. -/
theorem isInertiaSubgroupAt_iff_of_isPullback [ConnectedSpace T] (hT : IsPullback c d U.ι xb.fromSpecStrictLocalization) (H : Subgroup (etaleFundamentalGroup Ω ξ)) :
    IsInertiaSubgroupAt U xb ξ H ↔ ∃ (Ω' : Type u) (_ : Field Ω') (_ : IsSepClosed Ω') (η : Spec (.of Ω') ⟶ T) (γ : etalePaths Ω' Ω (η ≫ c) ξ),
      H = (etaleFundamentalGroup.map Ω' c η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω γ).toMonoidHom := by
  let j := hT.isoPullback
  have hj : j.hom ≫ pullback.fst U.ι xb.fromSpecStrictLocalization = c := hT.isoPullback_hom_fst
  have hj' : j.inv ≫ c = pullback.fst U.ι xb.fromSpecStrictLocalization := hT.isoPullback_inv_fst
  have hconn : ConnectedSpace ↥(pullback U.ι xb.fromSpecStrictLocalization) := Scheme.connectedSpace_of_iso j.symm
  constructor
  · rintro ⟨Ω', i₁, i₂, η, γ, rfl⟩
    revert γ
    rw [← hj']
    intro γ
    obtain ⟨γ', hγ'⟩ := exists_path_map_range_iso j.inv c η γ
    exact ⟨Ω', i₁, i₂, η ≫ j.inv, γ', hγ'⟩
  · rintro ⟨Ω', i₁, i₂, η, γ, rfl⟩
    revert γ
    rw [← hj]
    intro γ
    obtain ⟨γ', hγ'⟩ := exists_path_map_range_iso j.hom _ η γ
    exact ⟨Ω', i₁, i₂, η ≫ j.hom, γ', hγ'⟩

end Iso

section Chart

variable {X S : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) {W : Scheme.{u}} (v : W ⟶ X) [Etale v] {Ω₂ : Type u} [Field Ω₂]
  [IsSepClosed Ω₂] (w : Spec (.of Ω₂) ⟶ W) {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)} (hfU : v ⁻¹' (U : Set X)ᶜ = ⋃ i, W.zeroLocus {f i})

omit [Etale v] [IsSepClosed Ω₂] in
include hfU in
lemma mem_complementOpens_iff_mem (z : Spec w.strictLocalization) : z ∈ complementOpens w f ↔ v (w.fromSpecStrictLocalization z) ∈ U := by
  have h₁ : w.fromSpecStrictLocalization z ∈ v ⁻¹' (U : Set X)ᶜ ↔ w.fromSpecStrictLocalization z ∈ ⋃ i, W.zeroLocus {f i} := by rw [hfU]
  have h₂ : z ∈ ((complementOpens w f : Set (Spec w.strictLocalization)))ᶜ ↔ w.fromSpecStrictLocalization z ∈ ⋃ i, W.zeroLocus {f i} := by
    rw [coe_complementOpens_compl]
    rfl
  exact not_iff_not.1 (h₂.trans h₁.symm)

/-- The map `Ū ⟶ U`, for a chart `W` étale over `X`. -/
noncomputable def complementChart : (complementOpens w f : Scheme.{u}) ⟶ (U : Scheme.{u}) :=
  IsOpenImmersion.lift U.ι ((complementOpens w f).ι ≫ w.fromSpecStrictLocalization ≫ v) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact (mem_complementOpens_iff_mem v w hfU _).1 z.2)

omit [Etale v] [IsSepClosed Ω₂] in
lemma complementChart_ι : complementChart v w hfU ≫ U.ι = (complementOpens w f).ι ≫ w.fromSpecStrictLocalization ≫ v := IsOpenImmersion.lift_fac _ _ _

/-- An open part which is the inverse image of `U` is a fibre product. -/
lemma isPullback_of_eq_preimage {X Z : Scheme.{u}} {k : Z ⟶ X} {U : X.Opens} {O : Z.Opens} (hO : O = k ⁻¹ᵁ U) {c : (O : Scheme.{u}) ⟶ (U : Scheme.{u})}
    (hc : c ≫ U.ι = O.ι ≫ k) : IsPullback c O.ι U.ι k := by
  subst hO
  obtain rfl : c = k ∣_ U := by rw [← cancel_mono U.ι, hc, morphismRestrict_ι]
  exact isPullback_morphismRestrict k U

omit [IsSepClosed Ω₂] in
/-- `Ū` is the fibre product of `U` with the strict localization of `X`. -/
theorem isPullback_complementChart : IsPullback (complementChart v w hfU) ((complementOpens w f).ι ≫ v.strictLocalizationMap w) U.ι
    (w ≫ v).fromSpecStrictLocalization := by
  have h₁ : v.strictLocalizationMap w ≫ (w ≫ v).fromSpecStrictLocalization = w.fromSpecStrictLocalization ≫ v := by
    rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  have hO : complementOpens w f = (w.fromSpecStrictLocalization ≫ v) ⁻¹ᵁ U := by
    ext z
    exact mem_complementOpens_iff_mem v w hfU z
  have h₂ : IsPullback (complementChart v w hfU) (complementOpens w f).ι U.ι (w.fromSpecStrictLocalization ≫ v) :=
    isPullback_of_eq_preimage hO (complementChart_ι v w hfU)
  have h₃ : IsPullback (v.strictLocalizationMap w) (w.fromSpecStrictLocalization ≫ v) (w ≫ v).fromSpecStrictLocalization (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
  have h₄ := h₂.paste_vert h₃.flip
  rwa [Category.comp_id] at h₄

omit [IsSepClosed Ω₂] in
include hY in
/-- A tame covering of `U` is tame on `Ū`. -/
theorem tameKernel_complementChart_le {Ω : Type u} [Field Ω] [IsSepClosed Ω] (η : Spec (.of Ω) ⟶ (complementOpens w f : Scheme.{u})) :
    tameKernel (w.fromSpecStrictLocalization ≫ v ≫ p) (complementOpens w f) η ≤
      (tameKernel p U (η ≫ complementChart v w hfU)).comap (etaleFundamentalGroup.map Ω (complementChart v w hfU) η) := by
  intro γ hγ
  rw [Subgroup.mem_comap, tameKernel]
  simp only [Subgroup.mem_iInf]
  intro E hE e
  let c := complementChart v w hfU
  have hfin : IsFinite (fEtObj E).hom := E.prop.1
  have hcov: IsTamelyRamifiedCovering (w.fromSpecStrictLocalization ≫ v ≫ p) ((complementOpens w f : Set (Spec w.strictLocalization)))ᶜ (complementOpens w f)
      (fEtObj ((FEt.pullback c).obj E)) := by
    have h₁ : IsTamelyRamifiedSheaf ((w.fromSpecStrictLocalization ≫ v) ≫ p) ((w.fromSpecStrictLocalization ≫ v) ⁻¹' (U : Set X)ᶜ) (complementOpens w f)
        ((etalePullback c).obj ((etaleYoneda _).obj (fEtObj E))) :=
      IsTamelyRamifiedSheaf.of_weaklyEtale hY (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)) hE _ c
        (complementChart_ι v w hfU)
    refine (h₁.congr (Category.assoc _ _ _) ?_).of_iso (Scheme.etalePullbackYonedaIso c (fEtObj E) ≪≫ (etaleYoneda _).mapIso (fEtObjPullbackIso c E))
    ext z
    exact (not_congr (mem_complementOpens_iff_mem v w hfU z)).symm
  let H := FEt.pullback c
  let u := fiberPullbackIso c η
  obtain ⟨e', rfl⟩ := (fiberEquiv H u E).surjective e
  have h₁ : γ • e' = e' := tameKernel_le_stabilizer _ (complementOpens w f) η _ hcov e' hγ
  exact (fiberEquiv_smul H u γ e').symm.trans (congrArg _ h₁)

end Chart

section Main

variable {X X' S S' : Scheme.{u}} (e : X' ⟶ X) {p : X ⟶ S} {p' : X' ⟶ S'} {U : X.Opens} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) {W W' : Scheme.{u}} (v : W ⟶ X)
  [Etale v] (v' : W' ⟶ X') [Etale v'] (eW : W' ⟶ W) (comm : v' ≫ e = eW ≫ v) {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
  (w' : Spec (.of Ω₁) ⟶ W') (w : Spec (.of Ω₂) ⟶ W) (hs : (w' ≫ eW).imagePoint ⤳ w.imagePoint) {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
  (hf : IsStrictNormalCrossings (v ≫ p) f) (hf' : IsStrictNormalCrossings (v' ≫ p') (pullbackFunctions eW f))
  (hfU : v ⁻¹' (U : Set X)ᶜ = ⋃ i, W.zeroLocus {f i}) (hw : w.imagePoint ∈ ⋃ i, W.zeroLocus {f i})
  (hI : ∀ i, w'.imagePoint ∈ W'.zeroLocus {pullbackFunctions eW f i} ↔ w.imagePoint ∈ W.zeroLocus {f i})

include hY comm hs hf hf' hfU hw hI in
/-- **XIII 2.11, corrected, for inertia groups**: let `e : X' ⟶ X` be a morphism, for instance the inclusion of a geometric fibre. Let `w'` be a geometric point of a scheme `W'`
étale over `X'`, and `w` a geometric point of a scheme `W` étale over `X`, on which the divisor has strictly normal crossings, defined by functions `fᵢ`. Suppose that the image of
`w'` is a generization of the point of `w`, and that the same `fᵢ` vanish at both points. Then the image in `π₁(U)` of each inertia group of `π₁(U')` at the point of `w'` is
contained in an inertia group of `π₁(U)` at the point of `w`, and both have the same image in `π₁^tame(U)`.

SGA does not ask that the same `fᵢ` vanish at both points. -/
theorem exists_isInertiaSubgroupAt_map_sup {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})}
    {H' : Subgroup (etaleFundamentalGroup Ω ξ')} (hH' : IsInertiaSubgroupAt (e ⁻¹ᵁ U) (w' ≫ v') ξ' H') :
    ∃ H, IsInertiaSubgroupAt U (w ≫ v) (ξ' ≫ e ∣_ U) H ∧ H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ') ≤ H ∧
      H ≤ H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ') ⊔ tameKernel p U (ξ' ≫ e ∣_ U) := by
  obtain ⟨z, hz⟩ := exists_lift_strictLocalization_of_specializes (w' ≫ eW) w hs
  obtain ⟨h, hh⟩ := exists_hom_strictLocalization eW w' w z hz
  have hfU' : v' ⁻¹' ((e ⁻¹ᵁ U : X'.Opens) : Set X')ᶜ = ⋃ i, W'.zeroLocus {pullbackFunctions eW f i} := by
    ext y
    have h₁ : e (v' y) = v (eW y) := congr($comm y)
    have h₂ : v (eW y) ∈ (U : Set X)ᶜ ↔ eW y ∈ ⋃ i, W.zeroLocus {f i} := by
      rw [← hfU]
      rfl
    change e (v' y) ∈ (U : Set X)ᶜ ↔ _
    rw [h₁, h₂, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun i ↦ (mem_zeroLocus_appTop_iff (f i) y).symm
  have hw' : w'.imagePoint ∈ ⋃ i, W'.zeroLocus {pullbackFunctions eW f i} := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
    exact Set.mem_iUnion.2 ⟨i, (hI i).2 hi⟩
  have hc := connectedSpace_complementOpens w hf hw
  have hc' := connectedSpace_complementOpens w' hf' hw'
  let c := complementChart v w hfU
  let c' := complementChart v' w' hfU'
  let q := complementMapOfHom eW w' w h hh f
  have hq : q ≫ (complementOpens w f).ι = (complementOpens w' (pullbackFunctions eW f)).ι ≫ h := complementMapOfHom_ι eW w' w h hh f
  have hcq : c' ≫ e ∣_ U = q ≫ c := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, complementChart_ι, reassoc_of% hq, reassoc_of% hh, ← comm,
      ← Category.assoc, complementChart_ι, Category.assoc, Category.assoc]
  obtain ⟨Ω', i₁, i₂, η, γ, rfl⟩ := (isInertiaSubgroupAt_iff_of_isPullback (isPullback_complementChart v' w' hfU') H').1 hH'
  obtain ⟨γ', hγ'⟩ := exists_map_range_map_comp c' (e ∣_ U) η ξ' γ
  rw [hγ']
  clear hγ' hH'
  revert γ'
  rw [hcq]
  intro γ'
  obtain ⟨γ'', hγ''⟩ := exists_map_range_map_comp q c η (η ≫ q) (Iso.refl _)
  let δ : etalePaths Ω' Ω ((η ≫ q) ≫ c) (ξ' ≫ e ∣_ U) := γ''.symm ≪≫ γ'
  have h₀ : (etaleFundamentalGroup.map Ω' (q ≫ c) η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω γ').toMonoidHom =
      (((etaleFundamentalGroup.map Ω' q η).range).map (etaleFundamentalGroup.map Ω' c (η ≫ q))).map
        (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω δ).toMonoidHom := by
    have h₁ : ((etaleFundamentalGroup.map Ω' q η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl ((FEt.fiber Ω' (η ≫ q))))).toMonoidHom) =
        (etaleFundamentalGroup.map Ω' q η).range := by
      ext σ
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have h₂ : etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl (FEt.fiber Ω' (η ≫ q))) τ = τ := by
          refine Iso.ext ?_
          change 𝟙 _ ≫ τ.hom ≫ 𝟙 _ = τ.hom
          rw [Category.id_comp, Category.comp_id]
        change etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl (FEt.fiber Ω' (η ≫ q))) τ ∈ _
        rw [h₂]
        exact hτ
      · intro hσ
        refine ⟨σ, hσ, ?_⟩
        refine Iso.ext ?_
        change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
        rw [Category.id_comp, Category.comp_id]
    rw [h₁] at hγ''
    rw [hγ'', map_continuousMulEquivOfPath_trans, Iso.self_symm_id_assoc]
  rw [h₀]
  refine ⟨(etaleFundamentalGroup.map Ω' c (η ≫ q)).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω δ).toMonoidHom,
    (isInertiaSubgroupAt_iff_of_isPullback (isPullback_complementChart v w hfU) _).2 ⟨Ω', i₁, i₂, η ≫ q, δ, rfl⟩,
    Subgroup.map_mono (Subgroup.map_le_range _ _), ?_⟩
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_map_mem_tameKernel_of_same_branches eW w' w h hh f hf hf' hw hI η σ
  let φ := etaleFundamentalGroup.map Ω' c (η ≫ q)
  let ψ := etaleFundamentalGroup.map Ω' q η
  let P := etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω δ
  have h₁ : φ ((ψ τ)⁻¹ * σ) ∈ tameKernel p U ((η ≫ q) ≫ c) := tameKernel_complementChart_le hY v w hfU (η ≫ q) hτ
  have h₂ : P (φ ((ψ τ)⁻¹ * σ)) ∈ tameKernel p U (ξ' ≫ e ∣_ U) := mem_tameKernel_path δ h₁
  have h₃ : P (φ σ) = P (φ (ψ τ)) * P (φ ((ψ τ)⁻¹ * σ)) := by
    rw [← map_mul, ← map_mul, mul_inv_cancel_left]
  change P (φ σ) ∈ _
  rw [h₃]
  exact Subgroup.mul_mem_sup ⟨φ (ψ τ), ⟨ψ τ, ⟨τ, rfl⟩, rfl⟩, rfl⟩ h₂

end Main

section Specialization

/-- XIII 2.11: an inertia subgroup of `π₁^tame(U)` at a geometric point is the image of an inertia subgroup of `π₁(U)`. -/
def IsTameInertiaSubgroupAt {X S : Scheme.{u}} (p : X ⟶ S) (U : X.Opens) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (xb : Spec (.of Ω₀) ⟶ X) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})) (I : Subgroup (TameFundamentalGroup p U ξ)) : Prop :=
  ∃ H, IsInertiaSubgroupAt U xb ξ H ∧ I = H.map (QuotientGroup.mk' (tameKernel p U ξ))

lemma map_conj_smul {G G' : Type*} [Group G] [Group G'] (φ : G →* G') (g : G) (B : Subgroup G) : (MulAut.conj g • B).map φ = MulAut.conj (φ g) • B.map φ := by
  rw [Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {k : Type u} [Field k] [IsSepClosed k] {α : A ⟶ .of k} [IsLocalHom α.hom] {X : Scheme.{u}} {f : X ⟶ Spec A}
  [IsProper f] [Smooth f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map α)) [ConnectedSpace (U : Scheme.{u})] [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec A} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
  (sq₁ : IsPullback e₁ f₁ f t) {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
  (ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})) (δ : etalePaths Ω₁ Ω (ξ₁ ≫ e₁ ∣_ U) (ξ ≫ e₀ ∣_ U))

omit [IsStrictlyHenselian A] [IsProper f] [Smooth f] [QuasiCompact U.ι] [ConnectedSpace (U : Scheme.{u})] in
/-- The image of an inertia group in the tame fundamental group, after a change of base. -/
theorem exists_isInertiaSubgroupAt_map_tameMap {S₁ : Scheme.{u}} {t : S₁ ⟶ Spec A} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ S₁} (sq₁ : IsPullback e₁ f₁ f t)
    {W : Scheme.{u}} (v : W ⟶ X) [Etale v] {ι : Type} [Finite ι] {g : ι → Γ(W, ⊤)} (hg : IsStrictNormalCrossings (v ≫ f) g)
    (hgU : v ⁻¹' (U : Set X)ᶜ = ⋃ i, W.zeroLocus {g i}) {K₁ K₂ : Type u} [Field K₁] [IsAlgClosed K₁] [Field K₂] [IsSepClosed K₂] (y₁ : Spec (.of K₁) ⟶ X₁)
    (w₁ : Spec (.of K₁) ⟶ W) (hw₁ : w₁ ≫ v = y₁ ≫ e₁) (w₂ : Spec (.of K₂) ⟶ W) (hs : w₁.imagePoint ⤳ w₂.imagePoint) (hw₂ : w₂.imagePoint ∈ ⋃ i, W.zeroLocus {g i})
    (hI : ∀ i, w₁.imagePoint ∈ W.zeroLocus {g i} ↔ w₂.imagePoint ∈ W.zeroLocus {g i}) {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁]
    {ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})} {H' : Subgroup (etaleFundamentalGroup Ω₁ ξ₁)} (hH' : IsInertiaSubgroupAt (e₁ ⁻¹ᵁ U) y₁ ξ₁ H') :
    ∃ H, IsInertiaSubgroupAt U (w₂ ≫ v) (ξ₁ ≫ e₁ ∣_ U) H ∧
      (H'.map (QuotientGroup.mk' (tameKernel f₁ (e₁ ⁻¹ᵁ U) ξ₁))).map (tameMap hY sq₁ ξ₁) = H.map (QuotientGroup.mk' (tameKernel f U (ξ₁ ≫ e₁ ∣_ U))) := by
  let v' := pullback.fst e₁ v
  let eW := pullback.snd e₁ v
  let w' : Spec (.of K₁) ⟶ pullback e₁ v := pullback.lift y₁ w₁ hw₁.symm
  have h₁ : w' ≫ v' = y₁ := pullback.lift_fst _ _ _
  have h₂ : w' ≫ eW = w₁ := pullback.lift_snd _ _ _
  have hf' : IsStrictNormalCrossings (v' ≫ f₁) (pullbackFunctions eW g) :=
    hg.of_isPullback ((IsPullback.of_hasPullback e₁ v).flip.paste_vert sq₁)
  have hp : w₁.imagePoint = eW w'.imagePoint := by
    rw [← h₂]
    exact Scheme.Hom.comp_apply _ _ _
  rw [← h₁] at hH'
  obtain ⟨H, hH, hle, hge⟩ := exists_isInertiaSubgroupAt_map_sup e₁ hY v v' eW pullback.condition w' w₂ (by rwa [h₂]) hg hf' hgU hw₂ (fun i ↦ by
    rw [← hI i, hp]
    exact mem_zeroLocus_appTop_iff (g i) _) hH'
  refine ⟨H, hH, le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨_, hle ⟨σ, hσ, rfl⟩, rfl⟩
  · refine (Subgroup.map_mono hge).trans ?_
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩

include hY in
/-- **XIII 2.11, corrected**: let `X` be proper and smooth over a strictly henselian local ring, `U` the complement of a divisor with normal crossings, `X₁` a geometric fibre and
`X₀` the geometric closed fibre. Let `y₁` be a geometric point of `X₁` and `y₂` a geometric point of `X₀`. Suppose that, on some scheme `W` étale over `X`, the divisor has strictly
normal crossings, defined by functions `gᵢ`; that `y₁` and `y₂` lift to points `w₁` and `w₂` of `W`, and `w₁` is a generization of `w₂`; and that the same `gᵢ` vanish at both
points. Then the specialization map `π₁^tame(U₁) → π₁^tame(U₀)` sends each inertia group at `y₁` onto an inertia group at `y₂`.

Differences from SGA: SGA does not ask that the same `gᵢ` vanish at both points; without this, the statement is false. Here `f` is smooth, because the specialization map is
defined for smooth `f` only. The fibres are connected, as they must be for the fundamental groups. -/
theorem isTameInertiaSubgroupAt_map_tameSpecializationMap {W : Scheme.{u}} (v : W ⟶ X) [Etale v] {ι : Type} [Finite ι] {g : ι → Γ(W, ⊤)}
    (hg : IsStrictNormalCrossings (v ≫ f) g) (hgU : v ⁻¹' (U : Set X)ᶜ = ⋃ i, W.zeroLocus {g i}) {K₁ K₂ : Type u} [Field K₁] [IsAlgClosed K₁] [Field K₂] [IsAlgClosed K₂]
    (y₁ : Spec (.of K₁) ⟶ X₁) (y₂ : Spec (.of K₂) ⟶ X₀) (w₁ : Spec (.of K₁) ⟶ W) (hw₁ : w₁ ≫ v = y₁ ≫ e₁) (w₂ : Spec (.of K₂) ⟶ W) (hw₂ : w₂ ≫ v = y₂ ≫ e₀)
    (hs : w₁.imagePoint ⤳ w₂.imagePoint) (hw : w₂.imagePoint ∈ ⋃ i, W.zeroLocus {g i})
    (hI : ∀ i, w₁.imagePoint ∈ W.zeroLocus {g i} ↔ w₂.imagePoint ∈ W.zeroLocus {g i}) {I : Subgroup (TameFundamentalGroup f₁ (e₁ ⁻¹ᵁ U) ξ₁)}
    (hI₁ : IsTameInertiaSubgroupAt f₁ (e₁ ⁻¹ᵁ U) y₁ ξ₁ I) :
    IsTameInertiaSubgroupAt f₀ (e₀ ⁻¹ᵁ U) y₂ ξ (I.map (tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ)) := by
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
  have hb := bijective_tameMap_closedFibre hY sq₀ ξ
  obtain ⟨d, hd⟩ := hb.2 (QuotientGroup.mk c)
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
  refine ⟨_, hH₂.conj d, ?_⟩
  refine Subgroup.map_injective hb.1 ?_
  have h₁ : ((H₁.map (QuotientGroup.mk' (tameKernel f₁ (e₁ ⁻¹ᵁ U) ξ₁))).map (tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ)).map (tameMap hY sq₀ ξ) =
      ((H₁.map (QuotientGroup.mk' (tameKernel f₁ (e₁ ⁻¹ᵁ U) ξ₁))).map (tameMap hY sq₁ ξ₁)).map (tamePath δ) := by
    refine (Subgroup.map_map _ _ _).trans (Eq.trans ?_ (Subgroup.map_map _ _ _).symm)
    exact congrArg (fun φ ↦ Subgroup.map φ _) (MonoidHom.ext fun x ↦ tameMap_tameSpecializationMap hY sq₀ ξ sq₁ ξ₁ δ x)
  have h₂ : (H.map (QuotientGroup.mk' (tameKernel f U (ξ₁ ≫ e₁ ∣_ U)))).map (tamePath δ) =
      (H.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω δ).toMonoidHom).map (QuotientGroup.mk' (tameKernel f U (ξ ≫ e₀ ∣_ U))) := by
    rw [Subgroup.map_map, Subgroup.map_map]
    rfl
  have h₃ : ((MulAut.conj d • H₂).map (QuotientGroup.mk' (tameKernel f₀ (e₀ ⁻¹ᵁ U) ξ))).map (tameMap hY sq₀ ξ) =
      (MulAut.conj c • H₃).map (QuotientGroup.mk' (tameKernel f U (ξ ≫ e₀ ∣_ U))) := by
    rw [map_conj_smul, map_conj_smul, map_conj_smul, hH₃']
    exact congrArg (fun a ↦ MulAut.conj a • _) hd
  rw [h₁, hH', h₂, ← hc, h₃]

end Specialization

end SGA.SGA1.ExposeXIII
