/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.AffineLineScalarExtension
import SGA.SGA1.ExposeXIII.CurveInertiaBaseChange
import SGA.SGA1.ExposeXIII.KunnethCharZero

/-!
# SGA 1, XIII.2.12 in characteristic 0 and extensions of the base field

Let `k ⊆ K` be algebraically closed fields of characteristic `0`, `X` a normal curve over `k`, and
`U` the complement of finitely many points of `X(k)`.

* `tameCurvePrimeToPConclusion_iff_of_isPullback`: the conclusion of XIII.2.12 holds for `U` if and
  only if it holds for the base change of `U` to `K`.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open scoped Pointwise

namespace SGA.SGA1.ExposeXIII

open ExposeXII ExposeV LoopInertia AffineLineChart

attribute [local instance] SchemePoints.sectionsAlgebra

section Group

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The closure of a conjugate, modulo a normal subgroup. -/
lemma topologicalClosure_conj_sup (A N : Subgroup Γ) [N.Normal] (g : Γ) :
    (MulAut.conj g • A ⊔ N).topologicalClosure =
      (A ⊔ N).topologicalClosure.map (MulAut.conj g).toMonoidHom := by
  let ψ : Γ ≃ₜ* Γ :=
    { toMulEquiv := MulAut.conj g
      continuous_toFun := by
        change Continuous fun x ↦ g * x * g⁻¹
        fun_prop
      continuous_invFun := by
        change Continuous fun x ↦ g⁻¹ * x * g
        fun_prop }
  have h := map_topologicalClosure_of_continuousMulEquiv ψ (A ⊔ N)
  have hN : N.map (ψ : Γ →* Γ) = N := Subgroup.Normal.conj_smul_eq_self g N
  rw [Subgroup.map_sup, hN] at h
  exact h.symm

/-- Move a conjugation to the other side. -/
lemma topologicalClosure_conj_inv_sup {A B N : Subgroup Γ} [N.Normal] {g : Γ}
    (h : (MulAut.conj g • A ⊔ N).topologicalClosure = (B ⊔ N).topologicalClosure) :
    (MulAut.conj g⁻¹ • B ⊔ N).topologicalClosure = (A ⊔ N).topologicalClosure := by
  rw [topologicalClosure_conj_sup, ← h, topologicalClosure_conj_sup, Subgroup.map_map]
  convert Subgroup.map_id _
  ext x
  simp [mul_assoc]

end Group

section Fibre

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{u}}
  [X.Over (Spec (.of k))] [X'.Over (Spec (.of K))] {e : X' ⟶ X}
  (sq : IsPullback e (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  (x : SchemePoints k X) (x' : SchemePoints K X')
  (hx : x'.1 ≫ e = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x.1)

include sq hx in
/-- There is only one point over a rational point, after an extension of the base field. -/
lemma eq_pt_of_apply_eq {y : X'} (hy : e y = x.pt) : y = x'.pt := by
  obtain ⟨V, hV, hxV⟩ := SchemePoints.exists_isAffineOpen_mem x
  obtain ⟨φ, hφ⟩ := SchemePoints.exists_chart_eq hV x hxV
  have : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  have : IsAffineHom e := MorphismProperty.of_isPullback sq.flip this
  have hV' : IsAffineOpen (e ⁻¹ᵁ V) := hV.preimage e
  have hxV' : x'.pt ∈ e ⁻¹ᵁ V := by
    change e x'.pt ∈ V
    rw [apply_pt_eq x x' hx]
    exact hxV
  have hyV' : y ∈ e ⁻¹ᵁ V := by
    change e y ∈ V
    rw [hy]
    exact hxV
  obtain ⟨φ', hφ'⟩ := SchemePoints.exists_chart_eq hV' x' hxV'
  let p := hV'.primeIdealOf ⟨y, hyV'⟩
  have hp : hV'.fromSpec p = y := hV'.fromSpec_primeIdealOf _
  have hcomap : PrimeSpectrum.comap (e.appLE V (e ⁻¹ᵁ V) le_rfl).hom p =
      hV.primeIdealOf ⟨x.pt, hxV⟩ := by
    apply hV.fromSpec.injective
    rw [hV.fromSpec_primeIdealOf]
    have h1 : (Spec.map (e.appLE V (e ⁻¹ᵁ V) le_rfl) ≫ hV.fromSpec) p =
        (hV'.fromSpec ≫ e) p := by
      rw [IsAffineOpen.SpecMap_appLE_fromSpec e hV hV' le_rfl]
    refine ((Scheme.Hom.comp_apply _ hV.fromSpec _).symm.trans h1).trans ?_
    exact (Scheme.Hom.comp_apply hV'.fromSpec e _).trans ((congrArg e hp).trans hy)
  have hle : Points.ker φ' ≤ p.asIdeal := by
    rw [ker_eq_map_ker sq hV hV' le_rfl x x' hx φ hφ φ' hφ', Ideal.map_le_iff_le_comap]
    have h2 := congrArg PrimeSpectrum.asIdeal hcomap
    rw [primeIdealOf_chart hV φ x.pt hxV (by rw [hφ])] at h2
    exact h2.symm.le
  have heq : Points.ker φ' = p.asIdeal :=
    (inferInstance : (Points.ker φ').IsMaximal).eq_of_le p.isPrime.ne_top hle
  have heq' : hV'.primeIdealOf ⟨x'.pt, hxV'⟩ = p := by
    refine PrimeSpectrum.ext ?_
    rw [primeIdealOf_chart hV' φ' x'.pt hxV' (by rw [hφ']), heq]
  rw [← hp, ← heq', hV'.fromSpec_primeIdealOf]

omit hx x x' in
include sq in
/-- The complement of rational points, after an extension of the base field. -/
lemma preimage_eq_compl_range {n : ℕ} {x : Fin n → SchemePoints k X}
    {x' : Fin n → SchemePoints K X'}
    (hx : ∀ j, (x' j).1 ≫ e = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ (x j).1)
    {U : X.Opens} (hU : (U : Set X) = (Set.range fun j ↦ (x j).pt)ᶜ) :
    ((e ⁻¹ᵁ U : X'.Opens) : Set X') = (Set.range fun j ↦ (x' j).pt)ᶜ := by
  ext y
  have h1 : y ∈ ((e ⁻¹ᵁ U : X'.Opens) : Set X') ↔ e y ∈ (U : Set X) := Iff.rfl
  rw [h1, hU, Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (eq_pt_of_apply_eq sq (x j) (x' j) (hx j) hj.symm).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, (apply_pt_eq (x j) (x' j) (hx j)).symm⟩

end Fibre

section Curve

variable {k K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K]
  [Algebra k K] {X X' : Scheme.{u}} [X.Over (Spec (.of k))] [X'.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
  [QuasiSeparated (X ↘ Spec (.of k))] [IsIntegral X] [IsIntegral X'] {e : X' ⟶ X}
  (sq : IsPullback e (X' ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (hX : ExposeI.IsNormalScheme X) {n : ℕ}
  (x : Fin n → SchemePoints k X) (x' : Fin n → SchemePoints K X')
  (hx : ∀ j, (x' j).1 ≫ e = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ (x j).1)
  (hinj : Function.Injective fun j ↦ (x j).pt)
  (hdom : ∀ j, IsDomain (X.presheaf.stalk (x j).pt))
  (hdvr : ∀ j, IsDiscreteValuationRing (X.presheaf.stalk (x j).pt))
  (hdom' : ∀ j, IsDomain (X'.presheaf.stalk (x' j).pt))
  (hdvr' : ∀ j, IsDiscreteValuationRing (X'.presheaf.stalk (x' j).pt))
  {U : X.Opens} (hU : (U : Set X) = (Set.range fun j ↦ (x j).pt)ᶜ)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u}))

omit [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] in
include sq in
/-- The fundamental group of an open part does not change under an extension of the base field. -/
theorem exists_continuousMulEquiv_of_isPullback [QuasiCompact (U.ι ≫ X ↘ Spec (.of k))] :
    ∃ ψ : etaleFundamentalGroup Ω ξ' ≃ₜ* etaleFundamentalGroup Ω (ξ' ≫ e ∣_ U),
      ∀ γ, ψ γ = etaleFundamentalGroup.map Ω (e ∣_ U) ξ' γ := by
  have hne' : Nonempty (e ⁻¹ᵁ U : Scheme.{u}) := ⟨ξ' (IsLocalRing.closedPoint Ω)⟩
  have hne : Nonempty (U : Scheme.{u}) := ⟨(ξ' ≫ e ∣_ U) (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral (e ⁻¹ᵁ U : Scheme.{u}) := isIntegral_of_isOpenImmersion (e ⁻¹ᵁ U).ι
  have : ConnectedSpace (U : Scheme.{u}) := inferInstance
  have : ConnectedSpace (e ⁻¹ᵁ U : Scheme.{u}) := inferInstance
  have : QuasiSeparated (U.ι ≫ X ↘ Spec (.of k)) := inferInstance
  have hsq : IsPullback (e ∣_ U) ((e ⁻¹ᵁ U).ι ≫ X' ↘ Spec (.of K)) (U.ι ≫ X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (isPullback_morphismRestrict e U).paste_vert sq
  have hequiv : (FEt.pullback (e ∣_ U)).IsEquivalence :=
    (invarianceCharZeroStatement k (U.ι ≫ X ↘ Spec (.of k))).isEquivalence_of_isPullback _ hsq
  have hb := (bijective_etaleFundamentalGroup_map_iff_isEquivalence (e ∣_ U) Ω ξ').mpr hequiv
  have hφ := etaleFundamentalGroup.continuous_map Ω (e ∣_ U) ξ'
  let E := Equiv.ofBijective (etaleFundamentalGroup.map Ω (e ∣_ U) ξ') hb
  exact ⟨{ toMulEquiv := MulEquiv.ofBijective (etaleFundamentalGroup.map Ω (e ∣_ U) ξ') hb
           continuous_toFun := hφ
           continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := E)).symm.continuous },
    fun _ ↦ rfl⟩

include sq hX hx hinj hdom hdvr hdom' hdvr' hU in
/-- **XIII.2.12 in characteristic `0` does not depend on the base field.** Let `k ⊆ K` be
algebraically closed fields of characteristic `0`, `X` a normal integral scheme of finite type over
`k`, and `U` the complement of finitely many points of `X(k)` whose local rings are discrete
valuation rings. The conclusion of XIII.2.12 holds for the base change of `U` to `K` if and only if
it holds for `U`. -/
theorem tameCurvePrimeToPConclusion_iff_of_isPullback [QuasiCompact (U.ι ≫ X ↘ Spec (.of k))]
    (g : ℕ) :
    TameCurvePrimeToPConclusion K X' g n (fun j ↦ (x' j).pt) (e ⁻¹ᵁ U) Ω ξ' ↔
      TameCurvePrimeToPConclusion k X g n (fun j ↦ (x j).pt) U Ω (ξ' ≫ e ∣_ U) := by
  have hne' : Nonempty (e ⁻¹ᵁ U : Scheme.{u}) := ⟨ξ' (IsLocalRing.closedPoint Ω)⟩
  have hne : Nonempty (U : Scheme.{u}) := ⟨(ξ' ≫ e ∣_ U) (IsLocalRing.closedPoint Ω)⟩
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  have : ConnectedSpace (U : Scheme.{u}) := inferInstance
  obtain ⟨ψ, hψ⟩ := exists_continuousMulEquiv_of_isPullback (U := U) sq ξ'
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hring : primesDifferentFrom (ringChar K) = primesDifferentFrom (ringChar k) := by
    rw [ringChar.eq_zero, ringChar.eq_zero]
  unfold TameCurvePrimeToPConclusion
  rw [hring]
  set L := primesDifferentFrom (ringChar k)
  have hK := map_proLKernel_of_continuousMulEquiv (L := L) ψ
  have hK' := map_proLKernel_of_continuousMulEquiv (L := L) ψ.symm
  -- the neighbourhood of a puncture
  have hclosed (j) : IsClosed ({(x j).pt} : Set X) := by
    have h1 : (x j).pt ∈ closedPoints X := by
      rw [← SchemePoints.range_pt (K := k)]
      exact Set.mem_range_self _
    exact h1
  let O (j : Fin n) : X.Opens := ⟨((fun i ↦ (x i).pt) '' {j}ᶜ)ᶜ, by
    rw [← Set.biUnion_of_singleton ((fun i ↦ (x i).pt) '' {j}ᶜ)]
    refine (Set.Finite.isClosed_biUnion (Set.toFinite _) ?_).isOpen_compl
    rintro _ ⟨i, -, rfl⟩
    exact hclosed i⟩
  have hxU (j) : (x j).pt ∉ U := by
    rw [← SetLike.mem_coe, hU]
    exact fun h ↦ h ⟨j, rfl⟩
  have hxO (j) : (x j).pt ∈ O j := by
    rintro ⟨i, hi, hij⟩
    exact hi (hinj hij)
  have hO (j) : ∀ y ∈ O j, y ≠ (x j).pt → y ∈ U := by
    intro y hyO hy
    rw [← SetLike.mem_coe, hU]
    rintro ⟨i, rfl⟩
    refine hyO ⟨i, fun hij ↦ hy ?_, rfl⟩
    change (x i).pt = (x j).pt
    rw [show i = j from hij]
  -- the comparison of inertia groups
  have hcomp (j : Fin n) {Ω₀ Ω₀' : Type u} [Field Ω₀] [IsSepClosed Ω₀] [Field Ω₀']
      [IsSepClosed Ω₀']
      {xb : Spec (.of Ω₀) ⟶ X} (hxb : xb.imagePoint = (x j).pt) {xb' : Spec (.of Ω₀') ⟶ X'}
      (hxb' : xb'.imagePoint = (x' j).pt) {H' : Subgroup (etaleFundamentalGroup Ω ξ')}
      (hH' : IsInertiaSubgroupAt (e ⁻¹ᵁ U) xb' ξ' H')
      {H : Subgroup (etaleFundamentalGroup Ω (ξ' ≫ e ∣_ U))}
      (hH : IsInertiaSubgroupAt U xb (ξ' ≫ e ∣_ U) H) :
      ∃ γ : etaleFundamentalGroup Ω (ξ' ≫ e ∣_ U),
        (MulAut.conj γ • H'.map (ψ : _ →* _) ⊔ proLKernel L _).topologicalClosure =
          (H ⊔ proLKernel L _).topologicalClosure := by
    have := hdom j
    have := hdom' j
    have hmap : H'.map (ψ : _ →* _) = H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ') :=
      congrArg (fun φ ↦ H'.map φ) (MonoidHom.ext hψ)
    rw [hmap]
    exact exists_conj_isInertiaSubgroupAt_of_isPullback sq hX (x j) (x' j) (hx j) (hdvr j)
      (hdvr' j) (hxU j) (hxO j) (hO j) hxb hxb' hH' hH L
  have hpt (j) : Scheme.Hom.imagePoint (x j).1 = (x j).pt :=
    (Scheme.Hom.apply_eq_imagePoint _ _).symm
  have hpt' (j) : Scheme.Hom.imagePoint (x' j).1 = (x' j).pt :=
    (Scheme.Hom.apply_eq_imagePoint _ _).symm
  constructor
  · rintro ⟨s, t, σ, h, hin⟩
    refine ⟨ψ ∘ s, ψ ∘ t, ψ ∘ σ, h.map ψ, fun j ↦ ?_⟩
    obtain ⟨Ω₀, _, _, xb', H', hxb', hH', hσ⟩ := hin j
    obtain ⟨H, hH⟩ := exists_isInertiaSubgroupAt U ⟨_, (Classical.arbitrary U).2⟩ (x j).1
      (ξ' ≫ e ∣_ U)
    obtain ⟨γ, hγ⟩ := hcomp j (hpt j) hxb' hH' hH
    refine ⟨k, inferInstance, inferInstance, (x j).1, _, hpt j, hH.conj γ⁻¹, ?_⟩
    rw [topologicalClosure_conj_inv_sup hγ]
    have e₁ := map_topologicalClosure_of_continuousMulEquiv ψ (H' ⊔ proLKernel L _)
    have e₂ := map_topologicalClosure_of_continuousMulEquiv ψ
      (Subgroup.zpowers (σ j) ⊔ proLKernel L _)
    rw [Subgroup.map_sup, hK] at e₁ e₂
    rw [← e₁, hσ, e₂, MonoidHom.map_zpowers]
    rfl
  · rintro ⟨s, t, σ, h, hin⟩
    refine ⟨ψ.symm ∘ s, ψ.symm ∘ t, ψ.symm ∘ σ, h.map ψ.symm, fun j ↦ ?_⟩
    obtain ⟨Ω₀, _, _, xb, H, hxb, hH, hσ⟩ := hin j
    obtain ⟨H', hH'⟩ := exists_isInertiaSubgroupAt (e ⁻¹ᵁ U)
      ⟨_, (ξ' (IsLocalRing.closedPoint Ω)).2⟩ (x' j).1 ξ'
    obtain ⟨γ, hγ⟩ := hcomp j hxb (hpt' j) hH' hH
    refine ⟨K, inferInstance, inferInstance, (x' j).1, _, hpt' j, hH'.conj (ψ.symm γ), ?_⟩
    have e₁ := map_topologicalClosure_of_continuousMulEquiv ψ.symm
      (MulAut.conj γ • H'.map (ψ : _ →* _) ⊔ proLKernel L _)
    have e₂ := map_topologicalClosure_of_continuousMulEquiv ψ.symm
      (Subgroup.zpowers (σ j) ⊔ proLKernel L _)
    rw [Subgroup.map_sup, hK'] at e₁ e₂
    have e₃ : (MulAut.conj γ • H'.map (ψ : _ →* _)).map
        (ψ.symm : etaleFundamentalGroup Ω (ξ' ≫ e ∣_ U) →* etaleFundamentalGroup Ω ξ') =
        MulAut.conj (ψ.symm γ) • H' := by
      ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
        refine ⟨w, hw, ?_⟩
        change ψ.symm γ * w * (ψ.symm γ)⁻¹ = ψ.symm (γ * ψ w * γ⁻¹)
        rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
        change ψ.symm (γ * ψ w * γ⁻¹) = ψ.symm γ * w * (ψ.symm γ)⁻¹
        rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply]
    rw [e₃] at e₁
    rw [← e₁, hγ, hσ, e₂, MonoidHom.map_zpowers]
    rfl

end Curve

end SGA.SGA1.ExposeXIII
