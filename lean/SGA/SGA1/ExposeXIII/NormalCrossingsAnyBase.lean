/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.NormalCrossingsNoetherianModel
import SGA.SGA1.ExposeXIII.ProperSmoothAnyBase

/-!
# SGA 1, Exposé XIII, 2.8 and 2.9 for constant sheaves, over any base

Let `f : X ⟶ S` be proper and smooth, and `U` the complement of the support of a divisor with normal crossings relative to `S`. The base `S` is any scheme: it does not have to be noetherian.

* `quasiCompact_ι_of_isNormalCrossingsSupport`: the inclusion of `U` in `X` is quasi-compact.
* `isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup`: 2.8 for a constant sheaf `C` on `U`. The sheaf `f_* C` is locally constant with finite values.
* `isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup`: 2.9 for a constant sheaf `C` on `U`. If the order of `C` is invertible on `S`, the sheaf `R¹f_* C` is locally constant
  with finite values.

Locally on `S`, the situation comes from a noetherian base (`exists_normalCrossings_noetherianModel`). The formation of `f_* C` and of `R¹f_* C` commutes with every change of base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (locConstGroup locConstConstantGroup isSheaf_locConstGroup etalePullback etalePushforward IsLocallyConstantFiniteSheaf etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section QuasiCompact

/-- The inclusion of the complement of a divisor with normal crossings is quasi-compact. -/
theorem quasiCompact_ι_of_isNormalCrossingsSupport {X S : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) : QuasiCompact U.ι := by
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
  -- the inverse image of `U` in a quasi-compact open subset of a chart is quasi-compact
  have hchart (a : α) (T : (W a).Opens) (hT : IsCompact (T : Set (W a))) : IsCompact ((T : Set (W a)) ∩ e a ⁻¹' (U : Set X)) := by
    obtain ⟨ι, _, h, -, hYa⟩ := hloc a
    have h₁ : (T : Set (W a)) ∩ e a ⁻¹' (U : Set X) = (T : Set (W a)) ∩ ⋂ i, ((W a).basicOpen (h i) : Set (W a)) := by
      have h₂ : e a ⁻¹' (U : Set X) = (⋃ i, (W a).zeroLocus {h i})ᶜ := by
        rw [← hYa, Set.preimage_compl, compl_compl]
      rw [h₂, Set.compl_iUnion]
      congr 1
      refine Set.iInter_congr fun i ↦ ?_
      rw [Scheme.zeroLocus_singleton, compl_compl]
    rw [h₁]
    have hfin : ∀ s : Finset ι, IsCompact ((T : Set (W a)) ∩ ⋂ i ∈ s, ((W a).basicOpen (h i) : Set (W a))) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hT
      | insert i s _ ih =>
        have hO : IsOpen ((T : Set (W a)) ∩ ⋂ i ∈ s, ((W a).basicOpen (h i) : Set (W a))) :=
          T.isOpen.inter (isOpen_biInter_finset fun i _ ↦ ((W a).basicOpen (h i)).isOpen)
        let O : (W a).Opens := ⟨_, hO⟩
        have h₃ := isCompact_basicOpen (W a) (U := O) ih ((W a).presheaf.map (homOfLE le_top : O ⟶ ⊤).op (h i))
        rw [Scheme.basicOpen_res] at h₃
        rw [Finset.set_biInter_insert]
        convert h₃ using 1
        change (T : Set (W a)) ∩ (_ ∩ _) = ((T : Set (W a)) ∩ _) ∩ _
        rw [Set.inter_comm ((W a).basicOpen (h i) : Set (W a)), Set.inter_assoc]
    have := Fintype.ofFinite ι
    simpa using hfin Finset.univ
  refine ⟨fun V hVo hV ↦ ?_⟩
  -- finitely many quasi-compact open subsets of the charts cover `V`
  have hpt (x : X) (hx : x ∈ V) : ∃ (a : α) (T : (W a).Opens), IsCompact (T : Set (W a)) ∧ x ∈ e a '' (T : Set (W a)) ∧ e a '' (T : Set (W a)) ⊆ V := by
    obtain ⟨a, w, rfl⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x : x ∈ ⋃ a, Set.range (e a))
    obtain ⟨_, ⟨T, hT, rfl⟩, hwT, hTV⟩ := (W a).isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ e a ⁻¹' V from hx) (hVo.preimage (e a).continuous)
    exact ⟨a, T, hT.isCompact, ⟨w, hwT, rfl⟩, Set.image_subset_iff.2 hTV⟩
  choose a T hT hxT hTV using fun x : V ↦ hpt x.1 x.2
  have hopen (x : V) : IsOpen (e (a x) '' (T x : Set (W (a x)))) := by
    have := he (a x)
    exact (e (a x)).isOpenMap _ (T x).isOpen
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover _ hopen fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxT ⟨x, hx⟩⟩
  have hVU : IsCompact (V ∩ (U : Set X)) := by
    have h₁ : V ∩ (U : Set X) = ⋃ x ∈ t, e (a x) '' ((T x : Set (W (a x))) ∩ e (a x) ⁻¹' (U : Set X)) := by
      ext y
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hyV, hyU⟩
        obtain ⟨x, hxt, w, hw, rfl⟩ := Set.mem_iUnion₂.1 (ht hyV)
        exact ⟨x, hxt, w, ⟨hw, hyU⟩, rfl⟩
      · rintro ⟨x, -, w, ⟨hw, hwU⟩, rfl⟩
        exact ⟨hTV x ⟨w, hw, rfl⟩, hwU⟩
    rw [h₁]
    exact t.isCompact_biUnion fun x _ ↦ (hchart (a x) (T x) (hT x)).image (e (a x)).continuous
  rw [U.ι.isOpenEmbedding.isInducing.isCompact_iff, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  exact hVU

end QuasiCompact

section Noetherian

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] [IsLocallyNoetherian S] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) (C : Type u) [Group C]

include hY in
/-- 2.8 for a constant sheaf, over a locally noetherian base. -/
lemma isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup_of_isLocallyNoetherian [Finite C] :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C))) := by
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hF := isLocallyConstantConstructible_locConstGroup C (U : Scheme.{u})
  have hcp := isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm _ hF (isTamelyRamifiedSheaf_locConstGroup hY C)
  have hg : (U.ι ≫ f).IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base (U.ι ≫ f)).isLocallyZeroAcyclic
  refine isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg)
    fun Ω _ _ ξ ↦ ?_
  have hsq : IsPullback (pullback.fst (U.ι ≫ f) ξ) (pullback.snd (U.ι ≫ f) ξ) (U.ι ≫ f) ξ := .of_hasPullback _ ξ
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C))) := hcp.isIso_etaleBaseChangeMap hsq
  let B := (etalePullback (pullback.fst (U.ι ≫ f) ξ)).obj (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C))
  have hqc : QuasiCompact (U.ι ≫ f) := inferInstance
  have hln : IsLocallyNoetherian (pullback (U.ι ≫ f) ξ) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (U.ι ≫ f) ξ)
  have hcs : CompactSpace ↥(pullback (U.ι ≫ f) ξ) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (U.ι ≫ f) ξ)
  have hN : IsNoetherian (pullback (U.ι ≫ f) ξ) := { }
  have hns : TopologicalSpace.NoetherianSpace ↥(pullback (U.ι ≫ f) ξ) := inferInstance
  have h₁ : Finite (B.obj.obj (op (Scheme.Etale.top (pullback (U.ι ≫ f) ξ)))) := finite_sections_of_noetherianSpace (hF.etalePullback _)
  have h₂ : Finite (B.obj.obj (op ((Scheme.Etale.pullback (pullback.snd (U.ι ≫ f) ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((B.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd (U.ι ≫ f) ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₂ _
    (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C)))) (op (Scheme.Etale.top _))).1

include hY in
/-- 2.9 for a constant sheaf, over a locally noetherian base. -/
lemma isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup_of_isLocallyNoetherian (hC : IsLGroup (primesInvertibleOn S) C) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) (isSheaf_locConstGroup (U : Scheme.{u}) C)) := by
  have hfin : Finite C := hC.1
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact (isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup f hY (isSheaf_locConstGroup (U : Scheme.{u}) C) (isLocallyConstantConstructible_locConstGroup C _)
    (fun x ↦ ⟨U, 𝟙 _, inferInstance, C, inferInstance, ⟨x, rfl⟩, hC, ⟨constantGroupRestrict (locConstConstantGroup (U : Scheme.{u}) C) (𝟙 _)⟩⟩)
    (isTamelyRamifiedSheaf_locConstGroup hY C)).1

end Noetherian

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) (C : Type u) [Group C]

include hY in
/-- 2.8 for a constant sheaf, over an affine base. -/
lemma isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup_of_affine [Finite C] :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C))) := by
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hUc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 (QuasiCompact.compactSpace_of_compactSpace U.ι)
  obtain ⟨B, X₀, f₀, U₀, e, hf₁, hf₂, hU₀, hY₀, hsq, rfl⟩ := exists_normalCrossings_noetherianModel ℤ A f hUc hY
  have hB : IsLocallyNoetherian (Spec (.of B.1)) := inferInstance
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have he : IsPullback (e ∣_ U₀) ((e ⁻¹ᵁ U₀).ι ≫ f) (U₀.ι ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap B.1 A))) := (isPullback_morphismRestrict e U₀).paste_vert hsq
  let F₀ := groupSheaf (isSheaf_locConstGroup (U₀ : Scheme.{u}) C)
  have hcp : IsCohomologicallyProperLEZero (𝟙 _) (U₀.ι ≫ f₀) F₀ := isCohomologicallyProperLEZero_restrict_of_isProper (U₀ : Set X₀)ᶜ U₀ f₀ hY₀ (compl_compl _).symm _
    (isLocallyConstantConstructible_locConstGroup C _) (isTamelyRamifiedSheaf_locConstGroup hY₀ C)
  have hiso : IsIso ((etaleBaseChangeMap he.w).app F₀) := hcp.isIso_etaleBaseChangeMap he
  obtain ⟨i⟩ := nonempty_etalePullback_locConstGroup_iso (e ∣_ U₀) C
  exact ((isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup_of_isLocallyNoetherian f₀ hY₀ C).etalePullback _).of_iso
    (asIso ((etaleBaseChangeMap he.w).app F₀) ≪≫ (etalePushforward _).mapIso i)

include hY in
/-- 2.9 for a constant sheaf, over an affine base. -/
lemma isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup_of_affine (hC : IsLGroup (primesInvertibleOn (Spec (.of A))) C) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) (isSheaf_locConstGroup (U : Scheme.{u}) C)) := by
  have hfin : Finite C := hC.1
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hUc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 (QuasiCompact.compactSpace_of_compactSpace U.ι)
  let N := Nat.card C
  have hN : IsUnit ((N : ℕ) : A) := isUnit_natCast_of_isLGroup hC
  -- a base ring in which the order of `C` is invertible
  let R := Localization.Away (N : ℤ)
  have hRn : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers (N : ℤ)) R inferInstance
  have hN' : IsUnit (Int.castRingHom A (N : ℤ)) := by simpa using hN
  let _ : Algebra R A := (IsLocalization.Away.lift (N : ℤ) hN').toAlgebra
  obtain ⟨B, X₀, f₀, U₀, e, hf₁, hf₂, hU₀, hY₀, hsq, rfl⟩ := exists_normalCrossings_noetherianModel R A f hUc hY
  have hNR : IsUnit ((N : ℕ) : R) := by
    have h₁ := IsLocalization.Away.algebraMap_isUnit (S := R) (N : ℤ)
    simpa using h₁
  have hNB : IsUnit ((N : ℕ) : B.1) := by
    have h₁ := hNR.map (algebraMap R B.1)
    rwa [map_natCast] at h₁
  have hCB : IsLGroup (primesInvertibleOn (Spec (.of B.1))) C := isLGroup_of_isUnit hNB
  have hB : IsLocallyNoetherian (Spec (.of B.1)) := inferInstance
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have he : IsPullback (e ∣_ U₀) ((e ⁻¹ᵁ U₀).ι ≫ f) (U₀.ι ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap B.1 A))) := (isPullback_morphismRestrict e U₀).paste_vert hsq
  have hcp := isCohomologicallyProperLEOneGroup_locConstGroup (p := f₀) hY₀ (compl_compl (U₀ : Set X₀)).symm C hCB
  obtain ⟨i⟩ := nonempty_etalePullback_directImageR1_iso he (isSheaf_locConstGroup (U₀ : Scheme.{u}) C) (isSheaf_locConstGroup _ C) (isInverseImage_lcMap C _)
    (isGroupMap_lcMap C _) hcp
  exact ((isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup_of_isLocallyNoetherian f₀ hY₀ C hCB).etalePullback _).of_iso i

end Affine

section Any

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) (C : Type u) [Group C]

include hY in
/-- **XIII 2.8** for sets, for a constant sheaf, over any base: let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to `S`, and `C` a finite
group. Then the direct image of the constant sheaf `C` by `U ⟶ S` is locally constant with finite values. (SGA allows every tame locally constant sheaf of finite sets on `U`. The group
structure of `C` plays no part.) -/
theorem isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup [Finite C] :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C))) := by
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hF := isLocallyConstantConstructible_locConstGroup C (U : Scheme.{u})
  have hcp := isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm _ hF (isTamelyRamifiedSheaf_locConstGroup hY C)
  have hg : (U.ι ≫ f).IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base (U.ι ≫ f)).isLocallyZeroAcyclic
  refine isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg fun s ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let q : pullback f j ⟶ X := pullback.fst f j
  let f' : pullback f j ⟶ Spec (.of Γ(S, V)) := pullback.snd f j
  have hsq : IsPullback q f' f j := .of_hasPullback f j
  have hY' : IsNormalCrossingsSupport f' ((q ⁻¹ᵁ U : (pullback f j).Opens) : Set ↥(pullback f j))ᶜ := hY.of_isPullback hsq
  have hsq' : IsPullback (q ∣_ U) ((q ⁻¹ᵁ U).ι ≫ f') (U.ι ≫ f) j := (isPullback_morphismRestrict q U).paste_vert hsq
  have hiso : IsIso ((etaleBaseChangeMap hsq'.w).app (groupSheaf (isSheaf_locConstGroup (U : Scheme.{u}) C))) := hcp.isIso_etaleBaseChangeMap hsq'
  obtain ⟨i⟩ := nonempty_etalePullback_locConstGroup_iso (q ∣_ U) C
  have h₁ := isLocallyConstantFiniteSheaf_pushforward_restrict_locConstGroup_of_affine f' hY' C
  refine ⟨_, j, inferInstance, ?_, (h₁.of_iso (asIso ((etaleBaseChangeMap hsq'.w).app _) ≪≫ (etalePushforward _).mapIso i).symm).isConstructibleSheaf⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

include hY in
/-- **XIII 2.9** for constant groups, over any base: let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to `S`, and `C` a finite group whose
order is invertible on `S`. Then `R¹f_* C`, for the constant sheaf `C` on `U`, is locally constant with finite values. (SGA allows every tame locally constant sheaf of finite groups on `U`
whose orders are invertible. SGA also says that `f` is of finite presentation. This is so for every proper smooth morphism.) -/
theorem isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup (hC : IsLGroup (primesInvertibleOn S) C) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) (isSheaf_locConstGroup (U : Scheme.{u}) C)) := by
  have hfin : Finite C := hC.1
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hcp := isCohomologicallyProperLEOneGroup_locConstGroup (p := f) hY (compl_compl (U : Set X)).symm C hC
  refine isLocallyConstantFiniteSheaf_directImageR1 (isLocallyConstantIndLGroup_locConstGroup hC) hcp (isLocallyOneAspherical_of_smooth_base (U.ι ≫ f)) fun s ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let q : pullback f j ⟶ X := pullback.fst f j
  let f' : pullback f j ⟶ Spec (.of Γ(S, V)) := pullback.snd f j
  have hsq : IsPullback q f' f j := .of_hasPullback f j
  have hY' : IsNormalCrossingsSupport f' ((q ⁻¹ᵁ U : (pullback f j).Opens) : Set ↥(pullback f j))ᶜ := hY.of_isPullback hsq
  have hsq' : IsPullback (q ∣_ U) ((q ⁻¹ᵁ U).ι ≫ f') (U.ι ≫ f) j := (isPullback_morphismRestrict q U).paste_vert hsq
  obtain ⟨i⟩ := nonempty_etalePullback_directImageR1_iso hsq' (isSheaf_locConstGroup (U : Scheme.{u}) C) (isSheaf_locConstGroup _ C) (isInverseImage_lcMap C _)
    (isGroupMap_lcMap C _) hcp
  have hC' : IsLGroup (primesInvertibleOn (Spec (.of Γ(S, V)))) C := ⟨hC.1, fun p hp hd ↦ primesInvertibleOn_subset j (hC.2 p hp hd)⟩
  refine ⟨_, j, inferInstance, ?_, ((isLocallyConstantFiniteSheaf_directImageR1_restrict_locConstGroup_of_affine f' hY' C hC').of_iso i.symm).isConstructibleSheaf⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

end Any

end SGA.SGA1.ExposeXIII
