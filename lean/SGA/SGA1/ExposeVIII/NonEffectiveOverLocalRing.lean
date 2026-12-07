/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.SpecStalkLimit
import SGA.SGA1.ExposeVIII.DescentDatumOfInvolution
import SGA.SGA1.ExposeVIII.HironakaFreeChart
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange

/-!
# SGA 1, Exposé VIII.7.10 (ii): a descent datum over a regular local ring of dimension 3

There are a regular local ring of dimension `3`, with spectrum `S`, a principal covering `S₁ ⟶ S` with group `ℤ/2`, and a
descent datum relative to `S₁ - t ⟶ S`, on a regular scheme that is projective over `S₁ - t`, which is not effective. Here `t`
is one of the two closed points of `S₁` (`exists_not_isEffective_regularLocalRing`).

The example: the symmetry of `ℙ³` is free on an affine open neighbourhood of `P` and `Q`. Let `Y` be the quotient, and `S` the
spectrum of the local ring of `Y` at the image of `P`. Let `V_S` be the part of Hironaka's threefold over `S`. The symmetry acts
on it. This gives a descent datum. Restrict it to the complement of `Q`.

Suppose that it is effective. Let `v` be a point of the threefold over `P`. Then an affine open subset of `V_S` contains `v` and
its image by the symmetry (`exists_isAffineOpen_of_isEffective_pullbackBase`). It comes from an affine open subset of the
threefold, because `V_S` is a limit of open subsets of the threefold. For some `v` this is impossible
(`exists_point_over_pointP`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart

namespace SGA.SGA1.ExposeVIII

open ExposeV (IsRightAction inertiaGroup SectionsAreInvariant pullbackAction pullbackAction_fst pullbackAction_snd
  isRightAction_pullbackAction)

section Pullback

variable {G : Type u} [Group G] {V B S' : Scheme.{u}} (f : V ⟶ B) (e : S' ⟶ B) {s : V ⟶ V} {s' : B ⟶ B} {T : G → (S' ⟶ S')}

/-- The action on `V ×_B S'` given by an involution of `V` and an action on `S'`. -/
noncomputable def involutionPullbackAct (hs : s ≫ f = f ≫ s') (he : ∀ γ, T γ ≫ e = e ≫ involutionAct s' γ) (γ : G) :
    pullback f e ⟶ pullback f e :=
  pullback.lift (pullback.fst f e ≫ involutionAct s γ) (pullback.snd f e ≫ T γ) (by
    rw [Category.assoc, Category.assoc, he, involutionAct_comp hs, ← Category.assoc, pullback.condition, Category.assoc])

variable (hs : s ≫ f = f ≫ s') (he : ∀ γ, T γ ≫ e = e ≫ involutionAct s' γ)

lemma involutionPullbackAct_fst (γ : G) : involutionPullbackAct f e hs he γ ≫ pullback.fst f e =
    pullback.fst f e ≫ involutionAct s γ := pullback.lift_fst _ _ _

lemma involutionPullbackAct_snd (γ : G) : involutionPullbackAct f e hs he γ ≫ pullback.snd f e =
    pullback.snd f e ≫ T γ := pullback.lift_snd _ _ _

lemma isRightAction_involutionPullbackAct (h : IsRightAction (involutionAct s : G → (V ⟶ V))) (hT : IsRightAction T) :
    IsRightAction (involutionPullbackAct f e hs he) where
  map_one := by
    apply pullback.hom_ext
    · rw [involutionPullbackAct_fst, h.map_one, Category.comp_id, Category.id_comp]
    · rw [involutionPullbackAct_snd, hT.map_one, Category.comp_id, Category.id_comp]
  map_mul γ δ := by
    apply pullback.hom_ext
    · rw [involutionPullbackAct_fst, Category.assoc, involutionPullbackAct_fst, ← Category.assoc, involutionPullbackAct_fst,
        Category.assoc, h.map_mul]
    · rw [involutionPullbackAct_snd, Category.assoc, involutionPullbackAct_snd, ← Category.assoc, involutionPullbackAct_snd,
        Category.assoc, hT.map_mul]

end Pullback

/-- Let `f : V ⟶ B` be separated and quasi-compact, `j : W ⟶ B` an open immersion and `p : W ⟶ Y` a finite map. Let `S'` be the
part of `W` over the local ring of `Y` at `y`. Every affine open subset of `V ×_B S'` is the inverse image of an affine open
subset of `V`. -/
theorem exists_isAffineOpen_preimage_of_localRing {V B W Y S' : Scheme.{u}} (f : V ⟶ B) [IsSeparated f] [QuasiCompact f]
    (j : W ⟶ B) [IsOpenImmersion j] (p : W ⟶ Y) [IsFinite p] (y : Y) (e : S' ⟶ W) (g : S' ⟶ Spec (Y.presheaf.stalk y))
    (hS : IsPullback e g p (Y.fromSpecStalk y)) (U : (pullback f (e ≫ j)).Opens) (hU : IsAffineOpen U) :
    ∃ N : V.Opens, IsAffineOpen N ∧ U ≤ pullback.fst f (e ≫ j) ⁻¹ᵁ N := by
  let Z := pullback f j
  let k : pullback f (e ≫ j) ⟶ Z := pullback.lift (pullback.fst f (e ≫ j)) (pullback.snd f (e ≫ j) ≫ e) (by
    rw [pullback.condition, Category.assoc])
  have hk : k ≫ pullback.fst f j = pullback.fst f (e ≫ j) := pullback.lift_fst _ _ _
  have hk' : k ≫ pullback.snd f j = pullback.snd f (e ≫ j) ≫ e := pullback.lift_snd _ _ _
  have h₁ : IsPullback k (pullback.snd f (e ≫ j)) (pullback.snd f j) e := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f j) (h₂₂ := j) (v₁₃ := f) ?_ hk' (IsPullback.of_hasPullback f j)
    rw [hk]
    exact IsPullback.of_hasPullback f (e ≫ j)
  have h₂ : IsPullback k (pullback.snd f (e ≫ j) ≫ g) (pullback.snd f j ≫ p) (Y.fromSpecStalk y) := h₁.paste_vert hS
  have hqs (i) : QuasiSeparatedSpace ((Scheme.preimageDiagram y (pullback.snd f j ≫ p)).obj i) := inferInstance
  obtain ⟨i, N, hN, hNU⟩ := exists_isAffineOpen_preimage_eq (Scheme.preimageDiagram y (pullback.snd f j ≫ p))
    (Scheme.preimageConeOfIsPullback y (pullback.snd f j ≫ p) h₂) (Scheme.isLimitPreimageConeOfIsPullback h₂) U hU
  let N₁ : ((pullback.snd f j ≫ p) ⁻¹ᵁ i.1).toScheme.Opens := N
  have hN₁ : IsAffineOpen N₁ := hN
  refine ⟨pullback.fst f j ''ᵁ (((pullback.snd f j ≫ p) ⁻¹ᵁ i.1).ι ''ᵁ N₁),
    (hN₁.image_of_isOpenImmersion _).image_of_isOpenImmersion _, fun z hz ↦ ?_⟩
  let π := (Scheme.preimageConeOfIsPullback y (pullback.snd f j ≫ p) h₂).π.app i
  have hz' : π z ∈ N₁ := by
    have hz₁ : z ∈ π ⁻¹ᵁ N := by
      rw [hNU]
      exact hz
    exact hz₁
  have hπ : π ≫ ((pullback.snd f j ≫ p) ⁻¹ᵁ i.1).ι = k := Scheme.preimageConeOfIsPullback_π_app_ι h₂ i
  refine ⟨k z, ⟨π z, hz', congr($hπ z)⟩, congr($hk z)⟩

/-- **VIII.7.10 (ii)** (Serre): let `k` be a field and `G` a group with two elements. There are

* a scheme `Y` locally of finite type over `k`, and a point `y` whose local ring is regular, of dimension `3`; let `S` be the
  spectrum of this local ring;
* a principal covering `g : S₁ ⟶ S` with group `G`, and a closed point `t` of `S₁` over the closed point of `S`;
* a descent datum `D` relative to `S₁ - t ⟶ S`, on a regular scheme that is projective over `S₁ - t`,

such that `D` is not effective. The map `S₁ - t ⟶ S` is flat, surjective and quasi-compact.

SGA writes `S' = T - s`, where `T` is our `S₁`; it means `T - t`. "Projective" means: a closed subscheme of the projective bundle of
a quasi-coherent module of finite type (EGA II 5.5.2). Nothing else differs from SGA. -/
theorem exists_not_isEffective_regularLocalRing (k : Type u) [Field k] (G : Type u) [Group G] (hG : Nat.card G = 2) :
    ∃ (Y : Scheme.{u}) (r : Y ⟶ Spec (.of k)) (y : Y) (S₁ : Scheme.{u}) (g : S₁ ⟶ Spec (Y.presheaf.stalk y))
      (T : G → (S₁ ⟶ S₁)) (hTg : ∀ γ, T γ ≫ g = g) (t : S₁) (R : S₁.Opens) (D : DescentDatum (R.ι ≫ g)),
      LocallyOfFiniteType r ∧ IsRegularLocalRing (Y.presheaf.stalk y) ∧ ringKrullDim (Y.presheaf.stalk y) = 3 ∧
      IsRightAction T ∧ IsFinite g ∧ Etale g ∧ Surjective g ∧ IsIso (actionGraph hTg) ∧
      g t = IsLocalRing.closedPoint _ ∧ IsClosed {t} ∧ (R : Set S₁) = {t}ᶜ ∧
      Surjective (R.ι ≫ g) ∧ Flat (R.ι ≫ g) ∧ QuasiCompact (R.ι ≫ g) ∧
      IsProjective D.a ∧ ExposeX.IsRegularScheme D.X' ∧ ¬ D.IsEffective := by
  have hfinG : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨γ, hγ1, hγ, hγγ⟩ := exists_of_card_eq_two hG
  let η := hironakaMorphism k
  have hηprop : IsProper η := isProper_hironakaMorphism k
  have hprop : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  -- the free part of `ℙ³`, and its quotient
  obtain ⟨W, j, s₁, x, hWaff, hj, hsj, hss, hjx, v₀, hv₀⟩ := exists_isAffine_free_pointP k
  let T₁ : G → (W ⟶ W) := involutionAct s₁
  have hT₁ : IsRightAction T₁ := isRightAction_involutionAct hG hss
  have hfree : ∀ δ : G, δ ≠ 1 → ∃ v : Γ(W, ⊤), IsUnit ((T₁ δ).appTop v - v) := fun δ hδ ↦
    ⟨v₀, by rw [show T₁ δ = s₁ from involutionAct_of_ne s₁ hδ]; exact hv₀⟩
  have hTq (δ : G) : T₁ δ ≫ j ≫ threeSpaceToSpec k = j ≫ threeSpaceToSpec k :=
    involutionAct_comp_eq (by rw [← Category.assoc, hsj, Category.assoc, swapMap_comp_threeSpaceToSpec]) δ
  obtain ⟨Y, p, r, hTp, hpr, hYaff, hrft, hpfin, hpet, hpsurj, hsec⟩ := exists_principalCovering k (j ≫ threeSpaceToSpec k) hT₁
    hTq fun z δ hδ ↦ eq_one_of_mem_inertiaGroup_of_isUnit hfree z δ hδ
  have hYnoeth : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian r
  -- the local ring
  let c := Y.fromSpecStalk (p x)
  have hreg : IsRegularLocalRing (Y.presheaf.stalk (p x)) := by
    rw [ExposeI.isRegularLocalRing_stalk_iff_of_etale p x, ← ExposeI.isRegularLocalRing_stalk_iff_of_etale j x, hjx]
    exact isRegularLocalRing_stalk_pointP k
  have hdim : ringKrullDim (Y.presheaf.stalk (p x)) = 3 := by
    rw [← AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale p x, AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale j x, hjx]
    exact ringKrullDim_stalk_pointP k
  -- the covering of the spectrum of the local ring
  let S₁ := pullback p c
  let e : S₁ ⟶ W := pullback.fst p c
  let g : S₁ ⟶ Spec (Y.presheaf.stalk (p x)) := pullback.snd p c
  let T : G → (S₁ ⟶ S₁) := pullbackAction hTp c
  have hT : IsRightAction T := isRightAction_pullbackAction hTp c hT₁
  have hTg (δ : G) : T δ ≫ g = g := pullbackAction_snd hTp c δ
  have hTe (δ : G) : T δ ≫ e = e ≫ T₁ δ := pullbackAction_fst hTp c δ
  have hiso : IsIso (actionGraph hTg) := isIso_actionGraph_pullbackAction hT₁ hsec c fun z δ hδ ↦
    eq_one_of_mem_inertiaGroup_of_isUnit (fun δ hδ ↦ by
      obtain ⟨v, hv⟩ := hfree δ hδ
      refine ⟨e.appTop v, ?_⟩
      have h₁ : (T δ).appTop (e.appTop v) = e.appTop ((T₁ δ).appTop v) := by
        have h₂ : (T δ ≫ e).appTop v = (e ≫ T₁ δ).appTop v := by rw [hTe]
        rwa [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h₂
      have h₃ : IsUnit (e.appTop.hom ((T₁ δ).appTop v - v)) := hv.map _
      rw [map_sub] at h₃
      change IsUnit ((T δ).appTop (e.appTop v) - e.appTop v)
      rw [h₁]
      exact h₃) z δ hδ
  have hej (δ : G) : T δ ≫ e ≫ j = (e ≫ j) ≫ involutionAct (swapMap k) δ := by
    rw [← Category.assoc, hTe, Category.assoc, Category.assoc, show T₁ δ ≫ j = j ≫ involutionAct (swapMap k) δ from
      involutionAct_comp hsj δ]
  have hpre : IsPreimmersion (e ≫ j) := inferInstance
  have hflat : Flat (e ≫ j) := inferInstance
  have hinj : Function.Injective (e ≫ j) := (e ≫ j).isEmbedding.injective
  -- the closed points of the covering
  obtain ⟨τ, hτ₁, hτ₂⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback p c) x
    (IsLocalRing.closedPoint _) (Scheme.fromSpecStalk_closedPoint).symm
  have hτP : (e ≫ j) τ = pointP k := (congrArg j hτ₁).trans hjx
  have hgT (z : S₁) : g (T γ z) = g z := congr($(hTg γ) z)
  have hejT (z : S₁) : (e ≫ j) (T γ z) = swapMap k ((e ≫ j) z) := by
    have h₁ := congr($(hej γ) z)
    rw [involutionAct_of_ne (swapMap k) hγ1] at h₁
    exact h₁
  let t : S₁ := T γ τ
  have htQ : (e ≫ j) t = pointQ k := by rw [hejT, hτP, swapMap_pointP]
  let R : S₁.Opens := (e ≫ j) ⁻¹ᵁ opensAwayQ k
  have hRmem (z : S₁) : z ∈ R ↔ z ≠ t := by
    change (e ≫ j) z ≠ pointQ k ↔ z ≠ t
    rw [← htQ, hinj.ne_iff]
  have hTT (z : S₁) : T γ (T γ z) = z := by
    have h₁ : T γ ≫ T γ = 𝟙 S₁ := by rw [← hT.map_mul, hγγ, hT.map_one]
    exact congr($h₁ z)
  have hτR : τ ∈ R := by
    change (e ≫ j) τ ≠ pointQ k
    rw [hτP]
    exact pointP_ne_pointQ k
  have hRcov (z : S₁) : z ∈ R ∨ T γ z ∈ R := by
    by_cases hz : z = t
    · right
      rw [hz]
      change T γ (T γ τ) ∈ R
      rwa [hTT]
    · exact Or.inl ((hRmem z).2 hz)
  -- the threefold over the covering, and its descent datum
  let a := pullback.snd η (e ≫ j)
  let t' : G → (pullback η (e ≫ j) ⟶ pullback η (e ≫ j)) := involutionPullbackAct η (e ≫ j) (swapThreefold_comp k) hej
  have ht' : IsRightAction t' := isRightAction_involutionPullbackAct η (e ≫ j) (swapThreefold_comp k) hej
    (isRightAction_involutionAct hG (swapThreefold_comp_swapThreefold k)) hT
  have ha (δ : G) : t' δ ≫ a = a ≫ T δ := involutionPullbackAct_snd η (e ≫ j) (swapThreefold_comp k) hej δ
  let D₁ := DescentDatum.ofAction hTg ha hT ht'
  let D := D₁.pullbackBase R.ι
  have hnoeth : IsLocallyNoetherian S₁ := LocallyOfFiniteType.isLocallyNoetherian g
  refine ⟨Y, r, p x, S₁, g, T, hTg, t, R, D, hrft, hreg, hdim, hT, inferInstanceAs (IsFinite (pullback.snd p c)),
    inferInstanceAs (Etale (pullback.snd p c)), inferInstanceAs (Surjective (pullback.snd p c)), hiso, ?_, ?_, ?_, ?_,
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [hgT]
    exact hτ₂
  · have h₁ : IsClosed ((e ≫ j) ⁻¹' {pointQ k}) := (isClosed_singleton_pointQ k).preimage (e ≫ j).continuous
    have h₂ : (e ≫ j) ⁻¹' {pointQ k} = {t} := by
      ext z
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, ← htQ, hinj.eq_iff]
    rwa [h₂] at h₁
  · ext z
    exact hRmem z
  · refine ⟨fun z ↦ ?_⟩
    have hsurj : Surjective (pullback.snd p c) := inferInstance
    obtain ⟨z₁, hz₁⟩ := hsurj.surj z
    rcases hRcov z₁ with h | h
    · exact ⟨⟨z₁, h⟩, hz₁⟩
    · exact ⟨⟨T γ z₁, h⟩, (hgT z₁).trans hz₁⟩
  · -- the threefold is projective away from `Q`
    let m : R.toScheme ⟶ (opensAwayQ k).toScheme := (e ≫ j) ∣_ opensAwayQ k
    have hm : R.ι ≫ e ≫ j = m ≫ (opensAwayQ k).ι := (morphismRestrict_ι (e ≫ j) (opensAwayQ k)).symm
    have h₁ : IsPullback (pullback.snd a R.ι) (pullback.fst a R.ι ≫ pullback.fst η (e ≫ j)) (m ≫ (opensAwayQ k).ι) η := by
      rw [← hm]
      exact (IsPullback.of_hasPullback a R.ι).flip.paste_vert (IsPullback.of_hasPullback η (e ≫ j)).flip
    obtain ⟨n, hn₁, hn₂⟩ : ∃ n : pullback a R.ι ⟶ chartAwayQ k, n ≫ towerAwayQ k = pullback.snd a R.ι ≫ m ∧
        n ≫ ιAwayQ k = pullback.fst a R.ι ≫ pullback.fst η (e ≫ j) :=
      ⟨(isPullback_awayQ k).lift _ _ (by rw [Category.assoc, h₁.w]), (isPullback_awayQ k).lift_fst _ _ _,
        (isPullback_awayQ k).lift_snd _ _ _⟩
    have h₂ : IsPullback (pullback.snd a R.ι) n m (towerAwayQ k) := by
      refine IsPullback.of_bot (v₂₁ := ιAwayQ k) (h₃₁ := η) (v₂₂ := (opensAwayQ k).ι) ?_ hn₁.symm (isPullback_awayQ k)
      rw [hn₂]
      exact h₁
    exact IsProjective.of_isPullback h₂ (isProjective_towerAwayQ k)
  · -- the threefold is regular
    intro z
    let f₁ : pullback a R.ι ⟶ hironakaThreefold k := pullback.fst a R.ι ≫ pullback.fst η (e ≫ j)
    have hf₁ : IsPreimmersion f₁ := inferInstance
    have hf₂ : Flat f₁ := inferInstance
    have h₁ : IsIso (f₁.stalkMap z) := isIso_stalkMap_of_flat_preimmersion f₁ z
    have hsm : Smooth (η ≫ threeSpaceToSpec k) := smooth_hironakaThreefold k
    have h₂ : IsRegularLocalRing ((hironakaThreefold k).presheaf.stalk (f₁ z)) :=
      ExposeX.isRegularScheme_of_smooth k (η ≫ threeSpaceToSpec k) (f₁ z)
    exact IsRegularLocalRing.of_ringEquiv (asIso (f₁.stalkMap z)).commRingCatIsoToRingEquiv
  · -- the descent datum is not effective
    intro heff
    obtain ⟨v, hvP, hnot⟩ := exists_point_over_pointP k
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback η (e ≫ j)) v τ
      (hvP.trans hτP.symm)
    have hwR : a w ∈ R := by
      have h₁ : a w = τ := hw₂
      rwa [h₁]
    have hS₁aff : IsAffine S₁ := isAffine_of_isAffineHom e
    obtain ⟨U, hU, hwU, htU⟩ := exists_isAffineOpen_of_isEffective_pullbackBase hTg ha hT ht' hγγ R hRcov heff w hwR
    obtain ⟨N, hN, hUN⟩ := exists_isAffineOpen_preimage_of_localRing η j p (p x) e g (IsPullback.of_hasPullback p c) U hU
    refine hnot ⟨N, hN, ?_, ?_⟩
    · have h₁ : pullback.fst η (e ≫ j) w ∈ N := hUN hwU
      rwa [hw₁] at h₁
    · have h₁ : pullback.fst η (e ≫ j) (t' γ w) ∈ N := hUN htU
      have h₂ : pullback.fst η (e ≫ j) (t' γ w) = involutionAct (swapThreefold k) γ (pullback.fst η (e ≫ j) w) :=
        congr($(involutionPullbackAct_fst η (e ≫ j) (swapThreefold_comp k) hej γ) w)
      rw [h₂, hw₁, involutionAct_of_ne _ hγ1] at h₁
      exact h₁

end SGA.SGA1.ExposeVIII
