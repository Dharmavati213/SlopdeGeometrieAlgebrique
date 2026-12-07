/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.HironakaTower

/-!
# SGA 1, Exposé VIII.7.10: the symmetry of Hironaka's threefold

Let `V ⟶ ℙ³` be Hironaka's threefold. The map `swapMap` of `ℙ³` exchanges the two conics, so it lifts to `V`.

* `hom_ext_hironaka`: two maps from an integral scheme to `V`, over `ℙ³`, are equal, if they meet the open subset where
  `V ⟶ ℙ³` is an isomorphism.
* `isIntegral_hironakaThreefold`: `V` is integral.
* `swapThreefold`: the symmetry of `V`; its square is the identity (`swapThreefold_comp_swapThreefold`).
* `towerToVP_comp_swapThreefold`: it exchanges the parts of `V` over the charts around `P` and `Q`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.TwoStepTower
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart

namespace SGA.SGA1.ExposeVIII

variable (k : Type u) [Field k]

/-- The open subset of `ℙ³` of points other than `Q`, outside the two conics. -/
noncomputable def goodOpen : (projectiveThreeSpace k).Opens :=
  (opensAwayQ k).ι ''ᵁ awayFromCentres ((idealSheafC k).comap (opensAwayQ k).ι) ((idealSheafD k).comap (opensAwayQ k).ι)

lemma genericPoint_mem_goodOpen : genericPoint (projectiveThreeSpace k) ∈ goodOpen k := by
  have := nonempty_opensAwayQ k
  have hne := nonempty_awayFromCentres_comap k (opensAwayQ k).ι (genericPoint_mem_awayFromCentres k)
  have hne' : (goodOpen k : Set (projectiveThreeSpace k)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, x, hx, rfl⟩
  exact ((genericPoint_spec (projectiveThreeSpace k)).mem_open_set_iff (goodOpen k).2).2 (by simpa using hne')

/-- Hironaka's threefold is isomorphic to `ℙ³` over this open subset. -/
instance isIso_hironakaMorphism_restrict : IsIso (hironakaMorphism k ∣_ goodOpen k) := by
  let U' := awayFromCentres ((idealSheafC k).comap (opensAwayQ k).ι) ((idealSheafD k).comap (opensAwayQ k).ι)
  have h₀ : IsIso (towerAwayQ k ∣_ U') := isIso_strictTower_restrict _ _
  have h₁ : IsPullback (towerAwayQ k ∣_ U') ((towerAwayQ k ⁻¹ᵁ U').ι ≫ ιAwayQ k) (U'.ι ≫ (opensAwayQ k).ι)
      (hironakaMorphism k) := (isPullback_morphismRestrict (towerAwayQ k) U').paste_vert (isPullback_awayQ k)
  have h₂ := isPullback_morphismRestrict (hironakaMorphism k) (goodOpen k)
  let e : U'.toScheme ≅ (goodOpen k).toScheme := (opensAwayQ k).ι.isoImage U'
  have he : e.hom ≫ (goodOpen k).ι = U'.ι ≫ (opensAwayQ k).ι := (opensAwayQ k).ι.isoImage_hom_ι U'
  have h₃ : IsPullback ((towerAwayQ k ⁻¹ᵁ U').ι ≫ ιAwayQ k) (towerAwayQ k ∣_ U' ≫ e.hom) (hironakaMorphism k)
      (goodOpen k).ι :=
    h₁.flip.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp) (by simp [he])
  have h₄ : (h₃.isoIsPullback _ _ h₂.flip).hom ≫ hironakaMorphism k ∣_ goodOpen k = towerAwayQ k ∣_ U' ≫ e.hom :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have h₅ : IsIso (towerAwayQ k ∣_ U' ≫ e.hom) := IsIso.comp_isIso' h₀ inferInstance
  rw [← h₄] at h₅
  exact IsIso.of_isIso_comp_left (h₃.isoIsPullback _ _ h₂.flip).hom _

instance isSeparated_hironakaMorphism : IsSeparated (hironakaMorphism k) :=
  have := isProper_hironakaMorphism k
  inferInstance

/-- Two maps to Hironaka's threefold over `ℙ³` are equal, if they take some point to the good open subset. -/
theorem hom_ext_hironaka {Z : Scheme.{u}} [IsIntegral Z] {u v : Z ⟶ hironakaThreefold k}
    (h : u ≫ hironakaMorphism k = v ≫ hironakaMorphism k) (z : Z) (hz : (u ≫ hironakaMorphism k) z ∈ goodOpen k) : u = v :=
  hom_ext_of_isIso_restrict (hironakaMorphism k) h z hz

/-- The generic point of `ℙ³` is the image of a point of `V`. -/
lemma exists_map_eq_genericPoint : ∃ x : hironakaThreefold k, hironakaMorphism k x = genericPoint (projectiveThreeSpace k) := by
  obtain ⟨x, hx⟩ := (hironakaMorphism k ∣_ goodOpen k).surjective ⟨_, genericPoint_mem_goodOpen k⟩
  refine ⟨x.1, ?_⟩
  have e := congr($(morphismRestrict_ι (hironakaMorphism k) (goodOpen k)) x)
  exact e.symm.trans (congrArg Subtype.val hx)

lemma exists_ιAwayQ_eq (x : hironakaThreefold k) (hx : hironakaMorphism k x ∈ opensAwayQ k) : ∃ y, ιAwayQ k y = x := by
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (isPullback_awayQ k) ⟨hironakaMorphism k x, hx⟩ x rfl
  exact ⟨y, hy⟩

lemma exists_ιAwayP_eq (x : hironakaThreefold k) (hx : hironakaMorphism k x ∈ opensAwayP k) : ∃ y, ιAwayP k y = x := by
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback (isPullback_awayP k) ⟨hironakaMorphism k x, hx⟩ x rfl
  exact ⟨y, hy⟩

lemma genericPoint_mem_opensAwayQ : genericPoint (projectiveThreeSpace k) ∈ opensAwayQ k :=
  ((genericPoint_spec (projectiveThreeSpace k)).mem_open_set_iff (opensAwayQ k).2).2 (by
    obtain ⟨x⟩ := nonempty_opensAwayQ k
    exact ⟨x.1, trivial, x.2⟩)

lemma genericPoint_mem_opensAwayP : genericPoint (projectiveThreeSpace k) ∈ opensAwayP k :=
  ((genericPoint_spec (projectiveThreeSpace k)).mem_open_set_iff (opensAwayP k).2).2 (by
    obtain ⟨x⟩ := nonempty_opensAwayP k
    exact ⟨x.1, trivial, x.2⟩)

instance irreducibleSpace_hironakaThreefold : IrreducibleSpace (hironakaThreefold k) := by
  obtain ⟨x₀, hx₀⟩ := exists_map_eq_genericPoint k
  have hQ : IsPreirreducible (Set.range (ιAwayQ k)) := by
    rw [← Set.image_univ]
    exact (PreirreducibleSpace.isPreirreducible_univ).image _ (ιAwayQ k).continuous.continuousOn
  have hP : IsPreirreducible (Set.range (ιAwayP k)) := by
    rw [← Set.image_univ]
    exact (PreirreducibleSpace.isPreirreducible_univ).image _ (ιAwayP k).continuous.continuousOn
  have hxQ : x₀ ∈ Set.range (ιAwayQ k) := exists_ιAwayQ_eq k x₀ (hx₀ ▸ genericPoint_mem_opensAwayQ k)
  have hxP : x₀ ∈ Set.range (ιAwayP k) := exists_ιAwayP_eq k x₀ (hx₀ ▸ genericPoint_mem_opensAwayP k)
  -- every nonempty open subset meets the first part
  have key (A : Set (hironakaThreefold k)) (hA : IsOpen A) (hne : A.Nonempty) : (Set.range (ιAwayQ k) ∩ A).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hcov : hironakaMorphism k x ∈ opensAwayQ k ⊔ opensAwayP k := by rw [opensAwayQ_sup_opensAwayP]; trivial
    rcases hcov with h | h
    · exact ⟨x, exists_ιAwayQ_eq k x h, hx⟩
    · obtain ⟨z, hz, hzQ, hzA⟩ := hP _ A (ιAwayQ k).isOpenEmbedding.isOpen_range hA ⟨x₀, hxP, hxQ⟩
        ⟨x, exists_ιAwayP_eq k x h, hx⟩
      exact ⟨z, hzQ, hzA⟩
  refine { toNonempty := ⟨x₀⟩, isPreirreducible_univ := fun A B hA hB hA' hB' ↦ ?_ }
  obtain ⟨a, -, ha⟩ := hA'
  obtain ⟨b, -, hb⟩ := hB'
  obtain ⟨z, -, hz⟩ := hQ A B hA hB (key A hA ⟨a, ha⟩) (key B hB ⟨b, hb⟩)
  exact ⟨z, trivial, hz⟩

/-- Hironaka's threefold is integral. -/
instance isIntegral_hironakaThreefold : IsIntegral (hironakaThreefold k) := by
  have : Smooth (hironakaMorphism k ≫ threeSpaceToSpec k) := smooth_hironakaThreefold k
  have : IsReduced (hironakaThreefold k) := isReduced_of_smooth (hironakaMorphism k ≫ threeSpaceToSpec k)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

section Symmetry

lemma swapMap_genericPoint : swapMap k (genericPoint (projectiveThreeSpace k)) = genericPoint (projectiveThreeSpace k) :=
  genericPoint_eq_of_isOpenImmersion (swapMap k)

lemma swapMap_injective : Function.Injective (swapMap k) := (swapMap k).isOpenEmbedding.injective

/-- The swap takes the complement of `Q` to the complement of `P`. -/
lemma range_opensAwayQ_swapMap : Set.range ((opensAwayQ k).ι ≫ swapMap k) ⊆ Set.range (opensAwayP k).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  intro h
  have h1 : swapMap k x.1 = pointP k := h
  rw [← swapMap_pointQ] at h1
  exact x.2 (swapMap_injective k h1)

/-- The swap takes the complement of `P` to the complement of `Q`. -/
lemma range_opensAwayP_swapMap : Set.range ((opensAwayP k).ι ≫ swapMap k) ⊆ Set.range (opensAwayQ k).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  intro h
  have h1 : swapMap k x.1 = pointQ k := h
  rw [← swapMap_pointP] at h1
  exact x.2 (swapMap_injective k h1)

/-- The symmetry on the part of the threefold away from `Q`. -/
lemma exists_swap_awayQ : ∃ s : chartAwayQ k ⟶ hironakaThreefold k,
    s ≫ hironakaMorphism k = ιAwayQ k ≫ hironakaMorphism k ≫ swapMap k := by
  let g := IsOpenImmersion.lift (opensAwayP k).ι ((opensAwayQ k).ι ≫ swapMap k) (range_opensAwayQ_swapMap k)
  have hg : g ≫ (opensAwayP k).ι = (opensAwayQ k).ι ≫ swapMap k := IsOpenImmersion.lift_fac _ _ _
  have hgo : IsOpenImmersion g := by
    have : IsOpenImmersion (g ≫ (opensAwayP k).ι) := by rw [hg]; infer_instance
    exact IsOpenImmersion.of_comp g (opensAwayP k).ι
  have hC : ((idealSheafD k).comap (opensAwayP k).ι).comap g = (idealSheafC k).comap (opensAwayQ k).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hg, Scheme.IdealSheafData.comap_comp, comap_idealSheafD_swapMap]
  have hD : ((idealSheafC k).comap (opensAwayP k).ι).comap g = (idealSheafD k).comap (opensAwayQ k).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hg, Scheme.IdealSheafData.comap_comp, comap_idealSheafC_swapMap]
  have h := exists_isPullback_strictTower g ((idealSheafD k).comap (opensAwayP k).ι) ((idealSheafC k).comap (opensAwayP k).ι)
  rw [hC, hD] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨t ≫ ιAwayP k, ?_⟩
  have h1 : t ≫ towerAwayP k = towerAwayQ k ≫ g := ht.w.symm
  rw [Category.assoc, ιAwayP_hironakaMorphism, ← Category.assoc, h1, Category.assoc, hg, ιAwayQ_hironakaMorphism_assoc,
    Category.assoc]

/-- The symmetry on the part of the threefold away from `P`. -/
lemma exists_swap_awayP : ∃ s : chartAwayP k ⟶ hironakaThreefold k,
    s ≫ hironakaMorphism k = ιAwayP k ≫ hironakaMorphism k ≫ swapMap k := by
  let g := IsOpenImmersion.lift (opensAwayQ k).ι ((opensAwayP k).ι ≫ swapMap k) (range_opensAwayP_swapMap k)
  have hg : g ≫ (opensAwayQ k).ι = (opensAwayP k).ι ≫ swapMap k := IsOpenImmersion.lift_fac _ _ _
  have hgo : IsOpenImmersion g := by
    have : IsOpenImmersion (g ≫ (opensAwayQ k).ι) := by rw [hg]; infer_instance
    exact IsOpenImmersion.of_comp g (opensAwayQ k).ι
  have hC : ((idealSheafD k).comap (opensAwayQ k).ι).comap g = (idealSheafC k).comap (opensAwayP k).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hg, Scheme.IdealSheafData.comap_comp, comap_idealSheafD_swapMap]
  have hD : ((idealSheafC k).comap (opensAwayQ k).ι).comap g = (idealSheafD k).comap (opensAwayP k).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hg, Scheme.IdealSheafData.comap_comp, comap_idealSheafC_swapMap]
  have h := exists_isPullback_strictTower g ((idealSheafC k).comap (opensAwayQ k).ι) ((idealSheafD k).comap (opensAwayQ k).ι)
  rw [hC, hD] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨t ≫ ιAwayQ k, ?_⟩
  have h1 : t ≫ towerAwayQ k = towerAwayP k ≫ g := ht.w.symm
  rw [Category.assoc, ιAwayQ_hironakaMorphism, ← Category.assoc, h1, Category.assoc, hg, ιAwayP_hironakaMorphism_assoc,
    Category.assoc]

/-- The swap of `ℙ³` lifts to Hironaka's threefold. -/
lemma exists_swapThreefold : ∃ s : hironakaThreefold k ⟶ hironakaThreefold k,
    s ≫ hironakaMorphism k = hironakaMorphism k ≫ swapMap k := by
  obtain ⟨sQ, hsQ⟩ := exists_swap_awayQ k
  obtain ⟨sP, hsP⟩ := exists_swap_awayP k
  obtain ⟨x₀, hx₀⟩ := exists_map_eq_genericPoint k
  let U (b : Bool) : (hironakaThreefold k).Opens := hironakaMorphism k ⁻¹ᵁ (if b then opensAwayQ k else opensAwayP k)
  have hxU (b : Bool) : x₀ ∈ U b := by
    change hironakaMorphism k x₀ ∈ (if b then opensAwayQ k else opensAwayP k)
    rw [hx₀]
    cases b
    · exact genericPoint_mem_opensAwayP k
    · exact genericPoint_mem_opensAwayQ k
  have hU : ⨆ b, U b = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    have hcov : hironakaMorphism k x ∈ opensAwayQ k ⊔ opensAwayP k := by rw [opensAwayQ_sup_opensAwayP]; trivial
    rcases hcov with h | h
    · exact TopologicalSpace.Opens.mem_iSup.2 ⟨true, h⟩
    · exact TopologicalSpace.Opens.mem_iSup.2 ⟨false, h⟩
  have hm (b : Bool) : ∃ m : (U b).toScheme ⟶ hironakaThreefold k,
      m ≫ hironakaMorphism k = (U b).ι ≫ hironakaMorphism k ≫ swapMap k := by
    cases b
    · exact ⟨(isoAwayP k).hom ≫ sP, by rw [Category.assoc, hsP, ← Category.assoc, isoAwayP_hom_ιAwayP]; rfl⟩
    · exact ⟨(isoAwayQ k).hom ≫ sQ, by rw [Category.assoc, hsQ, ← Category.assoc, isoAwayQ_hom_ιAwayQ]; rfl⟩
  choose m hm using hm
  let 𝒰 : (hironakaThreefold k).OpenCover := (hironakaThreefold k).openCoverOfIsOpenCover U hU
  have hcompat (b c : Bool) : pullback.fst (U b).ι (U c).ι ≫ m b = pullback.snd (U b).ι (U c).ι ≫ m c := by
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback (U b).ι (U c).ι) ⟨x₀, hxU b⟩
      ⟨x₀, hxU c⟩ rfl
    have hne : Nonempty ↥(pullback (U b).ι (U c).ι) := ⟨z⟩
    have hint : IsIntegral (pullback (U b).ι (U c).ι) :=
      @isIntegral_of_isOpenImmersion _ _ (pullback.fst (U b).ι (U c).ι ≫ (U b).ι) inferInstance inferInstance hne
    refine hom_ext_hironaka k ?_ z ?_
    · rw [Category.assoc, hm, Category.assoc, hm, ← Category.assoc, pullback.condition, Category.assoc]
    · have e : (pullback.fst (U b).ι (U c).ι ≫ m b) ≫ hironakaMorphism k =
          pullback.fst (U b).ι (U c).ι ≫ (U b).ι ≫ hironakaMorphism k ≫ swapMap k := by rw [Category.assoc, hm]
      rw [e]
      change swapMap k (hironakaMorphism k ((U b).ι (pullback.fst (U b).ι (U c).ι z))) ∈ goodOpen k
      have hz' : pullback.fst (U b).ι (U c).ι z = ⟨x₀, hxU b⟩ := hz
      rw [hz']
      change swapMap k (hironakaMorphism k x₀) ∈ goodOpen k
      rw [hx₀, swapMap_genericPoint]
      exact genericPoint_mem_goodOpen k
  refine ⟨𝒰.glueMorphisms m hcompat, 𝒰.hom_ext _ _ fun (b : Bool) ↦ ?_⟩
  have h1 : (U b).ι ≫ 𝒰.glueMorphisms m hcompat = m b := 𝒰.ι_glueMorphisms m hcompat b
  change (U b).ι ≫ 𝒰.glueMorphisms m hcompat ≫ hironakaMorphism k = (U b).ι ≫ hironakaMorphism k ≫ swapMap k
  rw [← Category.assoc, h1, hm]

/-- VIII.7.10: the symmetry of Hironaka's threefold. -/
noncomputable def swapThreefold : hironakaThreefold k ⟶ hironakaThreefold k := (exists_swapThreefold k).choose

@[reassoc]
lemma swapThreefold_comp : swapThreefold k ≫ hironakaMorphism k = hironakaMorphism k ≫ swapMap k :=
  (exists_swapThreefold k).choose_spec

/-- The square of the symmetry is the identity. -/
theorem swapThreefold_comp_swapThreefold : swapThreefold k ≫ swapThreefold k = 𝟙 _ := by
  obtain ⟨x₀, hx₀⟩ := exists_map_eq_genericPoint k
  have h : (swapThreefold k ≫ swapThreefold k) ≫ hironakaMorphism k = 𝟙 _ ≫ hironakaMorphism k := by
    rw [Category.assoc, swapThreefold_comp, swapThreefold_comp_assoc, swapMap_comp_swapMap, Category.comp_id, Category.id_comp]
  refine hom_ext_hironaka k h x₀ ?_
  rw [h, Category.id_comp, hx₀]
  exact genericPoint_mem_goodOpen k

instance isIntegral_modelSpace : IsIntegral (modelSpace k) := by
  have h := nonempty_awayFromCentres_comap k (chartP k) (genericPoint_mem_awayFromCentres k)
  rw [comap_idealSheafC_chartP, comap_idealSheafD_chartP] at h
  exact isIntegral_strictTower _ _ h

/-- The symmetry exchanges the parts of the threefold over the charts around `P` and `Q`. -/
theorem towerToVP_comp_swapThreefold : towerToVP k ≫ swapThreefold k = towerToVQ k := by
  obtain ⟨x₀, hx₀⟩ := exists_map_eq_genericPoint k
  have hgen : chartP k (genericPoint (Spec (.of (ModelRing k)))) = genericPoint (projectiveThreeSpace k) :=
    genericPoint_eq_of_isOpenImmersion (chartP k)
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (isPullback_towerToVP k) (genericPoint _) x₀ (hgen.trans hx₀.symm)
  have hz' : towerToVP k z = x₀ := hz
  have e : (towerToVP k ≫ swapThreefold k) ≫ hironakaMorphism k = towerToVP k ≫ hironakaMorphism k ≫ swapMap k := by
    rw [Category.assoc, swapThreefold_comp]
  refine hom_ext_hironaka k ?_ z ?_
  · rw [e, ← Category.assoc, ← (isPullback_towerToVP k).w, Category.assoc, chartP_comp_swapMap, (isPullback_towerToVQ k).w]
  · rw [e]
    change swapMap k (hironakaMorphism k (towerToVP k z)) ∈ goodOpen k
    rw [hz', hx₀, swapMap_genericPoint]
    exact genericPoint_mem_goodOpen k

/-- The swap is a map over `k`. -/
lemma swapMap_comp_threeSpaceToSpec : swapMap k ≫ threeSpaceToSpec k = threeSpaceToSpec k := by
  have hne : (Set.range (chartP k)).Nonempty := ⟨_, origin k, rfl⟩
  have hd : IsDominant (chartP k) := ⟨IsOpen.dense (chartP k).isOpenEmbedding.isOpen_range hne⟩
  refine ext_of_isDominant_of_isSeparated (terminal.from (Spec (.of k))) (terminal.hom_ext _ _) (chartP k) ?_
  rw [← Category.assoc, chartP_comp_swapMap, chartP_threeSpaceToSpec, chartQ_threeSpaceToSpec]

/-- The symmetry of the threefold is a map over `k`. -/
lemma swapThreefold_comp_toSpec : swapThreefold k ≫ hironakaMorphism k ≫ threeSpaceToSpec k =
    hironakaMorphism k ≫ threeSpaceToSpec k := by
  rw [swapThreefold_comp_assoc, swapMap_comp_threeSpaceToSpec]

end Symmetry

end SGA.SGA1.ExposeVIII
