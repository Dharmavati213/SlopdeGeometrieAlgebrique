/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.SumOfCopies
import SGA.SGA1.ExposeV.FiniteQuotient
import SGA.SGA1.ExposeVIII.Effectiveness

/-!
# SGA 1, Exposé VIII.7.10: the descent datum of a group action

Let `g : S' ⟶ S` be a principal covering with group `G`: the group acts on `S'` over `S`, and `S' × G ⟶ S' ×_S S'`,
`(x, γ) ↦ (x, x γ)`, is an isomorphism. Let `a : Y ⟶ S'` be a scheme over `S'` with an action of `G` that is compatible with
the action on `S'`. This action is a descent datum on `Y` relative to `g` (`DescentDatum.ofAction`). Two points of `Y` that are
conjugate under `G` are equivalent for the descent datum (`act_mem_orbit_ofAction`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

open ExposeV (sumCopies sumCopiesToBase IsRightAction)

section Sum

variable {S' Y : Scheme.{u}} (a : Y ⟶ S') (G : Type u)

/-- The sum of copies of `Y` is the inverse image of the sum of copies of `S'`. -/
lemma isPullback_sumCopies_map : IsPullback (sumCopiesToBase Y G) (Limits.Sigma.map fun _ : G ↦ a) a
    (sumCopiesToBase S' G) := by
  let ψ : sumCopies (pullback (𝟙 S') a) G ⟶ pullback (sumCopiesToBase S' G) a :=
    Sigma.desc fun e : G ↦ pullback.map (𝟙 S') a (Sigma.desc fun _ : G ↦ 𝟙 S') a
      (Sigma.ι (fun _ : G ↦ S') e) (𝟙 Y) (𝟙 S') (by simp) (by simp)
  have hψ : IsIso ψ := ExposeV.isIso_sigmaDesc_pullbackMap_sumCopies (𝟙 S') a
  let c : sumCopies Y G ⟶ sumCopies (pullback (𝟙 S') a) G :=
    Limits.Sigma.map fun _ : G ↦ inv (pullback.snd (𝟙 S') a)
  have hc : IsIso c := inferInstance
  have hfst : c ≫ ψ ≫ pullback.fst _ _ = Limits.Sigma.map fun _ : G ↦ a := by
    refine Sigma.hom_ext _ _ fun e ↦ ?_
    have h1 : pullback.fst (𝟙 S') a = pullback.snd (𝟙 S') a ≫ a := by
      rw [← pullback.condition, Category.comp_id]
    have h2 : Sigma.ι (fun _ : G ↦ pullback (𝟙 S') a) e ≫ ψ ≫ pullback.fst _ _ =
        pullback.fst (𝟙 S') a ≫ Sigma.ι (fun _ : G ↦ S') e := by
      rw [← Category.assoc, Sigma.ι_desc]
      exact pullback.lift_fst _ _ _
    rw [← Category.assoc, Sigma.ι_map, Category.assoc, h2, h1, Category.assoc, IsIso.inv_hom_id_assoc, Sigma.ι_map]
  have hsnd : c ≫ ψ ≫ pullback.snd _ _ = sumCopiesToBase Y G := by
    refine Sigma.hom_ext _ _ fun e ↦ ?_
    have h2 : Sigma.ι (fun _ : G ↦ pullback (𝟙 S') a) e ≫ ψ ≫ pullback.snd _ _ = pullback.snd (𝟙 S') a ≫ 𝟙 Y := by
      rw [← Category.assoc, Sigma.ι_desc]
      exact pullback.lift_snd _ _ _
    rw [← Category.assoc, Sigma.ι_map, Category.assoc, h2, IsIso.inv_hom_id_assoc, Sigma.ι_desc]
  exact IsPullback.of_iso_pullback ⟨by
    refine Sigma.hom_ext _ _ fun e ↦ ?_
    simp⟩ (asIso (c ≫ ψ) ≪≫ pullbackSymmetry _ _) (by simp [← hsnd]) (by simp [← hfst])

end Sum

variable {S S' Y : Scheme.{u}} {g : S' ⟶ S} {G : Type u} [Group G] {T : G → (S' ⟶ S')}
  (hTg : ∀ γ, T γ ≫ g = g) {a : Y ⟶ S'} {t : G → (Y ⟶ Y)} (ha : ∀ γ, t γ ≫ a = a ≫ T γ)

/-- The map `S' × G ⟶ S' ×_S S'`, `(x, γ) ↦ (x, x γ)`. -/
noncomputable def actionGraph : sumCopies S' G ⟶ pullback g g :=
  Sigma.desc fun γ ↦ pullback.lift (𝟙 S') (T γ) (by rw [Category.id_comp, hTg])

lemma ι_actionGraph (γ : G) : Sigma.ι (fun _ : G ↦ S') γ ≫ actionGraph hTg =
    pullback.lift (𝟙 S') (T γ) (by rw [Category.id_comp, hTg]) := Sigma.ι_desc _ _

lemma actionGraph_fst : actionGraph hTg ≫ pullback.fst g g = sumCopiesToBase S' G :=
  Sigma.hom_ext _ _ fun γ ↦ by rw [← Category.assoc, ι_actionGraph, pullback.lift_fst]; simp

variable (a) in
/-- The map `Y × G ⟶ S' ×_S S'`, `(y, γ) ↦ (a(y), a(y) γ)`. -/
noncomputable def actionBase : sumCopies Y G ⟶ pullback g g := (Limits.Sigma.map fun _ : G ↦ a) ≫ actionGraph hTg

lemma ι_actionBase (γ : G) : Sigma.ι (fun _ : G ↦ Y) γ ≫ actionBase hTg a =
    pullback.lift a (a ≫ T γ) (by rw [Category.assoc, hTg]) := by
  rw [actionBase, Sigma.ι_map_assoc, ι_actionGraph]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

variable (t) in
/-- The map `Y × G ⟶ Y`, `(y, γ) ↦ y γ`. -/
noncomputable def actionMap : sumCopies Y G ⟶ Y := Sigma.desc t

lemma ι_actionMap (γ : G) : Sigma.ι (fun _ : G ↦ Y) γ ≫ actionMap t = t γ := Sigma.ι_desc _ _

variable (t) in
/-- The involution `(y, γ) ↦ (y γ, γ⁻¹)` of `Y × G`. -/
noncomputable def actionSwap : sumCopies Y G ⟶ sumCopies Y G :=
  Sigma.desc fun γ ↦ t γ ≫ Sigma.ι (fun _ : G ↦ Y) γ⁻¹

lemma ι_actionSwap (γ : G) : Sigma.ι (fun _ : G ↦ Y) γ ≫ actionSwap t = t γ ≫ Sigma.ι (fun _ : G ↦ Y) γ⁻¹ :=
  Sigma.ι_desc _ _

lemma actionSwap_comp_toBase : actionSwap t ≫ sumCopiesToBase Y G = actionMap t :=
  Sigma.hom_ext _ _ fun γ ↦ by rw [← Category.assoc, ι_actionSwap, ι_actionMap]; simp

variable (ht : IsRightAction t)
include ht

lemma act_comp_act_inv (γ : G) : t γ ≫ t γ⁻¹ = 𝟙 Y := by rw [← ht.map_mul, mul_inv_cancel, ht.map_one]

lemma actionSwap_comp_self : actionSwap t ≫ actionSwap t = 𝟙 (sumCopies Y G) :=
  Sigma.hom_ext _ _ fun γ ↦ by
    rw [← Category.assoc, ι_actionSwap, Category.assoc, ι_actionSwap, ← Category.assoc, act_comp_act_inv ht, inv_inv,
      Category.id_comp, Category.comp_id]

lemma actionSwap_comp_actionMap : actionSwap t ≫ actionMap t = sumCopiesToBase Y G := by
  rw [← actionSwap_comp_toBase, ← Category.assoc, actionSwap_comp_self ht, Category.id_comp]

/-- A composite of two maps `(y, γ)`, `(y γ, δ)` is `(y, γ δ)`. -/
lemma exists_composite ⦃W : Scheme.{u}⦄ (r r' : W ⟶ sumCopies Y G)
    (hr : r ≫ actionMap t = r' ≫ sumCopiesToBase Y G) :
    ∃ r'' : W ⟶ sumCopies Y G, r'' ≫ sumCopiesToBase Y G = r ≫ sumCopiesToBase Y G ∧ r'' ≫ actionMap t = r' ≫ actionMap t := by
  -- over an open subset where the two elements of `G` are constant
  let U (p : G × G) : W.Opens := r ⁻¹ᵁ (Sigma.ι (fun _ : G ↦ Y) p.1).opensRange ⊓
    r' ⁻¹ᵁ (Sigma.ι (fun _ : G ↦ Y) p.2).opensRange
  have hU : ⨆ p, U p = ⊤ := by
    refine top_le_iff.1 fun w _ ↦ ?_
    obtain ⟨γ, y, hy⟩ := ExposeV.exists_sigmaι_eq (r w)
    obtain ⟨δ, y', hy'⟩ := ExposeV.exists_sigmaι_eq (r' w)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨(γ, δ), ⟨y, hy⟩, ⟨y', hy'⟩⟩
  have hloc (p : G × G) : ∃ y : (U p).toScheme ⟶ Y, (U p).ι ≫ r = y ≫ Sigma.ι (fun _ : G ↦ Y) p.1 ∧
      (U p).ι ≫ r' = (y ≫ t p.1) ≫ Sigma.ι (fun _ : G ↦ Y) p.2 := by
    have h₁ : Set.range ((U p).ι ≫ r) ⊆ Set.range (Sigma.ι (fun _ : G ↦ Y) p.1) := by
      rintro _ ⟨w, rfl⟩
      exact w.2.1
    have h₂ : Set.range ((U p).ι ≫ r') ⊆ Set.range (Sigma.ι (fun _ : G ↦ Y) p.2) := by
      rintro _ ⟨w, rfl⟩
      exact w.2.2
    let y := IsOpenImmersion.lift (Sigma.ι (fun _ : G ↦ Y) p.1) ((U p).ι ≫ r) h₁
    let y' := IsOpenImmersion.lift (Sigma.ι (fun _ : G ↦ Y) p.2) ((U p).ι ≫ r') h₂
    have hy : y ≫ Sigma.ι (fun _ : G ↦ Y) p.1 = (U p).ι ≫ r := IsOpenImmersion.lift_fac _ _ _
    have hy' : y' ≫ Sigma.ι (fun _ : G ↦ Y) p.2 = (U p).ι ≫ r' := IsOpenImmersion.lift_fac _ _ _
    have e : y ≫ t p.1 = y' := by
      have h1 : y ≫ t p.1 = (U p).ι ≫ r ≫ actionMap t := by
        rw [← Category.assoc, ← hy, Category.assoc, ι_actionMap]
      have h2 : y' = (U p).ι ≫ r' ≫ sumCopiesToBase Y G := by
        rw [← Category.assoc, ← hy', Category.assoc]
        simp
      rw [h1, h2, hr]
    exact ⟨y, hy.symm, by rw [e, hy']⟩
  choose y hy hy' using hloc
  -- the composite is glued from the pieces
  let 𝒰 : W.OpenCover := W.openCoverOfIsOpenCover U hU
  have hker : IsPullback (sumCopiesToBase Y G) (Limits.Sigma.map fun _ : G ↦ 𝟙 Y) (𝟙 Y) (sumCopiesToBase Y G) :=
    isPullback_sumCopies_map (𝟙 Y) G
  -- the index of the composite is the product of the two indices, so it comes from the index maps to `∐_G 1`
  have hsame (p q : G × G) : pullback.fst (U p).ι (U q).ι ≫ y p ≫ Sigma.ι (fun _ : G ↦ Y) (p.1 * p.2) =
      pullback.snd (U p).ι (U q).ι ≫ y q ≫ Sigma.ι (fun _ : G ↦ Y) (q.1 * q.2) := by
    by_cases hne : Nonempty ↥(pullback (U p).ι (U q).ι)
    · obtain ⟨z⟩ := hne
      have hz : ((U p).ι (pullback.fst (U p).ι (U q).ι z) : W) = (U q).ι (pullback.snd (U p).ι (U q).ι z) :=
        congr($(pullback.condition (f := (U p).ι) (g := (U q).ι)) z)
      have hp := (pullback.fst (U p).ι (U q).ι z).2
      have hq := (pullback.snd (U p).ι (U q).ι z).2
      have e₁ : p.1 = q.1 := by
        obtain ⟨u, hu⟩ := hp.1
        obtain ⟨v, hv⟩ := hq.1
        refine ExposeV.eq_of_sigmaι_apply_eq (hu.trans ?_ |>.trans hv.symm)
        exact congrArg r hz
      have e₂ : p.2 = q.2 := by
        obtain ⟨u, hu⟩ := hp.2
        obtain ⟨v, hv⟩ := hq.2
        refine ExposeV.eq_of_sigmaι_apply_eq (hu.trans ?_ |>.trans hv.symm)
        exact congrArg r' hz
      have e : p = q := Prod.ext e₁ e₂
      subst e
      have e₃ : pullback.fst (U p).ι (U p).ι = pullback.snd (U p).ι (U p).ι := by
        rw [← cancel_mono (U p).ι, pullback.condition]
      rw [e₃]
    · have : IsEmpty ↥(pullback (U p).ι (U q).ι) := not_nonempty_iff.1 hne
      exact (isInitialOfIsEmpty (X := pullback (U p).ι (U q).ι)).hom_ext _ _
  let r'' : W ⟶ sumCopies Y G := 𝒰.glueMorphisms (fun p ↦ y p ≫ Sigma.ι (fun _ : G ↦ Y) (p.1 * p.2)) hsame
  have hr'' (p : G × G) : (U p).ι ≫ r'' = y p ≫ Sigma.ι (fun _ : G ↦ Y) (p.1 * p.2) :=
    𝒰.ι_glueMorphisms (fun p ↦ y p ≫ Sigma.ι (fun _ : G ↦ Y) (p.1 * p.2)) hsame p
  refine ⟨r'', 𝒰.hom_ext _ _ fun (p : G × G) ↦ ?_, 𝒰.hom_ext _ _ fun (p : G × G) ↦ ?_⟩
  · change (U p).ι ≫ r'' ≫ _ = (U p).ι ≫ r ≫ _
    rw [← Category.assoc, hr'', ← Category.assoc, hy]
    simp
  · change (U p).ι ≫ r'' ≫ _ = (U p).ι ≫ r' ≫ _
    rw [← Category.assoc, hr'', ← Category.assoc, hy', Category.assoc, ι_actionMap, Category.assoc, ι_actionMap,
      ht.map_mul, Category.assoc]

omit ht

lemma isPullback_toBase_actionBase [IsIso (actionGraph hTg)] :
    IsPullback (sumCopiesToBase Y G) (actionBase hTg a) a (pullback.fst g g) :=
  (isPullback_sumCopies_map a G).of_iso (Iso.refl _) (Iso.refl _) (asIso (actionGraph hTg)) (Iso.refl _) (by simp)
    (by simp [actionBase]) (by simp) (by simp [actionGraph_fst])

include ha in
lemma isPullback_actionMap_actionBase [IsIso (actionGraph hTg)] (hT : IsRightAction T) (ht : IsRightAction t) :
    IsPullback (actionMap t) (actionBase hTg a) a (pullback.snd g g) := by
  have hκ : IsIso (actionSwap t) := ⟨actionSwap t, actionSwap_comp_self ht, actionSwap_comp_self ht⟩
  refine (isPullback_toBase_actionBase hTg (a := a)).of_iso (asIso (actionSwap t)) (Iso.refl _) (pullbackSymmetry g g)
    (Iso.refl _) ?_ (Sigma.hom_ext _ _ fun γ ↦ ?_) (by simp) (by simp)
  · rw [asIso_hom, actionSwap_comp_actionMap ht, Iso.refl_hom, Category.comp_id]
  · have h1 : Sigma.ι (fun _ : G ↦ Y) γ ≫ actionSwap t ≫ actionBase hTg a =
        t γ ≫ pullback.lift a (a ≫ T γ⁻¹) (by rw [Category.assoc, hTg]) := by
      rw [← Category.assoc, ι_actionSwap, Category.assoc, ι_actionBase]
    have h2 : Sigma.ι (fun _ : G ↦ Y) γ ≫ actionBase hTg a ≫ (pullbackSymmetry g g).hom =
        pullback.lift a (a ≫ T γ) (by rw [Category.assoc, hTg]) ≫ (pullbackSymmetry g g).hom := by
      rw [← Category.assoc, ι_actionBase]
    rw [asIso_hom, h1, h2]
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd, Category.assoc, pullback.lift_fst, ha]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst, Category.assoc, pullback.lift_snd, ← Category.assoc,
        ha, Category.assoc, ← hT.map_mul, mul_inv_cancel, hT.map_one, Category.comp_id]

/-- VIII.7.10: the descent datum on `Y` given by an action of `G`, relative to a principal covering with group `G`. -/
noncomputable def DescentDatum.ofAction [IsIso (actionGraph hTg)] (ha : ∀ γ, t γ ≫ a = a ≫ T γ) (hT : IsRightAction T)
    (ht : IsRightAction t) : DescentDatum g where
  X' := Y
  a := a
  X'' := sumCopies Y G
  b := actionBase hTg a
  q₁ := sumCopiesToBase Y G
  q₂ := actionMap t
  isPullback₁ := isPullback_toBase_actionBase hTg
  isPullback₂ := isPullback_actionMap_actionBase hTg ha hT ht
  refl _ x := ⟨x ≫ Sigma.ι (fun _ : G ↦ Y) 1, by simp, by rw [Category.assoc, ι_actionMap, ht.map_one, Category.comp_id]⟩
  symm _ r := ⟨r ≫ actionSwap t, by rw [Category.assoc, actionSwap_comp_toBase],
    by rw [Category.assoc, actionSwap_comp_actionMap ht]⟩
  trans _ r r' h := exists_composite ht r r' h

/-- Two conjugate points are equivalent for the descent datum of an action. -/
lemma act_mem_orbit_ofAction [IsIso (actionGraph hTg)] (hT : IsRightAction T) (ht : IsRightAction t) (y : Y) (γ : G) :
    t γ y ∈ (DescentDatum.ofAction hTg ha hT ht).orbit y := by
  refine ⟨Sigma.ι (fun _ : G ↦ Y) γ y, ?_, ?_⟩
  · have h : Sigma.ι (fun _ : G ↦ Y) γ ≫ sumCopiesToBase Y G = 𝟙 Y := Sigma.ι_desc _ _
    exact congr($h y)
  · exact congr($(ι_actionMap (t := t) γ) y)

end SGA.SGA1.ExposeVIII
