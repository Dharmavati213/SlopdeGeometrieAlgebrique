/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint
import SGA.SGA1.ExposeXIII.SectionsThroughPoints

/-!
# Coverings that are trivial on a limit

Let `i : N ⟶ X` be quasi-compact and quasi-separated, `v : B ⟶ N` finite étale, and `ξ` a geometric point of `X`.

* `exists_hasSections_of_strictLocalization`: if `B` has a section through every point over `N ×_X Spec 𝒪^{sh}`, then it has a section
  through every point over `N ×_X V`, for some étale neighbourhood `V` of `ξ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X N B : Scheme.{u}} (i : N ⟶ X) [QuasiCompact i] [QuasiSeparated i] (v : B ⟶ N) [IsFinite v] [Etale v] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- The projection `B ×_X V ⟶ N ×_X V`. -/
noncomputable def nbhdOver (l : ξ.AffineEtaleNbhd) :
    (ξ.affineEtaleNbhdPullbackDiagram (v ≫ i)).obj l ⟶ (ξ.affineEtaleNbhdPullbackDiagram i).obj l :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ v) (by rw [pullback.condition, Category.assoc])

omit [QuasiCompact i] [QuasiSeparated i] [IsFinite v] [Etale v] in
lemma isPullback_nbhdOver (l : ξ.AffineEtaleNbhd) : IsPullback (nbhdSnd (v ≫ i) l) (nbhdOver i v ξ l) v (nbhdSnd i l) := by
  have h₁ : nbhdOver i v ξ l ≫ nbhdFst i l = nbhdFst (v ≫ i) l := pullback.lift_fst _ _ _
  have h₂ : nbhdOver i v ξ l ≫ nbhdSnd i l = nbhdSnd (v ≫ i) l ≫ v := pullback.lift_snd _ _ _
  refine IsPullback.of_bot (v₂₁ := nbhdFst i l) (v₂₂ := i) (h₃₁ := l.nbhd.hom) ?_ h₂.symm (IsPullback.of_hasPullback l.nbhd.hom i).flip
  rw [h₁]
  exact (IsPullback.of_hasPullback l.nbhd.hom (v ≫ i)).flip

omit [QuasiCompact i] [QuasiSeparated i] [IsFinite v] [Etale v] in
lemma isPullback_map_nbhdOver {l l' : ξ.AffineEtaleNbhd} (f : l' ⟶ l) :
    IsPullback ((ξ.affineEtaleNbhdPullbackDiagram (v ≫ i)).map f) (nbhdOver i v ξ l') (nbhdOver i v ξ l)
      ((ξ.affineEtaleNbhdPullbackDiagram i).map f) := by
  have hs (j : N ⟶ X) : (ξ.affineEtaleNbhdPullbackDiagram j).map f ≫ nbhdSnd j l = nbhdSnd j l' :=
    ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd j ξ).naturality f).trans (Category.comp_id _)
  have hs' : (ξ.affineEtaleNbhdPullbackDiagram (v ≫ i)).map f ≫ nbhdSnd (v ≫ i) l = nbhdSnd (v ≫ i) l' :=
    ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd (v ≫ i) ξ).naturality f).trans (Category.comp_id _)
  have hf : (ξ.affineEtaleNbhdPullbackDiagram (v ≫ i)).map f ≫ nbhdFst (v ≫ i) l = nbhdFst (v ≫ i) l' ≫ ξ.affineEtaleNbhdDiagram.map f :=
    (ξ.affineEtaleNbhdPullbackDiagramFst (v ≫ i)).naturality f
  have hf' : (ξ.affineEtaleNbhdPullbackDiagram i).map f ≫ nbhdFst i l = nbhdFst i l' ≫ ξ.affineEtaleNbhdDiagram.map f :=
    (ξ.affineEtaleNbhdPullbackDiagramFst i).naturality f
  have h₁ (k : ξ.AffineEtaleNbhd) : nbhdOver i v ξ k ≫ nbhdFst i k = nbhdFst (v ≫ i) k := pullback.lift_fst _ _ _
  have h₂ (k : ξ.AffineEtaleNbhd) : nbhdOver i v ξ k ≫ nbhdSnd i k = nbhdSnd (v ≫ i) k ≫ v := pullback.lift_snd _ _ _
  refine IsPullback.of_right (h₁₂ := nbhdSnd (v ≫ i) l) (h₂₂ := nbhdSnd i l) (v₁₃ := v) ?_ ?_ (isPullback_nbhdOver i v ξ l)
  · rw [hs', hs]
    exact isPullback_nbhdOver i v ξ l'
  · refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ l)).trans (hf.trans ?_))
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf').trans ?_))
      rw [← Category.assoc, h₁]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂ l)).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs i)).trans ?_))
      rw [h₂, ← Category.assoc, hs']

/-- If a finite étale covering of `N` has a section through every point over `N ×_X Spec 𝒪^{sh}`, the same holds over `N ×_X V`, for
an étale neighbourhood `V` of the point. -/
theorem exists_hasSections_of_strictLocalization (h : HasSections (pullback.snd v (pullback.snd ξ.fromSpecStrictLocalization i))) :
    ∃ l : ξ.AffineEtaleNbhd, HasSections (pullback.snd v (nbhdSnd i l)) := by
  let E := ξ.affineEtaleNbhdPullbackDiagram i
  let E' := ξ.affineEtaleNbhdPullbackDiagram (v ≫ i)
  let c := ξ.affineEtaleNbhdPullbackCone i
  let c' := ξ.affineEtaleNbhdPullbackCone (v ≫ i)
  have hc : IsLimit c := ξ.isLimitAffineEtaleNbhdPullbackCone i
  have hc' : IsLimit c' := ξ.isLimitAffineEtaleNbhdPullbackCone (v ≫ i)
  have hcπ (l : ξ.AffineEtaleNbhd) : c.π.app l ≫ nbhdSnd i l = pullback.snd ξ.fromSpecStrictLocalization i :=
    Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd i ξ l
  have hc'π (l : ξ.AffineEtaleNbhd) : c'.π.app l ≫ nbhdSnd (v ≫ i) l = pullback.snd ξ.fromSpecStrictLocalization (v ≫ i) :=
    Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd (v ≫ i) ξ l
  -- the projection of the limits
  let π : c'.pt ⟶ c.pt := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ v) (by rw [pullback.condition, Category.assoc])
  have hπ₂ : π ≫ pullback.snd ξ.fromSpecStrictLocalization i = pullback.snd ξ.fromSpecStrictLocalization (v ≫ i) ≫ v :=
    pullback.lift_snd _ _ _
  have hπ₁ : π ≫ pullback.fst ξ.fromSpecStrictLocalization i = pullback.fst ξ.fromSpecStrictLocalization (v ≫ i) :=
    pullback.lift_fst _ _ _
  have hπl (l : ξ.AffineEtaleNbhd) : c'.π.app l ≫ nbhdOver i v ξ l = π ≫ c.π.app l := by
    have h₁ : nbhdOver i v ξ l ≫ nbhdFst i l = nbhdFst (v ≫ i) l := pullback.lift_fst _ _ _
    have h₂ : nbhdOver i v ξ l ≫ nbhdSnd i l = nbhdSnd (v ≫ i) l ≫ v := pullback.lift_snd _ _ _
    have e₁ : c'.π.app l ≫ nbhdFst (v ≫ i) l = pullback.fst _ _ ≫ ξ.etaleNbhdHom l.nbhd l.point := by simp [c', pullback.map]
    have e₂ : c.π.app l ≫ nbhdFst i l = pullback.fst _ _ ≫ ξ.etaleNbhdHom l.nbhd l.point := by simp [c, pullback.map]
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (e₁.trans ?_))
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans ?_))
      rw [← Category.assoc, hπ₁]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hcπ l)).trans ?_))
      rw [hπ₂, ← Category.assoc, hc'π]
  have hsq : IsPullback (pullback.snd ξ.fromSpecStrictLocalization (v ≫ i)) π v (pullback.snd ξ.fromSpecStrictLocalization i) := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst ξ.fromSpecStrictLocalization i) (v₂₂ := i) (h₃₁ := ξ.fromSpecStrictLocalization) ?_
      hπ₂.symm (IsPullback.of_hasPullback ξ.fromSpecStrictLocalization i).flip
    rw [hπ₁]
    exact (IsPullback.of_hasPullback ξ.fromSpecStrictLocalization (v ≫ i)).flip
  have hπs : HasSections π := by
    refine HasSections.of_isPullback (a := hsq.lift (pullback.snd _ _) π (by rw [hπ₂]) ≫ hsq.isoPullback.hom) (b := 𝟙 _) ?_ h
    have h₁ : hsq.lift (pullback.snd _ _) π (by rw [hπ₂]) = 𝟙 _ := by
      apply hsq.hom_ext <;> simp
    rw [h₁, Category.id_comp]
    exact IsPullback.of_horiz_isIso ⟨by rw [hsq.isoPullback_hom_snd, Category.comp_id]⟩
  -- every point of the limit lies on a section that comes from some neighbourhood
  have hloc (z : c'.pt) : ∃ (l : ξ.AffineEtaleNbhd) (γ : E.obj l ⟶ E'.obj l), γ ≫ nbhdOver i v ξ l = 𝟙 _ ∧
      c'.π.app l z ∈ Set.range γ := by
    obtain ⟨s, hs, y, rfl⟩ := hπs z
    have hf : LocallyOfFinitePresentation v := inferInstance
    obtain ⟨l, g, hg₁, hg₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation E
      (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd i ξ) v c hc (s ≫ pullback.snd ξ.fromSpecStrictLocalization (v ≫ i)) (by
        ext l
        refine (hcπ l).trans ?_
        change _ = (s ≫ pullback.snd ξ.fromSpecStrictLocalization (v ≫ i)) ≫ v
        rw [Category.assoc, ← hπ₂, reassoc_of% hs])
    let γ : E.obj l ⟶ E'.obj l := (isPullback_nbhdOver i v ξ l).lift g (𝟙 _) (hg₂.trans (Category.id_comp _).symm)
    have hγ₁ : γ ≫ nbhdSnd (v ≫ i) l = g := (isPullback_nbhdOver i v ξ l).lift_fst _ _ _
    have hγ₂ : γ ≫ nbhdOver i v ξ l = 𝟙 _ := (isPullback_nbhdOver i v ξ l).lift_snd _ _ _
    refine ⟨l, γ, hγ₂, c.π.app l y, ?_⟩
    have h₁ : c.π.app l ≫ γ = s ≫ c'.π.app l := by
      apply (isPullback_nbhdOver i v ξ l).hom_ext
      · rw [Category.assoc, hγ₁, hg₁, Category.assoc, hc'π]
      · rw [Category.assoc, hγ₂, Category.assoc, hπl, reassoc_of% hs, Category.comp_id]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₁ y).trans (Scheme.Hom.comp_apply _ _ _))
  choose l γ hγ hz using hloc
  have hEt (k : ξ.AffineEtaleNbhd) : Etale (nbhdOver i v ξ k) := MorphismProperty.of_isPullback (isPullback_nbhdOver i v ξ k) inferInstance
  have hγet (z : c'.pt) : Etale (γ z) := by
    have : Etale (γ z ≫ nbhdOver i v ξ (l z)) := by rw [hγ]; infer_instance
    exact Etale.of_comp (γ z) (nbhdOver i v ξ (l z))
  let R (z : c'.pt) : Set (E'.obj (l z)) := Set.range (γ z)
  have hR (z : c'.pt) : IsOpen (R z) := (γ z).isOpenMap.isOpen_range
  -- finitely many are enough
  have hcomp : CompactSpace c'.pt := Scheme.compactSpace_of_isLimit E' c' hc'
  let O (z : c'.pt) : Set c'.pt := {x | c'.π.app (l z) x ∈ R z}
  have hO (z : c'.pt) : IsOpen (O z) := (hR z).preimage (c'.π.app (l z)).continuous
  have hOz (z : c'.pt) : z ∈ O z := hz z
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun z _ ↦ Set.mem_iUnion.2 ⟨z, hOz z⟩
  classical
  obtain ⟨l₀, hl₀⟩ := IsCofiltered.inf_objs_exists (t.image l)
  have hl₀' (z : t) : Nonempty (l₀ ⟶ l z) := hl₀ (Finset.mem_image_of_mem l z.2)
  let Z : Set (E'.obj l₀) := ⋂ z : t, (E'.map (hl₀' z).some ⁻¹' R z)ᶜ
  have hZ : IsClosed Z := isClosed_iInter fun z ↦ ((hR z).preimage (E'.map (hl₀' z).some).continuous).isClosed_compl
  have hcE' : CompactSpace (E'.obj l₀) := inferInstance
  obtain ⟨k, hk⟩ := Scheme.exists_preimage_inter_eq_empty hc' (j := l₀) ⊤ (by simpa using isCompact_univ) hZ (by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨z, hzt, hxz⟩ : ∃ z ∈ t, x ∈ O z := by simpa using ht (Set.mem_univ x)
    have h₁ := Set.mem_iInter.1 hx.2 ⟨z, hzt⟩
    refine h₁ ?_
    have h₂ : E'.map (hl₀' ⟨z, hzt⟩).some (c'.π.app l₀ x) = c'.π.app (l z) x :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(c'.w (hl₀' ⟨z, hzt⟩).some) x)
    change E'.map (hl₀' ⟨z, hzt⟩).some (c'.π.app l₀ x) ∈ R z
    rw [h₂]
    exact hxz)
  refine ⟨k.left, ?_⟩
  -- sections on `E_k`
  have hsec : HasSections (nbhdOver i v ξ k.left) := by
    intro x
    have h₁ : E'.map k.hom x ∉ Z := fun hx ↦ by
      have h₂ : x ∈ E'.map k.hom ⁻¹' (((⊤ : (E'.obj l₀).Opens) : Set (E'.obj l₀)) ∩ Z) := ⟨trivial, hx⟩
      rw [hk] at h₂
      exact h₂
    obtain ⟨z, hz'⟩ : ∃ z : t, E'.map (hl₀' z).some (E'.map k.hom x) ∈ R z := by
      simpa [Z] using h₁
    let f : k.left ⟶ l z := k.hom ≫ (hl₀' z).some
    have hfx : E'.map f x ∈ R z := by
      have h₃ : E'.map f x = E'.map (hl₀' z).some (E'.map k.hom x) := by
        rw [← Scheme.Hom.comp_apply, ← E'.map_comp]
      rw [h₃]
      exact hz'
    have hsq' := isPullback_map_nbhdOver i v ξ f
    let γ' : E.obj k.left ⟶ E'.obj k.left := hsq'.lift (E.map f ≫ γ z) (𝟙 _) (by
      rw [Category.assoc, hγ, Category.comp_id, Category.id_comp])
    have hγ'₁ : γ' ≫ E'.map f = E.map f ≫ γ z := hsq'.lift_fst _ _ _
    have hγ'₂ : γ' ≫ nbhdOver i v ξ k.left = 𝟙 _ := hsq'.lift_snd _ _ _
    have hsq'' : IsPullback (E.map f) γ' (γ z) (E'.map f) := by
      refine IsPullback.of_bot (v₂₁ := nbhdOver i v ξ k.left) (v₂₂ := nbhdOver i v ξ (l z)) (h₃₁ := E.map f) ?_ hγ'₁.symm hsq'
      rw [hγ'₂, hγ]
      exact IsPullback.of_vert_isIso ⟨by simp⟩
    obtain ⟨y, hy⟩ := hfx
    obtain ⟨y', -, hy'⟩ := Scheme.exists_preimage_of_isPullback hsq'' y x hy
    exact ⟨γ', hγ'₂, y', hy'⟩
  have hsqk := isPullback_nbhdOver i v ξ k.left
  refine HasSections.of_isPullback (a := hsqk.isoPullback.inv) (b := 𝟙 _) ?_ hsec
  exact IsPullback.of_horiz_isIso ⟨by rw [hsqk.isoPullback_inv_snd, Category.comp_id]⟩

end SGA.SGA1.ExposeXIII
