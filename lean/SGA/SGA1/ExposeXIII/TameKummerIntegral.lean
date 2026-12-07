/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SectionsSpread
import SGA.SGA1.ExposeXIII.TameKummerSections
import SGA.SGA1.ExposeXIII.TameTorsorMap
import SGA.SGA1.ExposeV.QuotientResidueField

/-!
# SGA 1, Exposé XIII, 5.7: torsors over `S₁ ×_S̄ Ū`, for `S₁ ⟶ S̄` integral

Let `Ū` be as in `SGA.SGA1.ExposeXIII.TameStrictlyLocal`, and `S̄` the strict localization of `S` at the image of the point. Let
`n : Z ⟶ S̄` be an integral morphism, `U₁ = Ū ×_S̄ Z`, `P` a tame torsor on `Ū`, `Q` a torsor on `U₁` under a finite constant group, and
`P ⟶ Q` a map over `U₁ ⟶ Ū`.

* `exists_nonempty_kummer_of_sectionMap`: there is a Kummer covering `K` of `Ū` such that `Q` has a section over `K ×_Ū U₁`.

SGA says that `Q` is tame, hence trivial on the limit `Ũ ×_S̄ Z` of the Kummer coverings.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda SectionMap ConstantGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- A map from a field to an algebraically closed field extends to each algebraic extension. -/
lemma exists_comp_eq_of_isIntegral {k K Ω : Type u} [Field k] [Field K] [Field Ω] [IsAlgClosed Ω] (a : k →+* K) (b : k →+* Ω)
    (ha : a.IsIntegral) : ∃ l : K →+* Ω, l.comp a = b := by
  let _ := a.toAlgebra
  let _ := b.toAlgebra
  have hint : Algebra.IsIntegral k K := ⟨ha⟩
  have halg : Algebra.IsAlgebraic k K := Algebra.IsIntegral.isAlgebraic
  let l := IsAlgClosed.lift (R := k) (S := K) (M := Ω)
  exact ⟨l.toRingHom, RingHom.ext fun x ↦ l.commutes x⟩

/-- Geometric points with values in an algebraically closed field lift along integral morphisms, to any point of the fibre. -/
lemma exists_geometricPoint_lift_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y) (x : X) (hx : f x = y (closedPoint Ω)) :
    ∃ ζ : Spec (.of Ω) ⟶ X, ζ ≫ f = y ∧ ζ (closedPoint Ω) = x := by
  let φ := Y.descResidueField (Scheme.stalkClosedPointTo y)
  have hy : Spec.map φ ≫ Y.fromSpecResidueField _ = y := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω Y y
  let φ' := (Y.residueFieldCongr hx).hom ≫ φ
  obtain ⟨l, hl⟩ := exists_comp_eq_of_isIntegral (f.residueFieldMap x).hom φ'.hom fun t ↦ by
    let _ : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
    exact (isIntegral_residueFieldMap f x).isIntegral t
  let ψ : X.residueField x ⟶ .of Ω := CommRingCat.ofHom l
  have hψ : f.residueFieldMap x ≫ ψ = φ' := CommRingCat.hom_ext hl
  refine ⟨Spec.map ψ ≫ X.fromSpecResidueField x, ?_, Scheme.fromSpecResidueField_apply x _⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc, hψ, Spec.map_comp_assoc,
    Scheme.residueFieldCongr_fromSpecResidueField, hy]

section Level

variable {X S Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  (p : X ⟶ S) (n : Z ⟶ Spec (ξ ≫ p).strictLocalization)

variable (f) in
/-- The map `Ū ⟶ S̄`, where `S̄` is the strict localization of `S`. -/
noncomputable abbrev complementToStrict : (complementOpens ξ f : Scheme.{u}) ⟶ Spec (ξ ≫ p).strictLocalization :=
  (complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ

variable {p n} {C : Type u} [Group C] [Finite C]

/-- Let `ξ₁` be a point of `X ×_S Z` over `ξ`, and `V₁` the étale covering of `U₁ = Ū ×_S̄ Z` given by the torsor `Q`. Then `V₁` is trivial
on a Kummer covering, on the strict localization at `ξ₁`. -/
theorem exists_hasSections_of_sectionMap (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    {X' : Scheme.{u}} {g : X' ⟶ X} {p' : X' ⟶ Z} {t : Z ⟶ S} (sq : IsPullback g p' p t)
    (ξ₁ : Spec (.of Ω) ⟶ X') (h : ξ₁ ≫ g = ξ) (ht : n ≫ (ξ ≫ p).fromSpecStrictLocalization = t)
    (hn : ξ₁ ≫ p' ≫ n = (ξ ≫ p).toSpecStrictLocalization)
    {F : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} {K₁ : (pullback (complementToStrict ξ f p) n).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hK₁ : Presieve.IsSheaf (pullback (complementToStrict ξ f p) n).smallEtaleTopology (K₁ ⋙ forget GrpCat))
    (γ : ConstantGroup K₁ C) {P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology F}
    {Q : Torsor (pullback (complementToStrict ξ f p) n).smallEtaleTopology K₁}
    (Θ : SectionMap (pullback.fst (complementToStrict ξ f p) n) P.obj Q.obj)
    (hP : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
      (complementOpens ξ f) P.toSheaf) (V₁ : FEt (pullback (complementToStrict ξ f p) n))
    (eV : (etaleYoneda _).obj (fEtToEtale V₁) ≅ Q.toSheaf) :
    ∃ m : ℕ, 0 < m ∧ IsUnit (m : ξ.strictLocalization) ∧ ∀ (T : Scheme.{u}) (k : T ⟶ kummerOpen ξ (f := f) (fun _ ↦ m))
      (a : T ⟶ Spec ξ₁.strictLocalization) (z : T ⟶ pullback (complementToStrict ξ f p) n)
      (φ : Spec ξ₁.strictLocalization ⟶ Spec ξ.strictLocalization),
      φ ≫ ξ.fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ g →
      ξ₁.toSpecStrictLocalization ≫ φ = ξ.toSpecStrictLocalization →
      a ≫ φ = k ≫ kummerRestrict ξ _ ≫ (complementOpens ξ f).ι →
      z ≫ pullback.fst _ _ = k ≫ kummerRestrict ξ _ →
      z ≫ pullback.snd _ _ = a ≫ ξ₁.fromSpecStrictLocalization ≫ p' →
      HasSections (pullback.snd V₁.hom z) := by
  classical
  subst h
  let ξ := ξ₁ ≫ g
  let U₁ := complementOpens ξ₁ (pullbackFunctions g f)
  have hf₁ : IsStrictNormalCrossings p' (pullbackFunctions g f) := hf.of_isPullback sq
  have hξ₁ := mem_iUnion_zeroLocus_pullbackFunctions g ξ₁ f hξ
  let σ := g.strictLocalizationMap ξ₁
  have hσ : σ ≫ ξ.fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ g :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization _ _
  let r := complementMap g ξ₁ f
  have hr : r ≫ (complementOpens ξ f).ι = U₁.ι ≫ σ := complementMap_ι g ξ₁ f
  -- the two maps to `S̄` agree
  have hσn : σ ≫ p.strictLocalizationMap ξ = ξ₁.fromSpecStrictLocalization ≫ p' ≫ n := by
    have hto : ξ₁.toSpecStrictLocalization ≫ σ = ξ.toSpecStrictLocalization := Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap _ _
    have h₁ : σ ≫ p.strictLocalizationMap ξ ≫ (ξ ≫ p).fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ g ≫ p := by
      rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, reassoc_of% hσ]
    have h₂ : ξ₁.toSpecStrictLocalization ≫ σ ≫ p.strictLocalizationMap ξ = (ξ ≫ p).toSpecStrictLocalization := by
      rw [reassoc_of% hto, Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap]
    refine ((ξ ≫ p).existsUnique_lift_strictLocalization ξ₁.strictLocalizationToField
      (ξ₁.fromSpecStrictLocalization ≫ g ≫ p) ?_ fun z ↦ ?_).unique ⟨?_, h₂⟩ ⟨?_, ?_⟩
    · exact (ξ₁.toSpecStrictLocalization_fromSpecStrictLocalization_assoc (g ≫ p)).trans (Category.assoc _ _ _).symm
    · obtain ⟨ψ, hψ⟩ := Spec.map_surjective (σ ≫ p.strictLocalizationMap ξ)
      have h₃ : ψ ≫ ξ₁.strictLocalizationToField = (ξ ≫ p).strictLocalizationToField := by
        apply Spec.map_injective
        rw [Spec.map_comp, hψ]
        exact h₂
      exact ⟨ψ z, congr($h₃ z)⟩
    · rw [Category.assoc, h₁]
    · rw [Category.assoc, Category.assoc, ht, sq.w]
    · exact (ξ₁.toSpecStrictLocalization_fromSpecStrictLocalization_assoc (p' ≫ n)).trans hn
  have hc : r ≫ complementToStrict ξ f p = (U₁.ι ≫ ξ₁.fromSpecStrictLocalization ≫ p') ≫ n := by
    rw [complementToStrict, reassoc_of% hr, hσn]
    simp only [Category.assoc]
  let c : (U₁ : Scheme.{u}) ⟶ pullback (complementToStrict ξ f p) n := pullback.lift r (U₁.ι ≫ ξ₁.fromSpecStrictLocalization ≫ p') hc
  have hc₁ : c ≫ pullback.fst (complementToStrict ξ f p) n = r := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd (complementToStrict ξ f p) n = U₁.ι ≫ ξ₁.fromSpecStrictLocalization ≫ p' := pullback.lift_snd _ _ _
  -- the torsor on the strict localization
  have hK₂ := Scheme.isSheaf_etalePullbackGroup c hK₁
  have H₂ := SectionMap.isInverseImage_unitGroup (m := c) hK₁
  have h₂ := SectionMap.isGroupMap_unitGroup (m := c) hK₁
  let γ₂ := γ.inverseImage (H₂.isInverseImageMap_hom h₂)
  obtain ⟨Q', Θ', hΘ', hQ'⟩ := SectionMap.exists_torsor_toSheaf hK₁ hK₂ H₂ h₂ Q
  -- it is tame
  have hdvr := exists_isDiscreteValuationRing_strictLocalization ξ hf
  have hdvr' := exists_isDiscreteValuationRing_strictLocalization ξ₁ hf₁
  have hP' : IsTamelyRamifiedSheaf (ξ₁.fromSpecStrictLocalization ≫ p')
      (ξ₁.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i}) U₁
        ((etalePullback r).obj P.toSheaf) := by
    -- the strict localization is weakly étale over the change of base
    let X₁ := pullback (ξ.fromSpecStrictLocalization ≫ p) t
    let e : Spec ξ₁.strictLocalization ⟶ X₁ := pullback.lift σ (ξ₁.fromSpecStrictLocalization ≫ p') (by
      rw [reassoc_of% hσ, sq.w, Category.assoc])
    have he₁ : e ≫ pullback.fst _ _ = σ := pullback.lift_fst _ _ _
    have he₂ : e ≫ pullback.snd _ _ = ξ₁.fromSpecStrictLocalization ≫ p' := pullback.lift_snd _ _ _
    let e' : X₁ ⟶ X' := sq.lift (pullback.fst _ _ ≫ ξ.fromSpecStrictLocalization) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
    have he'₁ : e' ≫ g = pullback.fst _ _ ≫ ξ.fromSpecStrictLocalization := sq.lift_fst _ _ _
    have he'₂ : e' ≫ p' = pullback.snd _ _ := sq.lift_snd _ _ _
    have hsq : IsPullback e' (pullback.fst (ξ.fromSpecStrictLocalization ≫ p) t) g ξ.fromSpecStrictLocalization := by
      refine IsPullback.of_right (h₁₂ := p') (h₂₂ := p) (v₁₃ := t) ?_ he'₁ sq.flip
      rw [he'₂]
      exact (IsPullback.of_hasPullback (ξ.fromSpecStrictLocalization ≫ p) t).flip
    have hew : WeaklyEtale e' := MorphismProperty.of_isPullback (P := @WeaklyEtale) hsq.flip inferInstance
    have hee : e ≫ e' = ξ₁.fromSpecStrictLocalization := by
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, he'₁, reassoc_of% he₁, hσ]
      · rw [Category.assoc, he'₂, he₂]
    have hee' : WeaklyEtale (e ≫ e') := by rw [hee]; infer_instance
    have hwe : WeaklyEtale e := WeaklyEtale.of_comp e e'
    have w : (e ≫ pullback.fst _ _) ≫ ξ.fromSpecStrictLocalization ≫ p = (e ≫ pullback.snd _ _) ≫ t := by
      rw [Category.assoc, pullback.condition, Category.assoc]
    have hflat (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Z) := flat_changeOfBaseFibreMap
      (IsPullback.of_hasPullback (ξ.fromSpecStrictLocalization ≫ p) t) e w s
    have key := IsTamelyRamifiedSheaf.of_flat (p' := e ≫ pullback.snd (ξ.fromSpecStrictLocalization ≫ p) t) (U' := U₁)
      (Y' := ξ₁.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i})
      (fun Ω _ _ s y hy ↦ hdvr Ω s y hy) (fun Ω _ _ s ↦ by rw [he₂]; exact fun y hy ↦ hdvr' Ω s y hy) hP w hflat ?_ r
      (by rw [hr, he₁])
    · rw [he₂] at key
      exact key
    · ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, he₁]
      refine exists_congr fun i ↦ ?_
      rw [mem_zeroLocus_appTop_iff, ← Scheme.Hom.comp_apply, ← hσ, Scheme.Hom.comp_apply]
  have hQ't := IsTamelyRamifiedSheaf.of_sectionMap (fun Ω _ _ s y hy ↦ hdvr' Ω s y hy) hK₂ γ₂ (Θ.comp Θ' r hc₁) hP'
  let V₂ := (FEt.pullback c).obj V₁
  let e₂ : (etaleYoneda _).obj (fEtToEtale V₂) ≅ Q'.toSheaf :=
    (Scheme.etalePullbackYonedaIso c (fEtToEtale V₁)).symm ≪≫ (etalePullback c).mapIso eV ≪≫ eqToIso hQ'.symm
  obtain ⟨m, hm0, hm, hsec⟩ := (isTamelyRamifiedCovering_iff_exists_kummer ξ₁ hf₁ hξ₁ V₂).1
    ((isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering e₂).1 hQ't)
  have hsec' : HasSections (pullback.snd V₁.hom (kummerRestrict ξ₁ m ≫ c)) := (hasSections_pullback_snd_iff _ _ _).1 hsec
  have : Fintype {i | ξ₁.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} := Fintype.ofFinite _
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ ↦ hm0 i, ?_, fun T k a z φ hφ₁ hφ₂ ha hz₁ hz₂ ↦ ?_⟩
  · refine (isUnit_natCast_tameComparisonHom_iff g ξ₁ _).1 ?_
    rw [Nat.cast_prod]
    exact (IsUnit.prod_univ_iff).2 hm
  · have hφ : φ = σ := ξ₁.eq_strictLocalizationMap g hφ₁ hφ₂
    subst hφ
    have ha' : Set.range a ⊆ Set.range U₁.ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine (mem_complementOpens_iff g ξ₁ f _).1 ?_
      have h₃ : σ (a t) = (kummerRestrict ξ _ (k t)).1 := by
        have h₄ := congr($ha t)
        simp only [Scheme.Hom.comp_apply] at h₄
        exact h₄
      change σ (a t) ∈ complementOpens ξ f
      rw [h₃]
      exact (kummerRestrict ξ _ (k t)).2
    let a' : T ⟶ U₁ := IsOpenImmersion.lift U₁.ι a ha'
    have ha'₁ : a' ≫ U₁.ι = a := IsOpenImmersion.lift_fac _ _ _
    have hkr : k ≫ kummerRestrict ξ (f := f) (fun _ ↦ ∏ i, m i) = a' ≫ r := by
      rw [← cancel_mono (complementOpens ξ f).ι, Category.assoc, Category.assoc, hr, reassoc_of% ha'₁, ha]
    let k' := (isPullback_kummerComparison g ξ₁ f (∏ i, m i)).lift k a' hkr
    have hk' : k' ≫ kummerRestrict ξ₁ _ = a' := IsPullback.lift_snd _ _ _ _
    let κ := kummerOpenHom ξ₁ (kummerPow ξ₁ fun i ↦ Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    have hκ : (k' ≫ κ) ≫ kummerRestrict ξ₁ m = a' :=
      (Category.assoc _ _ _).trans ((congrArg (k' ≫ ·) (kummerOpenHom_kummerRestrict _ _)).trans hk')
    refine hsec'.pullback_snd_of_comp (k' ≫ κ)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) hκ).trans (pullback.hom_ext ?_ ?_)))
    · exact (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) hc₁).trans (hkr.symm.trans hz₁.symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) hc₂).trans (Eq.trans ?_ hz₂.symm))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ξ₁.fromSpecStrictLocalization ≫ p') ha'₁)

/-- If the étale covering given by a torsor has a section through every point over `D`, the torsor has a section over `D`. -/
lemma nonempty_of_hasSections {T : Scheme.{u}} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {Q : Torsor T.smallEtaleTopology G} {V : FEt T}
    (e : (etaleYoneda _).obj (fEtToEtale V) ≅ Q.toSheaf) (D : T.Etale) (h : HasSections (pullback.snd V.hom D.hom)) :
    Nonempty (Q.obj.obj (op D)) := by
  by_cases hD : Nonempty D.left
  · obtain ⟨d⟩ := hD
    obtain ⟨W, b, w, ⟨y⟩, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (Q.nonemptySieve_mem (Scheme.Etale.top T)) (D.hom d)
    let y' : W ⟶ fEtToEtale V := e.inv.hom.app (op W) y
    have hb : b.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
    have hy' : y'.left ≫ V.hom = W.hom := MorphismProperty.Over.w y'
    have h₁ : V.hom (y'.left w) = D.hom d := by
      refine (Scheme.Hom.comp_apply y'.left V.hom w).symm.trans (Eq.trans ?_ hw)
      exact congr($(hy'.trans hb.symm) w)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := D.hom) (y'.left w) d h₁
    obtain ⟨t, ht, -⟩ := h z
    let τ : D ⟶ fEtToEtale V := MorphismProperty.Over.homMk (t ≫ pullback.fst _ _) (by
      have h₂ : (t ≫ pullback.fst V.hom D.hom) ≫ V.hom = D.hom := by
        rw [Category.assoc, pullback.condition, reassoc_of% ht]
      exact h₂)
    exact ⟨e.hom.hom.app (op D) τ⟩
  · have hmem : (⊥ : Sieve D) ∈ T.smallEtaleTopology D :=
      (Scheme.mem_smallEtaleTopology_iff _ _).2 fun d ↦ (hD ⟨d⟩).elim
    exact ⟨(Q.isSheaf _ hmem (fun _ _ hf ↦ hf.elim) (fun _ _ _ _ _ _ _ hf ↦ hf.elim)).exists.choose⟩

section Glue

variable (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {F : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} {K₁ : (pullback (complementToStrict ξ f p) n).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hK₁ : Presieve.IsSheaf (pullback (complementToStrict ξ f p) n).smallEtaleTopology (K₁ ⋙ forget GrpCat))
  (γ : ConstantGroup K₁ C) {P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology F}
  {Q : Torsor (pullback (complementToStrict ξ f p) n).smallEtaleTopology K₁}
  (Θ : SectionMap (pullback.fst (complementToStrict ξ f p) n) P.obj Q.obj)
  (hP : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
    (complementOpens ξ f) P.toSheaf)

variable (n f p) in
/-- The map `Ū ×_S̄ Z ⟶ Spec 𝒪^{sh}_{X,x̄} ×_S̄ Z`. -/
noncomputable def complementIntegralMap : pullback (complementToStrict ξ f p) n ⟶ pullback (p.strictLocalizationMap ξ) n :=
  pullback.lift (pullback.fst _ _ ≫ (complementOpens ξ f).ι) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)

omit [IsAlgClosed Ω] [Finite ι] in
lemma complementIntegralMap_fst : complementIntegralMap ξ f p n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (complementOpens ξ f).ι :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed Ω] [Finite ι] in
lemma complementIntegralMap_snd : complementIntegralMap ξ f p n ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

omit [IsAlgClosed Ω] [Finite ι] in
lemma isPullback_complementIntegralMap : IsPullback (complementIntegralMap ξ f p n) (pullback.fst (complementToStrict ξ f p) n)
    (pullback.fst (p.strictLocalizationMap ξ) n) (complementOpens ξ f).ι := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := p.strictLocalizationMap ξ) (v₁₃ := n) ?_
    (complementIntegralMap_fst ξ) (IsPullback.of_hasPullback _ _).flip
  rw [complementIntegralMap_snd]
  exact (IsPullback.of_hasPullback (complementToStrict ξ f p) n).flip

omit [IsAlgClosed Ω] [Finite ι] in
instance isOpenImmersion_complementIntegralMap : IsOpenImmersion (complementIntegralMap ξ f p n) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_complementIntegralMap ξ).flip inferInstance

omit [IsAlgClosed Ω] in
instance quasiCompact_complementIntegralMap : QuasiCompact (complementIntegralMap ξ f p n) := by
  have : QuasiCompact (complementOpens ξ f).ι := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i))) (quasiCompact_ι_iInf_basicOpen f)
  exact MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_complementIntegralMap ξ).flip inferInstance

variable (n f p) in
/-- The inverse image on `Ū ×_S̄ Z` of a Kummer covering of `Ū`. -/
noncomputable abbrev kummerIntegral (m : ℕ) (hm : IsUnit (m : ξ.strictLocalization)) : (pullback (complementToStrict ξ f p) n).Etale :=
  (Scheme.Etale.pullback (pullback.fst (complementToStrict ξ f p) n)).obj (kummerEtale ξ f (fun _ ↦ m) fun _ ↦ hm)

include hf hξ hK₁ γ Θ hP in
/-- The torsor `Q` is trivial on a Kummer covering near each point of `Spec 𝒪^{sh} ×_S̄ Z` over the closed point. -/
theorem exists_nbhd_nonempty_kummer [IsIntegralHom n] (x₁ : ↥(pullback (p.strictLocalizationMap ξ) n))
    (hx₁ : pullback.fst (p.strictLocalizationMap ξ) n x₁ = closedPoint ξ.strictLocalization) :
    ∃ m : ℕ, 0 < m ∧ IsUnit (m : ξ.strictLocalization) ∧ ∃ W : (pullback (p.strictLocalizationMap ξ) n).Etale,
      x₁ ∈ Set.range W.hom ∧ ∀ (k : ℕ) (hk : IsUnit (k : ξ.strictLocalization)), m ∣ k →
        Nonempty (Q.obj.obj (op (Scheme.Etale.fibreProd (kummerIntegral ξ f p n k hk)
          ((Scheme.Etale.pullback (complementIntegralMap ξ f p n)).obj W)))) := by
  let π := pullback.fst (p.strictLocalizationMap ξ) n
  have hπ : IsIntegralHom π := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (p.strictLocalizationMap ξ) n).flip ‹_›
  obtain ⟨V₁, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf
    (Scheme.isLocallyConstantFiniteSheaf_torsor hK₁ (γ.isLocallyConstantFiniteSheaf hK₁) Q)
  have hVf : IsFinite V₁.hom := V₁.prop.1
  have hVe : Etale V₁.hom := V₁.prop.2
  -- the geometric point
  obtain ⟨ζ, hζ, hζx⟩ := exists_geometricPoint_lift_of_isIntegralHom π ξ.toSpecStrictLocalization x₁ (by
    rw [ξ.toSpecStrictLocalization_apply]
    exact hx₁)
  let t := n ≫ (ξ ≫ p).fromSpecStrictLocalization
  let e' : pullback (p.strictLocalizationMap ξ) n ⟶ pullback p t :=
    pullback.lift (π ≫ ξ.fromSpecStrictLocalization) (pullback.snd _ _) (by
      rw [Category.assoc, ← Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, pullback.condition_assoc])
  have he'₁ : e' ≫ pullback.fst p t = π ≫ ξ.fromSpecStrictLocalization := pullback.lift_fst _ _ _
  have he'₂ : e' ≫ pullback.snd p t = pullback.snd _ _ := pullback.lift_snd _ _ _
  let ξ₁ := ζ ≫ e'
  have hξ₁ : ξ₁ ≫ pullback.fst p t = ξ := by
    rw [Category.assoc, he'₁, reassoc_of% hζ, ξ.toSpecStrictLocalization_fromSpecStrictLocalization]
  have hξ₁' : ξ₁ ≫ pullback.snd p t ≫ n = (ξ ≫ p).toSpecStrictLocalization := by
    rw [Category.assoc, reassoc_of% he'₂, ← pullback.condition, reassoc_of% hζ, Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap]
  obtain ⟨m, hm0, hm, hsec⟩ := exists_hasSections_of_sectionMap ξ hf hξ (IsPullback.of_hasPullback p t) ξ₁ hξ₁ rfl hξ₁' hK₁ γ Θ
    hP V₁ eV
  let A := kummerIntegral ξ f p n m hm
  have hAe : Etale A.hom := A.prop
  have hAf : IsFinite A.hom := by
    have h₁ : IsFinite (kummerFEt ξ f (fun _ ↦ m) fun _ ↦ hm).hom := (kummerFEt ξ f (fun _ ↦ m) fun _ ↦ hm).prop.1
    have h₂ : IsFinite (kummerRestrict ξ (f := f) fun _ ↦ m) := h₁
    exact MorphismProperty.pullback_snd _ _ h₂
  let i : A.left ⟶ pullback (p.strictLocalizationMap ξ) n := A.hom ≫ complementIntegralMap ξ f p n
  have hjqc : QuasiCompact (complementIntegralMap ξ f p n) := quasiCompact_complementIntegralMap ξ
  have hiqc : QuasiCompact i := inferInstanceAs (QuasiCompact (A.hom ≫ complementIntegralMap ξ f p n))
  have hiqs : QuasiSeparated i := inferInstanceAs (QuasiSeparated (A.hom ≫ complementIntegralMap ξ f p n))
  let v := pullback.snd V₁.hom A.hom
  -- the map of strict localizations
  let φ : Spec ξ₁.strictLocalization ⟶ Spec ξ.strictLocalization :=
    (pullback.fst p t).strictLocalizationMap ξ₁ ≫ (Scheme.Hom.strictLocalizationIsoOfEq hξ₁).hom
  have hφ₁ : φ ≫ ξ.fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ pullback.fst p t := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization,
      Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  have hφ₂ : ξ₁.toSpecStrictLocalization ≫ φ = ξ.toSpecStrictLocalization := by
    rw [Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap_assoc,
      Scheme.Hom.toSpecStrictLocalization_strictLocalizationIsoOfEq_hom]
  have hφζ : e'.strictLocalizationMap ζ ≫ φ = ζ.fromSpecStrictLocalization ≫ π := by
    have hζ' : ζ.toSpecStrictLocalization ≫ ζ.fromSpecStrictLocalization ≫ π = ξ.toSpecStrictLocalization := by
      rw [Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization_assoc, hζ]
    refine (ξ.existsUnique_lift_strictLocalization ζ.strictLocalizationToField
      (ζ.fromSpecStrictLocalization ≫ π ≫ ξ.fromSpecStrictLocalization) ?_ fun z ↦ ?_).unique ⟨?_, ?_⟩ ⟨?_, hζ'⟩
    · exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ξ.fromSpecStrictLocalization)
        ((Category.assoc _ _ _).trans hζ')).trans ξ.toSpecStrictLocalization_fromSpecStrictLocalization))
    · obtain ⟨ψ, hψ⟩ := Spec.map_surjective (ζ.fromSpecStrictLocalization ≫ π)
      have h₁ : ψ ≫ ζ.strictLocalizationToField = ξ.strictLocalizationToField := by
        apply Spec.map_injective
        rw [Spec.map_comp, hψ]
        exact hζ'
      exact ⟨ψ z, congr($h₁ z)⟩
    · rw [Category.assoc, hφ₁, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization_assoc, he'₁]
    · exact (ζ.toSpecStrictLocalization_strictLocalizationMap_assoc e' φ).trans hφ₂
    · exact Category.assoc _ _ _
  have h₀ : HasSections (pullback.snd v (pullback.snd ζ.fromSpecStrictLocalization i)) := by
    refine (hasSections_pullback_snd_iff _ _ _).2 ?_
    let T := pullback ζ.fromSpecStrictLocalization i
    refine hsec T (pullback.snd _ _ ≫ pullback.fst _ _) (pullback.fst _ _ ≫ e'.strictLocalizationMap ζ) _ φ hφ₁ hφ₂ ?_ ?_ ?_
    · rw [Category.assoc, hφζ, pullback.condition_assoc, Category.assoc, Category.assoc, complementIntegralMap_fst]
      have h₁ : A.hom ≫ pullback.fst (complementToStrict ξ f p) n = pullback.fst (kummerRestrict ξ (f := f) fun _ ↦ m) _ ≫ kummerRestrict ξ _ :=
        pullback.condition.symm
      rw [reassoc_of% h₁]
      exact (Category.assoc _ _ _).symm
    · have h₁ : A.hom ≫ pullback.fst (complementToStrict ξ f p) n = pullback.fst (kummerRestrict ξ (f := f) fun _ ↦ m) _ ≫ kummerRestrict ξ _ :=
        pullback.condition.symm
      rw [Category.assoc, Category.assoc]
      exact congrArg (pullback.snd ζ.fromSpecStrictLocalization i ≫ ·) h₁
    · rw [Category.assoc, Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization_assoc, he'₂,
        pullback.condition_assoc, Category.assoc, complementIntegralMap_snd]
  obtain ⟨l, hl⟩ := exists_hasSections_of_strictLocalization i v ζ h₀
  refine ⟨m, hm0, hm, l.nbhd, ?_, fun k hk hmk ↦ ?_⟩
  · have h₁ : l.point.left ≫ l.nbhd.hom = ζ := Over.w l.point
    exact ⟨l.point.left (closedPoint Ω), (Scheme.Hom.comp_apply l.point.left l.nbhd.hom _).symm.trans (congr($h₁ (closedPoint Ω)).trans hζx)⟩
  · let D := Scheme.Etale.fibreProd (kummerIntegral ξ f p n k hk) ((Scheme.Etale.pullback (complementIntegralMap ξ f p n)).obj l.nbhd)
    have hl' := (hasSections_pullback_snd_iff _ _ _).1 hl
    let a₁ : D.left ⟶ (kummerIntegral ξ f p n k hk).left := (Scheme.Etale.fibreFst _ _).left
    let a₂ : D.left ⟶ ((Scheme.Etale.pullback (complementIntegralMap ξ f p n)).obj l.nbhd).left := (Scheme.Etale.fibreSnd _ _).left
    have ha₁ : a₁ ≫ (kummerIntegral ξ f p n k hk).hom = D.hom := MorphismProperty.Over.w (Scheme.Etale.fibreFst _ _)
    have ha₂ : a₂ ≫ ((Scheme.Etale.pullback (complementIntegralMap ξ f p n)).obj l.nbhd).hom = D.hom :=
      MorphismProperty.Over.w (Scheme.Etale.fibreSnd _ _)
    let κ : kummerOpen ξ (f := f) (fun _ ↦ k) ⟶ kummerOpen ξ (f := f) (fun _ ↦ m) := kummerOpenHom ξ (kummerPow ξ fun _ ↦ hmk)
    have hκ : κ ≫ (kummerEtale ξ f (fun _ ↦ m) fun _ ↦ hm).hom = (kummerEtale ξ f (fun _ ↦ k) fun _ ↦ hk).hom :=
      kummerOpenHom_kummerRestrict _ _
    let τ : D.left ⟶ A.left := pullback.lift (a₁ ≫ pullback.fst _ _ ≫ κ) D.hom (by
      rw [Category.assoc, Category.assoc, hκ, ← ha₁, Category.assoc]
      exact congrArg (a₁ ≫ ·) pullback.condition)
    have hτ : τ ≫ A.hom = D.hom := pullback.lift_snd _ _ _
    let δ : D.left ⟶ pullback l.nbhd.hom i := pullback.lift (a₂ ≫ pullback.fst _ _) τ (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, reassoc_of% hτ]
      exact congrArg (· ≫ complementIntegralMap ξ f p n) ha₂)
    have hδ : δ ≫ pullback.snd l.nbhd.hom i = τ := pullback.lift_snd _ _ _
    refine nonempty_of_hasSections eV D (hl'.pullback_snd_of_comp δ ?_)
    rw [← hτ, ← hδ, Category.assoc]
    rfl

include hf hξ hK₁ γ Θ hP in
/-- XIII 5.7, the step with `S₁`: there is a Kummer covering `K` of `Ū` such that the torsor `Q` has a section over `K ×_S̄ Z`. SGA says
that the inverse image of `Q` on the limit of these schemes is trivial. -/
theorem exists_nonempty_kummer_of_sectionMap [IsIntegralHom n] :
    ∃ (k : ℕ) (hk : IsUnit (k : ξ.strictLocalization)), 0 < k ∧ Nonempty (Q.obj.obj (op (kummerIntegral ξ f p n k hk))) := by
  classical
  let X₁ := pullback (p.strictLocalizationMap ξ) n
  let π : X₁ ⟶ Spec ξ.strictLocalization := pullback.fst (p.strictLocalizationMap ξ) n
  let j := complementIntegralMap ξ f p n
  have hπ : IsIntegralHom π := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (p.strictLocalizationMap ξ) n).flip ‹_›
  have hX₁ : IsAffine X₁ := isAffine_of_isAffineHom π
  choose m hm0 hm W hW hQ using exists_nbhd_nonempty_kummer ξ hf hξ hK₁ γ Θ hP
  -- finitely many of these neighbourhoods cover `X₁`
  let J := {x : X₁ // π x = closedPoint ξ.strictLocalization}
  let O (x : J) : Set X₁ := Set.range (W x.1 x.2).hom
  have hWe (x : J) : Etale (W x.1 x.2).hom := (W x.1 x.2).prop
  have hO (x : J) : IsOpen (O x) := (W x.1 x.2).hom.isOpenMap.isOpen_range
  have hcov : (Set.univ : Set X₁) ⊆ ⋃ x, O x := fun x _ ↦ by
    have hcl : IsClosed (π '' closure {x}) := π.isClosedMap _ isClosed_closure
    have h₁ : closedPoint ξ.strictLocalization ∈ π '' closure {x} :=
      (specializes_closedPoint (π x)).mem_closed hcl ⟨x, subset_closure rfl, rfl⟩
    obtain ⟨y, hy, hyc⟩ := h₁
    exact Set.mem_iUnion.2 ⟨⟨y, hyc⟩, (specializes_iff_mem_closure.2 hy).mem_open (hO ⟨y, hyc⟩) (hW y hyc)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO hcov
  let k := ∏ x ∈ t, m x.1 x.2
  have hk : IsUnit (k : ξ.strictLocalization) := by
    rw [Nat.cast_prod, IsUnit.prod_iff]
    exact fun x _ ↦ hm x.1 x.2
  refine ⟨k, hk, Finset.prod_pos fun x _ ↦ hm0 x.1 x.2, ?_⟩
  let A := kummerIntegral ξ f p n k hk
  let N : Scheme.{u} := A.left
  let α : N ⟶ pullback (complementToStrict ξ f p) n := A.hom
  have hAe : Etale α := A.prop
  let i : N ⟶ X₁ := α ≫ j
  let R := Scheme.etaleRestrictTorsor α Q
  -- the torsor on `K ×_S̄ Z` is trivial locally on `X₁`
  have hR : R.IsLocallyTrivialAlong X₁.smallEtaleTopology (Scheme.Etale.pullback i) := by
    refine Scheme.isLocallyTrivialAlong_etalePullback_of_forall i R fun Ω' _ _ y ↦ ?_
    obtain ⟨x, hx, w, hw⟩ : ∃ x ∈ t, y (closedPoint Ω') ∈ O x := by simpa using ht (Set.mem_univ (y (closedPoint Ω')))
    obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (W x.1 x.2).hom y w (hw.trans (congrArg y (Subsingleton.elim _ _)))
    refine ⟨W x.1 x.2, Over.homMk l hl, ?_⟩
    obtain ⟨q⟩ := hQ x.1 x.2 k hk (Finset.dvd_prod_of_mem _ hx)
    let D := (Scheme.Etale.map α).obj ((Scheme.Etale.pullback i).obj (W x.1 x.2))
    let a₁ : D ⟶ A := MorphismProperty.Over.homMk (pullback.snd (W x.1 x.2).hom i) rfl
    let a₂ : D ⟶ (Scheme.Etale.pullback j).obj (W x.1 x.2) :=
      MorphismProperty.Over.homMk (pullback.lift (pullback.fst (W x.1 x.2).hom i) (pullback.snd (W x.1 x.2).hom i ≫ α) (by
        rw [pullback.condition, Category.assoc])) (pullback.lift_snd _ _ _)
    exact ⟨Q.obj.map (Scheme.Etale.prodLift a₁ a₂).op q⟩
  let R₁ := R.pushforward (Scheme.Etale.pullback i) (Iso.refl (pushforwardGroup i (restrictGroup K₁ α))) hR
  have hR₁ := isLocallyTrivialAlong_of_isIntegralHom (f := π) R₁
  obtain ⟨V, b, v, ⟨q⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (hR₁ (Scheme.Etale.top _)) (closedPoint ξ.strictLocalization)
  have hVe : Etale V.hom := V.prop
  have hbV : b.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
  -- `V` has a section, since the base is strictly local
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom ξ.toSpecStrictLocalization v (by
    exact (congr($hbV.symm v).trans hv).trans (ξ.toSpecStrictLocalization_apply _).symm)
  obtain ⟨s, hs, -⟩ := Scheme.exists_lift_of_isStrictlyHenselian ξ.strictLocalizationToField (𝟙 _) V.hom l
    (hl.trans (Category.comp_id _).symm)
  have hq : Q.obj.obj (op ((Scheme.Etale.map α).obj ((Scheme.Etale.pullback i).obj ((Scheme.Etale.pullback π).obj V)))) := q
  let c : N ⟶ pullback V.hom π := pullback.lift ((i ≫ π) ≫ s) i
    ((Category.assoc _ _ _).trans ((congrArg ((i ≫ π) ≫ ·) hs).trans (Category.comp_id _)))
  have hc : c ≫ pullback.snd V.hom π = 𝟙 N ≫ i := by rw [pullback.lift_snd, Category.id_comp]
  let d : A ⟶ (Scheme.Etale.map α).obj ((Scheme.Etale.pullback i).obj ((Scheme.Etale.pullback π).obj V)) :=
    MorphismProperty.Over.homMk (pullback.lift c (𝟙 _) hc) (by
      change pullback.lift c (𝟙 _) hc ≫ pullback.snd (pullback.snd V.hom π) i ≫ α = α
      rw [pullback.lift_snd_assoc, Category.id_comp])
  exact ⟨Q.obj.map d.op hq⟩

end Glue

end Level

end SGA.SGA1.ExposeXIII
