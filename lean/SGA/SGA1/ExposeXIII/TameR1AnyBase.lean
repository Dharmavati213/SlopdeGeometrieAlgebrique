/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameR1Model
import SGA.Foundations.FiniteQuasiSeparated

/-!
# SGA 1, Exposé XIII, 2.9 over any base

Let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to `S`, and `F` a locally constant
constructible sheaf of finite groups on `U`, whose orders are invertible on `S`, tamely ramified relative to `S`. The base `S` is any
scheme.

* `isLocallyConstantFiniteSheaf_directImageR1_of_isTamelyRamifiedSheaf_of_isLGroup`: **XIII 2.9**, as SGA states it. `R¹f_* F` is locally
  constant with finite values, and `(F, f)` is cohomologically proper relative to `S` in dimension `≤ 1`.

The proof. On an affine part `Spec A` of `S`, the divisor comes from a noetherian ring `B ⊆ A`, and `U` is the limit of the models
`U_{B'}` over the finitely generated `B ⊆ B' ⊆ A`. The finite étale covering `W` which represents the sheaf of sets of `F` comes from
a stage (Stacks 01ZM). So do the unit section, the inverse map and the product map of `F`, seen as morphisms between finite étale
coverings (Stacks 01ZC). At a stage below all of these, and where the orders of the local values of `F` are invertible, the sections
of `F` which come from the stage form a sheaf of groups `G` (`modelGroup`) whose inverse image is `F`. `G` is a locally constant sheaf of
finite groups (`exists_constantGroup_of_isLocallyConstantFiniteSheaf`) whose orders are invertible on the stage
(`isLocallyConstantLGroup_of_sectionMap`), and it is tame (2.3 a), in the form `isTameAboveMaximalPoints_of_isPullback`). So the
noetherian 2.9 applies to `G`, and `R¹` commutes with the change of base (`isLocallyConstantFiniteSheaf_directImageR1_of_tameModel`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback IsLocallyConstantFiniteSheaf SectionMap etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f] {U : X.Opens}
  (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)

include hY in
/-- 2.9 for a tame sheaf of groups, over an affine base. -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup_of_affine {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (hL : IsLocallyConstantLGroup (primesInvertibleOn (Spec (.of A))) F)
    (htame : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U (groupSheaf hF)) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) hF) := by
  classical
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hUc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 (QuasiCompact.compactSpace_of_compactSpace U.ι)
  have hUc' : CompactSpace (U : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace U.ι
  -- the orders of the local values of `F` divide `N`, a unit of `A`
  obtain ⟨N, hN0, hNL, hNF⟩ := exists_dvd_of_isLocallyConstantLGroup hL
  obtain ⟨a, ha⟩ : ∃ a : A, (N : A) * a = 1 := (isUnit_natCast_of_forall_prime_dvd hN0 hNL).exists_right_inv
  -- the noetherian model of the divisor
  obtain ⟨B, X₀, f₀, U₀, e, hf₁, hf₂, hU₀, hY₀, hsq, rfl⟩ := exists_normalCrossings_noetherianModel ℤ A f hUc hY
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hq₀ : QuasiCompact U₀.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY₀
  let E := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let c := Algebra.FGSubalgebra.specCone ℤ A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  let j₀ : (Algebra.FGSubalgebra ℤ A)ᵒᵖ := op B
  let p : (U₀ : Scheme.{u}) ⟶ E.obj j₀ := U₀.ι ≫ f₀
  have he : IsPullback (e ∣_ U₀) ((e ⁻¹ᵁ U₀).ι ≫ f) p (c.π.app j₀) := (isPullback_morphismRestrict e U₀).paste_vert hsq
  have hpqc : QuasiCompact p := by
    have h₁ : QuasiCompact f₀ := inferInstance
    exact inferInstanceAs (QuasiCompact (U₀.ι ≫ f₀))
  have hpqs : QuasiSeparated p := by
    have h₁ : QuasiSeparated U₀.ι := inferInstance
    have h₂ : QuasiSeparated f₀ := inferInstance
    exact inferInstanceAs (QuasiSeparated (U₀.ι ≫ f₀))
  -- `U` is the limit of the `U₀ ×_B B'`
  let D := Scheme.baseChangeDiagramOver E p
  let c' := Scheme.baseChangeConeOver (E := E) (c := c) he
  have hc' : IsLimit c' := Scheme.isLimitBaseChangeConeOver hc he
  have hD₁ (k : Over j₀) : CompactSpace (D.obj k) := Scheme.compactSpace_baseChangeDiagram p k
  have hD₂ (k : Over j₀) : QuasiSeparatedSpace (D.obj k) := Scheme.quasiSeparatedSpace_baseChangeDiagram p k
  have hthin {k₁ k₂ : Over j₀} (u v : k₁ ⟶ k₂) : u = v := Over.OverMorphism.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  -- the finite étale covering which represents `F` comes from a finite stage `k`
  obtain ⟨V, hVfin, ⟨eV⟩⟩ := hfin.exists_etaleYoneda_iso
  have hVet : Etale V.hom := V.prop
  obtain ⟨k, Yk, qk, e₁, hqf, hqe, hpb⟩ := Scheme.exists_isPullback_of_isLimit_of_isFinite_of_etale hc' V.hom
  have hqk₁ : QuasiCompact qk := inferInstance
  have hqk₂ : QuasiSeparated qk := quasiSeparated_of_isFinite qk
  have hqk₃ : LocallyOfFinitePresentation qk := inferInstance
  let T₀ := D.obj k
  let q : (e ⁻¹ᵁ U₀ : Scheme.{u}) ⟶ T₀ := c'.π.app k
  let W : T₀.Etale := Scheme.Etale.mk qk
  have hWf : IsFinite W.hom := hqf
  let iV : V ≅ (Scheme.Etale.pullback q).obj W := MorphismProperty.Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd
  let ε : (etaleYoneda (e ⁻¹ᵁ U₀ : Scheme.{u})).obj ((Scheme.Etale.pullback q).obj W) ≅ groupSheaf hF :=
    (etaleYoneda _).mapIso iV.symm ≪≫ eV
  let τ (P : (e ⁻¹ᵁ U₀ : Scheme.{u}).Etale) : P ⟶ Scheme.Etale.top _ := (Scheme.Etale.isTerminalTop _).from P
  have hτ (P : (e ⁻¹ᵁ U₀ : Scheme.{u}).Etale) : (τ P).left = P.hom :=
    (Category.comp_id _).symm.trans (MorphismProperty.Over.w (τ P))
  -- the unit comes from a stage `l₁` (Stacks 01ZC)
  obtain ⟨α₁, hα₁, hα₁'⟩ := exists_modelSection_eq (ε := ε) (Scheme.Etale.top _) 1
  have h1sq : IsPullback q (𝟙 _) (𝟙 T₀) q := IsPullback.of_vert_isIso ⟨by simp⟩
  have hid₁ : QuasiCompact (𝟙 T₀) := MorphismProperty.id_mem @QuasiCompact T₀
  have hid₂ : QuasiSeparated (𝟙 T₀) := MorphismProperty.id_mem @QuasiSeparated T₀
  obtain ⟨l₁, b₁, hb₁, hb₁'⟩ := Scheme.exists_hom_of_isPullback hc' qk h1sq α₁ hα₁
  -- the inverse comes from a stage `l₂`
  let Y₂ : (e ⁻¹ᵁ U₀ : Scheme.{u}).Etale := (Scheme.Etale.pullback q).obj W
  have hY₂ : pullback.fst qk q ≫ W.hom = Y₂.hom ≫ q := pullback.condition
  obtain ⟨α₂, hα₂, hα₂'⟩ := exists_modelSection_eq (ε := ε) Y₂ (modelSection q W ε Y₂ (pullback.fst qk q) hY₂)⁻¹
  obtain ⟨l₂, b₂, hb₂, hb₂'⟩ := Scheme.exists_hom_of_isPullback hc' qk (IsPullback.of_hasPullback qk q) α₂ hα₂
  -- the product comes from a stage `l₃`
  let p₃ : pullback qk qk ⟶ T₀ := pullback.fst qk qk ≫ qk
  have hp₃ : Etale p₃ := inferInstance
  have hp₃₀ : IsFinite p₃ := isFinite_pullback_fst_comp qk
  have hp₃₁ : QuasiCompact p₃ := inferInstance
  have hp₃₂ : QuasiSeparated p₃ := quasiSeparated_of_isFinite p₃
  let Y₃ : (e ⁻¹ᵁ U₀ : Scheme.{u}).Etale := Scheme.Etale.mk (pullback.snd p₃ q)
  have hY₃₁ : (pullback.fst p₃ q ≫ pullback.fst qk qk) ≫ W.hom = Y₃.hom ≫ q := by
    change (pullback.fst p₃ q ≫ pullback.fst qk qk) ≫ qk = pullback.snd p₃ q ≫ q
    rw [Category.assoc]
    exact pullback.condition
  have hY₃₂ : (pullback.fst p₃ q ≫ pullback.snd qk qk) ≫ W.hom = Y₃.hom ≫ q := by
    change (pullback.fst p₃ q ≫ pullback.snd qk qk) ≫ qk = pullback.snd p₃ q ≫ q
    rw [Category.assoc, ← pullback.condition (f := qk) (g := qk)]
    exact pullback.condition
  obtain ⟨α₃, hα₃, hα₃'⟩ := exists_modelSection_eq (ε := ε) Y₃
    (modelSection q W ε Y₃ _ hY₃₁ * modelSection q W ε Y₃ _ hY₃₂)
  obtain ⟨l₃, b₃, hb₃, hb₃'⟩ := Scheme.exists_hom_of_isPullback hc' qk (IsPullback.of_hasPullback p₃ q) α₃ hα₃
  -- the final stage `kf`: below `l₁`, `l₂`, `l₃`, and the stage where `N` is invertible
  let BN : Algebra.FGSubalgebra ℤ A := ⟨B.1 ⊔ Algebra.adjoin ℤ {a}, B.2.sup ⟨{a}, by simp⟩⟩
  let kN : Over j₀ := Over.mk (homOfLE (show B ≤ BN from (le_sup_left : B.1 ≤ B.1 ⊔ Algebra.adjoin ℤ {a}))).op
  let m₁₂ := IsCofiltered.min l₁.left l₂.left
  let m₁₂₃ := IsCofiltered.min m₁₂ l₃.left
  let kf := IsCofiltered.min m₁₂₃ kN
  let g₁ : kf ⟶ l₁.left := IsCofiltered.minToLeft m₁₂₃ kN ≫ IsCofiltered.minToLeft m₁₂ l₃.left ≫
    IsCofiltered.minToLeft l₁.left l₂.left
  let g₂ : kf ⟶ l₂.left := IsCofiltered.minToLeft m₁₂₃ kN ≫ IsCofiltered.minToLeft m₁₂ l₃.left ≫
    IsCofiltered.minToRight l₁.left l₂.left
  let g₃ : kf ⟶ l₃.left := IsCofiltered.minToLeft m₁₂₃ kN ≫ IsCofiltered.minToRight m₁₂ l₃.left
  let gN : kf ⟶ kN := IsCofiltered.minToRight m₁₂₃ kN
  let gk : kf ⟶ k := g₁ ≫ l₁.hom
  -- the model at the stage `kf`
  let σ : E.obj kf.left ⟶ E.obj j₀ := E.map kf.hom
  have hsqk : IsPullback (pullback.fst f₀ σ) (pullback.snd f₀ σ) f₀ σ := .of_hasPullback f₀ σ
  have hpk : IsProper (pullback.snd f₀ σ) := MorphismProperty.pullback_snd _ _ hf₁
  have hsk : Smooth (pullback.snd f₀ σ) := MorphismProperty.pullback_snd _ _ hf₂
  let Uk : (pullback f₀ σ).Opens := pullback.fst f₀ σ ⁻¹ᵁ U₀
  have hYk : IsNormalCrossingsSupport (pullback.snd f₀ σ) (Uk : Set ↥(pullback f₀ σ))ᶜ := hY₀.of_isPullback hsqk
  have hUk : IsPullback (pullback.fst f₀ σ ∣_ U₀) (Uk.ι ≫ pullback.snd f₀ σ) p σ :=
    (isPullback_morphismRestrict _ U₀).paste_vert hsqk
  let θ : (Uk : Scheme.{u}) ≅ pullback p σ := hUk.isoPullback
  let g : X ⟶ pullback f₀ σ := pullback.lift e (f ≫ c.π.app kf.left) (by rw [Category.assoc, c.w kf.hom]; exact hsq.w)
  have hg₁ : g ≫ pullback.fst f₀ σ = e := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd f₀ σ = f ≫ c.π.app kf.left := pullback.lift_snd _ _ _
  have sq : IsPullback g f (pullback.snd f₀ σ) (c.π.app kf.left) := by
    refine IsPullback.of_right ?_ hg₂ hsqk
    rw [hg₁, c.w kf.hom]
    exact hsq
  have ht : ∀ s : E.obj kf.left, IsMaximalPointOf Set.univ s → s ∈ Set.range (c.π.app kf.left) :=
    fun s hs ↦ mem_range_specMap_of_isMaximalPointOf _ Subtype.val_injective s hs
  have hU₁ : g ⁻¹ᵁ Uk = e ⁻¹ᵁ U₀ := by
    ext x
    change pullback.fst f₀ σ (g x) ∈ U₀ ↔ e x ∈ U₀
    rw [← Scheme.Hom.comp_apply, hg₁]
  have hrange : Set.range ((e ⁻¹ᵁ U₀).ι ≫ g) ⊆ Set.range Uk.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change pullback.fst f₀ σ (((e ⁻¹ᵁ U₀).ι ≫ g) x) ∈ U₀
    rw [← Scheme.Hom.comp_apply, Category.assoc, hg₁]
    exact x.2
  let cU : ((e ⁻¹ᵁ U₀ : X.Opens) : Scheme.{u}) ⟶ Uk := IsOpenImmersion.lift Uk.ι _ hrange
  have hcU : cU ≫ Uk.ι = (e ⁻¹ᵁ U₀).ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hθ₁ : θ.hom ≫ pullback.fst p σ = pullback.fst f₀ σ ∣_ U₀ := hUk.isoPullback_hom_fst
  have hθ₂ : θ.hom ≫ pullback.snd p σ = Uk.ι ≫ pullback.snd f₀ σ := hUk.isoPullback_hom_snd
  have hcθ : cU ≫ θ.hom = c'.π.app kf := by
    rw [Scheme.baseChangeConeOver_π_app]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simp only [Category.assoc]
      rw [hθ₁, ← cancel_mono U₀.ι]
      simp only [Category.assoc, morphismRestrict_ι]
      rw [reassoc_of% hcU, hg₁]
    · rw [pullback.lift_snd]
      simp only [Category.assoc]
      rw [hθ₂, reassoc_of% hcU, hg₂]
  -- every maximal point of `Uk` comes from `U`
  have hm : ∀ t : (Uk : Scheme.{u}), IsMaximalPointOf Set.univ t → t ∈ Set.range cU := by
    intro t htm
    have hflat : Flat (Uk.ι ≫ pullback.snd f₀ σ) := inferInstance
    obtain ⟨a', ha'⟩ := ht _ (isMaximalPointOf_of_flat (Uk.ι ≫ pullback.snd f₀ σ) htm)
    obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f₀ σ) (g := c.π.app kf.left) (Uk.ι t) a'
      ((Scheme.Hom.comp_apply Uk.ι (pullback.snd f₀ σ) t).symm.trans ha'.symm)
    have hx₁ : g (sq.isoPullback.inv z) = Uk.ι t := by
      rw [← hz₁, ← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]
    have hxU : sq.isoPullback.inv z ∈ e ⁻¹ᵁ U₀ := by
      rw [← hU₁]
      change g (sq.isoPullback.inv z) ∈ (Uk : Set ↥(pullback f₀ σ))
      rw [hx₁]
      exact t.2
    refine ⟨⟨_, hxU⟩, Uk.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hcU, Scheme.Hom.comp_apply]
    exact hx₁
  -- the maps between the stages
  let n : (Uk : Scheme.{u}) ⟶ T₀ := θ.hom ≫ D.map gk
  have hmn : cU ≫ n = q := by
    change cU ≫ θ.hom ≫ D.map gk = c'.π.app k
    rw [reassoc_of% hcθ, c'.w gk]
  let m₁ := (Scheme.baseChangeConeOver (E := D) (c := c') h1sq).π.app l₁
  have hmn₁ : m₁ ≫ pullback.snd (𝟙 T₀) (D.map l₁.hom) ≫ D.map l₁.hom = q := by
    simp only [m₁, Scheme.baseChangeConeOver_π_app, pullback.lift_snd_assoc]
    exact c'.w l₁.hom
  let r₁ : (Uk : Scheme.{u}) ⟶ pullback (𝟙 T₀) (D.map l₁.hom) := pullback.lift n (θ.hom ≫ D.map g₁) (by
    rw [Category.comp_id, Category.assoc, ← D.map_comp])
  have hr₁ : r₁ ≫ pullback.snd (𝟙 T₀) (D.map l₁.hom) ≫ D.map l₁.hom = n := by
    rw [pullback.lift_snd_assoc, Category.assoc, ← D.map_comp]
  have hmr₁ : cU ≫ r₁ = m₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hmn]
      simp [m₁, q]
    · rw [Category.assoc, pullback.lift_snd, reassoc_of% hcθ, c'.w g₁]
      simp [m₁]
  let r₂ : (Uk : Scheme.{u}) ⟶ D.obj l₂.left := θ.hom ≫ D.map g₂
  have hr₂ : r₂ ≫ D.map l₂.hom = n := by
    change θ.hom ≫ D.map g₂ ≫ D.map l₂.hom = θ.hom ≫ D.map gk
    rw [← D.map_comp, hthin (g₂ ≫ l₂.hom) gk]
  have hmr₂ : cU ≫ r₂ = c'.π.app l₂.left := by
    change cU ≫ θ.hom ≫ D.map g₂ = _
    rw [reassoc_of% hcθ, c'.w g₂]
  let r₃ : (Uk : Scheme.{u}) ⟶ D.obj l₃.left := θ.hom ≫ D.map g₃
  have hr₃ : r₃ ≫ D.map l₃.hom = n := by
    change θ.hom ≫ D.map g₃ ≫ D.map l₃.hom = θ.hom ≫ D.map gk
    rw [← D.map_comp, hthin (g₃ ≫ l₃.hom) gk]
  have hmr₃ : cU ≫ r₃ = c'.π.app l₃.left := by
    change cU ≫ θ.hom ≫ D.map g₃ = _
    rw [reassoc_of% hcθ, c'.w g₃]
  -- the sections of `F` which come from `Uk` form a subgroup
  have H : IsModelGroup q W ε n cU hmn := by
    refine ⟨one_mem_modelSet_of_section hmn hmn₁ hr₁ hmr₁ b₁ hb₁ ?_,
      inv_mem_modelSet_of_section hmn (c'.w l₂.hom) hr₂ hmr₂ (pullback.fst qk (D.map l₂.hom)) (pullback.snd qk (D.map l₂.hom))
        pullback.condition (fun Z a' t h ↦ ⟨pullback.lift a' t h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩) b₂ hb₂ ?_,
      mul_mem_modelSet_of_section hmn (c'.w l₃.hom) hr₃ hmr₃ (pullback.fst p₃ (D.map l₃.hom) ≫ pullback.fst qk qk)
        (pullback.fst p₃ (D.map l₃.hom) ≫ pullback.snd qk qk) (pullback.snd p₃ (D.map l₃.hom)) ?_ ?_ ?_ b₃ hb₃ ?_⟩
    · -- the unit
      intro P β hβ
      subst hβ
      have h₁ : (P.hom ≫ m₁) ≫ b₁ = (τ P).left ≫ α₁ := by rw [Category.assoc, hb₁', hτ]
      refine (modelSection_congr _ _ h₁).trans ((map_modelSection (τ P) α₁ hα₁).symm.trans ?_)
      rw [hα₁', map_one]
    · -- the inverse
      intro P β hβ
      have hβ' : (β ≫ pullback.fst qk (D.map l₂.hom)) ≫ qk = P.hom ≫ q := by
        rw [Category.assoc, pullback.condition, reassoc_of% hβ, c'.w l₂.hom]
      let κ : P ⟶ Y₂ := MorphismProperty.Over.homMk (pullback.lift _ P.hom hβ') (pullback.lift_snd _ _ _)
      have hκ₁ : κ.left ≫ pullback.fst qk q = β ≫ pullback.fst qk (D.map l₂.hom) := pullback.lift_fst _ _ _
      have hκ₂ : κ.left ≫ pullback.snd qk q = P.hom := pullback.lift_snd _ _ _
      have hκ : κ.left ≫ (Scheme.baseChangeConeOver (E := D) (c := c') (IsPullback.of_hasPullback qk q)).π.app l₂ = β := by
        rw [Scheme.baseChangeConeOver_π_app]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hκ₁]
        · rw [Category.assoc, pullback.lift_snd, reassoc_of% hκ₂, hβ]
      have h₁ : β ≫ b₂ = κ.left ≫ α₂ := by rw [← hκ, Category.assoc, hb₂']
      refine (modelSection_congr _ _ h₁).trans ((map_modelSection κ α₂ hα₂).symm.trans ?_)
      rw [hα₂', map_inv, map_modelSection]
      exact congrArg (·⁻¹) (modelSection_congr _ _ hκ₁)
    · rw [Category.assoc]
      exact pullback.condition
    · change pullback.fst p₃ _ ≫ pullback.snd qk qk ≫ qk = _
      rw [← pullback.condition (f := qk) (g := qk)]
      exact pullback.condition
    · intro Z a₁ a₂ t h₁ h₂
      refine ⟨pullback.lift (pullback.lift a₁ a₂ (h₁.trans h₂.symm)) t ?_, ?_, ?_, ?_⟩
      · change pullback.lift a₁ a₂ _ ≫ pullback.fst qk qk ≫ qk = _
        rw [pullback.lift_fst_assoc]
        exact h₁
      · simp
      · simp
      · simp
    · -- the product
      intro P β hβ
      have hβ' : (β ≫ pullback.fst p₃ (D.map l₃.hom)) ≫ p₃ = P.hom ≫ q := by
        rw [Category.assoc, pullback.condition, reassoc_of% hβ, c'.w l₃.hom]
      let κ : P ⟶ Y₃ := MorphismProperty.Over.homMk (pullback.lift _ P.hom hβ') (pullback.lift_snd _ _ _)
      have hκ₁ : κ.left ≫ pullback.fst p₃ q = β ≫ pullback.fst p₃ (D.map l₃.hom) := pullback.lift_fst _ _ _
      have hκ₂ : κ.left ≫ pullback.snd p₃ q = P.hom := pullback.lift_snd _ _ _
      have hκ : κ.left ≫ (Scheme.baseChangeConeOver (E := D) (c := c') (IsPullback.of_hasPullback p₃ q)).π.app l₃ = β := by
        rw [Scheme.baseChangeConeOver_π_app]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hκ₁]
        · rw [Category.assoc, pullback.lift_snd, reassoc_of% hκ₂, hβ]
      have h₁ : β ≫ b₃ = κ.left ≫ α₃ := by rw [← hκ, Category.assoc, hb₃']
      refine (modelSection_congr _ _ h₁).trans ((map_modelSection κ α₃ hα₃).symm.trans ?_)
      rw [hα₃', map_mul, map_modelSection, map_modelSection]
      exact congrArg₂ (· * ·) (modelSection_congr _ _ (by rw [reassoc_of% hκ₁]))
        (modelSection_congr _ _ (by rw [reassoc_of% hκ₁]))
  -- the model `G` of `F`
  have hG := isSheaf_modelGroup H hm
  have hfinG := isLocallyConstantFiniteSheaf_modelGroup H hm
  have haN : a ∈ kf.left.unop.1 := by
    have hle : BN ≤ kf.left.unop := leOfHom gN.left.unop
    exact hle ((le_sup_right : Algebra.adjoin ℤ {a} ≤ B.1 ⊔ Algebra.adjoin ℤ {a}) (Algebra.subset_adjoin (Set.mem_singleton a)))
  have hNk : IsUnit ((N : ℕ) : kf.left.unop.1) :=
    IsUnit.of_mul_eq_one (⟨a, haN⟩ : kf.left.unop.1) (Subtype.ext (by simp [ha]))
  have hLG : IsLocallyConstantLGroup (primesInvertibleOn (E.obj kf.left)) (modelGroup H) :=
    isLocallyConstantLGroup_of_sectionMap hm hG hfinG (isInverseImage_modelSectionMap H) (isGroupMap_modelSectionMap H) hNF
      fun p hp hpN ↦ mem_primesInvertibleOn_of_dvd hNk hp hpN
  have hkN : IsLocallyNoetherian (E.obj kf.left) := by
    have : IsNoetherianRing kf.left.unop.1 := inferInstance
    exact inferInstanceAs (IsLocallyNoetherian (Spec (.of kf.left.unop.1)))
  exact isLocallyConstantFiniteSheaf_directImageR1_of_tameModel hYk sq ht hU₁ hG hfinG hLG hcU hF
    (isInverseImage_modelSectionMap H) (isGroupMap_modelSectionMap H) htame

end Affine

section Any

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)

include hY in
/-- **XIII 2.9**, over any base: let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to
`S`, and `F` a locally constant constructible sheaf of finite groups on `U`, whose orders are invertible on `S`, tamely ramified relative
to `S`. Then `R¹f_* F` is locally constant with finite values, and `(F, f)` is cohomologically proper relative to `S` in dimension `≤ 1`.

This is SGA's statement. (SGA also says that `f` is of finite presentation; a proper smooth morphism is.) Over a locally noetherian base,
it is `isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup`. -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_isTamelyRamifiedSheaf_of_isLGroup {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (hL : IsLocallyConstantLGroup (primesInvertibleOn S) F)
    (htame : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U (groupSheaf hF)) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) hF) ∧ IsCohomologicallyProperLEOneGroup (𝟙 S) (U.ι ≫ f) hF := by
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hprime : IsPrimeToResidueChars f (U : Set X)ᶜ U (groupSheaf hF) := isPrimeToResidueChars_of_isLocallyConstantLGroup hF hL
  have hcp := isCohomologicallyProperLEOneGroup_restrict_of_isProper (Y := (U : Set X)ᶜ) f (compl_compl _).symm hY hF hfin htame hprime
  refine ⟨isLocallyConstantFiniteSheaf_directImageR1 hL.isLocallyConstantIndLGroup hcp (isLocallyOneAspherical_of_smooth_base (U.ι ≫ f))
    fun s ↦ ?_, hcp⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let q : pullback f j ⟶ X := pullback.fst f j
  let f' : pullback f j ⟶ Spec (.of Γ(S, V)) := pullback.snd f j
  have hsq : IsPullback q f' f j := .of_hasPullback f j
  have hY' : IsNormalCrossingsSupport f' ((q ⁻¹ᵁ U : (pullback f j).Opens) : Set ↥(pullback f j))ᶜ := hY.of_isPullback hsq
  have hsq' : IsPullback (q ∣_ U) ((q ⁻¹ᵁ U).ι ≫ f') (U.ι ≫ f) j := (isPullback_morphismRestrict q U).paste_vert hsq
  let F' := Scheme.etalePullbackGroup (q ∣_ U) hF
  have hF' := Scheme.isSheaf_etalePullbackGroup (q ∣_ U) hF
  obtain ⟨i⟩ := nonempty_etalePullback_directImageR1_iso hsq' hF hF' (SectionMap.isInverseImage_unitGroup hF)
    (SectionMap.isGroupMap_unitGroup hF) hcp
  have hfin' : IsLocallyConstantConstructible (groupSheaf hF') := IsLocallyConstantFiniteSheaf.etalePullback hfin (q ∣_ U)
  have htame' : IsTamelyRamifiedSheaf f' ((q ⁻¹ᵁ U : (pullback f j).Opens) : Set ↥(pullback f j))ᶜ (q ⁻¹ᵁ U) (groupSheaf hF') :=
    IsTamelyRamifiedSheaf.of_isPullback hsq hY (q ∣_ U) (morphismRestrict_ι q U) htame
  have hL' : IsLocallyConstantLGroup (primesInvertibleOn (Spec (.of Γ(S, V)))) F' := by
    intro x
    obtain ⟨V₁, e₁, he₁, C, hCg, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL ((q ∣_ U) x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q ∣_ U) (g := e₁) x v hv.symm
    refine ⟨pullback (q ∣_ U) e₁, pullback.fst (q ∣_ U) e₁, inferInstance, C, hCg, ⟨z, hz⟩,
      ⟨hC.1, fun p hp hd ↦ primesInvertibleOn_subset j (hC.2 p hp hd)⟩, ?_⟩
    exact nonempty_constantGroup_of_sectionMap (G := restrictGroup F e₁) (G' := restrictGroup F' (pullback.fst (q ∣_ U) e₁))
      ((SectionMap.isInverseImage_unitGroup hF).restrict e₁ (pullback.fst (q ∣_ U) e₁) (pullback.snd (q ∣_ U) e₁) pullback.condition.symm)
      ((SectionMap.isGroupMap_unitGroup hF).restrict e₁ (pullback.fst (q ∣_ U) e₁) (pullback.snd (q ∣_ U) e₁) pullback.condition.symm) γ
  have h₁ := isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup_of_affine f' hY' hF' hfin' hL' htame'
  refine ⟨_, j, inferInstance, ?_, (h₁.of_iso i.symm).isConstructibleSheaf⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

end Any

end SGA.SGA1.ExposeXIII
