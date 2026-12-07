/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase
import SGA.SGA1.ExposeXIII.TameTorsorsNearFromBase
import SGA.SGA1.ExposeXIII.TameR1BaseChange

/-!
# SGA 1, Exposé XIII, 2.4 1), for sheaves of groups, case a): surjectivity

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, `i : U ⟶ X`, and `F` a sheaf of groups
on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf of groups on `S`.

* `IsLocallyInverseImageOfConstructibleGroup`: this condition on `F` (condition a) of XIII 2.4).
* `isSurjectiveTameBaseChangeR1_fromBase`: the map `Ψ : k^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is surjective, on stalks, for every change
  of base.

The proof follows the one for case b) (`isSurjectiveTameBaseChangeR1`). The group `G` lives on a scheme `S₁` étale over `S`. So we work
relative to `S₁`, and only the last step, tameness on a neighbourhood, is relative to `S`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Chart

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}

variable (p U F) in
/-- Condition a) of XIII 2.4 for a sheaf of groups `F` on `U`: locally for the étale topology on `X` and on `S`, `F` is the inverse image
of a constructible sheaf of groups on `S`. That is, there are étale surjective morphisms `t : S₁ ⟶ S` and `q : X₂ ⟶ X ×_S S₁` and a
constructible sheaf of groups `G` on `S₁`, such that the restriction of `F` to `U ×_X X₂` is the inverse image of `G`. -/
def IsLocallyInverseImageOfConstructibleGroup : Prop :=
  ∃ (S₁ : Scheme.{u}) (t : S₁ ⟶ S) (_ : Etale t) (_ : Surjective t) (X₂ : Scheme.{u})
    (q : X₂ ⟶ pullback p t) (_ : Etale q) (_ : Surjective q) (G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u})
    (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat)) (_ : IsConstructibleSheaf (groupSheaf hG))
    (Φ : SectionMap (pullback.snd U.ι (q ≫ pullback.fst p t) ≫ q ≫ pullback.snd p t) (G ⋙ forget GrpCat)
      (restrictGroup F (pullback.fst U.ι (q ≫ pullback.fst p t)) ⋙ forget GrpCat)),
    Φ.IsInverseImage ∧ SectionMap.IsGroupMap (G' := restrictGroup F (pullback.fst U.ι (q ≫ pullback.fst p t))) Φ

/-- Charts for the divisor, on which the group comes from a constructible group on a scheme étale over the base. -/
theorem exists_chart_fromBase (hY : IsNormalCrossingsSupport p Y) (hloc : IsLocallyInverseImageOfConstructibleGroup p U F) (x : X) :
    ∃ (W S₁ : Scheme.{u}) (eW : W ⟶ X) (_ : Etale eW) (t : S₁ ⟶ S) (_ : Etale t) (q : W ⟶ S₁) (w₀ : W) (ι : Type) (_ : Finite ι)
      (f : ι → Γ(W, ⊤)) (G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u}) (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat))
      (Φ : SectionMap (pullback.snd U.ι eW ≫ q) (G ⋙ forget GrpCat) (restrictGroup F (pullback.fst U.ι eW) ⋙ forget GrpCat)),
      eW w₀ = x ∧ q ≫ t = eW ≫ p ∧ IsStrictNormalCrossings (eW ≫ p) f ∧ eW ⁻¹' Y = ⋃ j, W.zeroLocus {f j} ∧
        IsConstructibleSheaf (groupSheaf hG) ∧ Φ.IsInverseImage ∧
        SectionMap.IsGroupMap (G' := restrictGroup F (pullback.fst U.ι eW)) Φ := by
  obtain ⟨α, Wα, wα, hwα, hcov, hlocα⟩ := hY
  obtain ⟨α₀, w₀, hw₀⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x :)
  obtain ⟨ι, hι, f, hf, hYW⟩ := hlocα α₀
  have heα : Etale (wα α₀) := hwα α₀
  obtain ⟨S₁, t, ht, hts, X₂, q, hq, hqs, G, hG, hGc, Φ, HΦ, hΦ⟩ := hloc
  let r : X₂ ⟶ X := q ≫ pullback.fst p t
  have hr : Etale r := inferInstance
  have hrs : Surjective r := inferInstance
  obtain ⟨x₂, hx₂⟩ := hrs.surj x
  obtain ⟨w₁, hw₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := wα α₀) (g := r) w₀ x₂ (hw₀.trans hx₂.symm)
  let W := pullback (wα α₀) r
  let a : W ⟶ Wα α₀ := pullback.fst (wα α₀) r
  let b : W ⟶ X₂ := pullback.snd (wα α₀) r
  let eW : W ⟶ X := a ≫ wα α₀
  have hab : eW = b ≫ r := pullback.condition
  -- the group
  let m : pullback U.ι eW ⟶ pullback U.ι r := pullback.lift (pullback.fst U.ι eW) (pullback.snd U.ι eW ≫ b) (by
    rw [pullback.condition, hab, Category.assoc])
  have hm₁ : m ≫ pullback.fst U.ι r = pullback.fst U.ι eW := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd U.ι r = pullback.snd U.ι eW ≫ b := pullback.lift_snd _ _ _
  have hm₃ : m ≫ pullback.fst U.ι r = pullback.fst U.ι eW ≫ 𝟙 _ := hm₁.trans (Category.comp_id _).symm
  let Φr := (SectionMap.id (F ⋙ forget GrpCat)).restrict (pullback.fst U.ι r) (pullback.fst U.ι eW) m hm₃
  have HΦr : Φr.IsInverseImage := SectionMap.isInverseImage_id.restrict _ _ _ _
  have hΦr : SectionMap.IsGroupMap (G := restrictGroup F (pullback.fst U.ι r)) (G' := restrictGroup F (pullback.fst U.ι eW)) Φr :=
    SectionMap.isGroupMap_id.restrict _ _ _ _
  have hcomp : m ≫ pullback.snd U.ι r ≫ q ≫ pullback.snd p t = pullback.snd U.ι eW ≫ b ≫ q ≫ pullback.snd p t := by
    rw [reassoc_of% hm₂]
  refine ⟨W, S₁, eW, inferInstance, t, ht, b ≫ q ≫ pullback.snd p t, w₁, ι, hι, pullbackFunctions a f, G, hG, Φ.comp Φr _ hcomp, ?_, ?_,
    ?_, ?_, hGc, HΦ.comp HΦr _ hcomp, hΦ.comp hΦr _ hcomp⟩
  · rw [Scheme.Hom.comp_apply]
    exact (congrArg _ hw₁).trans hw₀
  · rw [hab]
    simp only [r, Category.assoc, pullback.condition]
  · have h₁ := hf.comp_etale a
    rwa [← Category.assoc] at h₁
  · ext z
    change (a ≫ wα α₀) z ∈ Y ↔ _
    rw [Scheme.Hom.comp_apply, Set.mem_iUnion]
    have h₁ : wα α₀ (a z) ∈ Y ↔ a z ∈ ⋃ j, (Wα α₀).zeroLocus {f j} := by
      rw [← hYW]
      rfl
    rw [h₁, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm

end Chart

section Nbhd

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {U : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X) (hξ : ξ.imagePoint ∈ ⋃ j, X.zeroLocus {f j})
  {S₁ : Scheme.{u}} {t : S₁ ⟶ S} [Etale t] {p₁ : X ⟶ S₁} (hp₁ : p₁ ≫ t = p)
  {G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat))
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ₀ : SectionMap (i ≫ p₁) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (H₀ : Φ₀.IsInverseImage) (hΦ₀ : Φ₀.IsGroupMap)
  (hGc : IsConstructibleSheaf (groupSheaf hG))

include hf hp₁ hG hF H₀ hΦ₀ hGc hξ in
/-- `exists_isTameOn_nbhd_fromBase` for a torsor on `U ×_X V_k`, for an étale neighbourhood `V_k` of the point. -/
theorem exists_isTameOn_nbhd_affine_fromBase (k : ξ.AffineEtaleNbhd)
    (P : Torsor ((ξ.affineEtaleNbhdPullbackDiagram i).obj k).smallEtaleTopology (restrictGroup F (nbhdSnd i k)))
    (hP : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p₁) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})
      (complementOpens ξ f) ((etalePullback (nbhdProj (complementIso ξ hi).hom k)).obj P.toSheaf)) :
    ∃ (V : Scheme.{u}) (v : V ⟶ k.nbhd.left) (_ : Etale v) (z : Spec (.of Ω) ⟶ V), z ≫ v = k.point.left ∧
      haveI : IsOpenImmersion (nbhdFst i k) := inferInstanceAs (IsOpenImmersion (pullback.fst k.nbhd.hom i))
      IsTameOn (v ≫ k.nbhd.hom ≫ p) (v ⁻¹' (k.nbhd.hom ⁻¹' ⋃ j, X.zeroLocus {f j})) (pullback.snd (nbhdFst i k) v)
        ((etalePullback (pullback.fst (nbhdFst i k) v)).obj P.toSheaf) := by
  let W : Scheme.{u} := k.nbhd.left
  let w : W ⟶ X := k.nbhd.hom
  have hw : Etale w := k.nbhd.prop
  let ξ₀ : Spec (.of Ω) ⟶ W := k.point.left
  have hξ₀ : ξ₀ ≫ w = ξ := Over.w k.point
  let j₀ : pullback w i ⟶ W := pullback.fst w i
  let c : pullback w i ⟶ U := pullback.snd w i
  have hc : c ≫ i = j₀ ≫ w := pullback.condition.symm
  have hfW : IsStrictNormalCrossings (w ≫ p) (pullbackFunctions w f) := hf.comp_etale w
  have hf₁ : IsStrictNormalCrossings p₁ f := IsStrictNormalCrossings.of_comp_etale t (by rwa [hp₁])
  have ht : IsTameNear ξ₀ (w ≫ p₁) (range_nbhd hi w) P.toSheaf := isTameNear_of_affineEtaleNbhd hf₁ hi k hP
  have hmem (z : W) : z ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j} ↔ w z ∈ ⋃ j, X.zeroLocus {f j} := by
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j ↦ mem_zeroLocus_appTop_iff (f j) z
  have hξ₀m : ξ₀.imagePoint ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j} := by
    rw [hmem, ← Scheme.Hom.imagePoint_comp, hξ₀]
    exact hξ
  have hcj : c ≫ i ≫ p₁ = j₀ ≫ w ≫ p₁ := by rw [reassoc_of% hc]
  have key := exists_isTameOn_nbhd_fromBase hfW (range_nbhd hi w) ξ₀ hξ₀m (p₁ := w ≫ p₁) (by rw [Category.assoc, hp₁]) hG
    (isSheaf_restrictGroup hF c) (H₀.restrictTarget c (j₀ ≫ w ≫ p₁) hcj) (hΦ₀.restrictTarget c (j₀ ≫ w ≫ p₁) hcj) hGc P ht
  obtain ⟨V, v, hv, z, hz, hVt⟩ := key
  refine ⟨V, v, hv, z, hz, IsTamelyRamifiedSheaf.congr rfl ?_ hVt⟩
  ext y
  exact hmem (v y)

end Nbhd

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

variable (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y) (hloc : IsLocallyInverseImageOfConstructibleGroup p U F)

include hU hY hloc in
/-- XIII 2.4 1) for groups, case a), surjectivity of `Ψ` on stalks: for a sheaf of groups `F` which is, locally for the étale topology on
`X` and on `S`, the inverse image of a constructible sheaf of groups on `S`. -/
theorem isSurjectiveTameBaseChangeR1_fromBase : IsSurjectiveTameBaseChangeR1 p Y hF := by
  intro S' X' U' t p' g h i' hX hU' X₁ U₁ e₁ _ e'₁ _ f₁ _ hsq P' hP' y'
  have hi' : IsOpenImmersion i' := MorphismProperty.of_isPullback hU' inferInstance
  have hrange (z : X₁) : z ∈ Set.range f₁ ↔ g (e₁ z) ∈ U := by
    constructor
    · rintro ⟨y, rfl⟩
      have h₁ : g (e₁ (f₁ y)) = U.ι (h (e'₁ y)) := by
        have h₂ : e₁ (f₁ y) = i' (e'₁ y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
        rw [h₂, ← Scheme.Hom.comp_apply, ← hU'.w, Scheme.Hom.comp_apply]
      rw [h₁]
      exact (h (e'₁ y)).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hU' ⟨g (e₁ z), hz⟩ (e₁ z) rfl
      obtain ⟨y₁, -, hy₁⟩ := Scheme.exists_preimage_of_isPullback hsq y z hy
      exact ⟨y₁, hy₁⟩
  by_cases hy : g (e₁ y') ∈ Y
  swap
  · -- off the divisor
    have hyU : g (e₁ y') ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact hy
    obtain ⟨z, hz⟩ := (hrange y').mpr hyU
    obtain ⟨V, c, v, ⟨σ⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P'.nonemptySieve_mem (Scheme.Etale.top U₁)) z
    let Vs : Scheme.{u} := V.left
    let vh : Vs ⟶ U₁ := V.hom
    have hV : Etale vh := V.prop
    have hVe : Scheme.Etale.mk vh ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp [vh])
    have hVz : vh v = z := by
      have h₁ : c.left = vh := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
      exact congr($h₁.symm v).trans hv
    have hb : (vh ≫ e'₁ ≫ h) ≫ U.ι = (vh ≫ f₁) ≫ e₁ ≫ g := by
      simp only [Category.assoc, hU'.w, reassoc_of% hsq.w]
    have hk₁ : IsPullback (𝟙 (U : Scheme.{u})) (𝟙 _) U.ι U.ι := IsKernelPair.id_of_mono U.ι
    have hk₂ : IsPullback vh (𝟙 Vs) f₁ (vh ≫ f₁) := by
      have h₁ : IsPullback vh (𝟙 Vs) (𝟙 U₁) vh := IsPullback.of_vert_isIso ⟨by simp⟩
      have h₂ := h₁.paste_horiz (IsKernelPair.id_of_mono f₁)
      have h₃ : vh ≫ 𝟙 U₁ = vh := Category.comp_id vh
      rwa [h₃] at h₂
    refine ⟨U, U, U.ι, inferInstance, 𝟙 _, inferInstance, 𝟙 _, inferInstance, hk₁,
      Torsor.trivial _ _ (isSheaf_restrictGroup hF (𝟙 _)), ?_, Vs, Vs, vh ≫ f₁, inferInstance, vh ≫ e'₁ ≫ h, hb, vh, hV, 𝟙 _, hk₂,
      vh ≫ e'₁ ≫ h, (Category.comp_id _).trans (Category.id_comp _).symm, Category.comp_id _, ⟨v, ?_⟩,
      ⟨torsorInverseImageMapTrivial hF _ (P'.obj.map hVe.hom.op σ)⟩⟩
    · refine isTameOn_of_forall_notMem (fun x hx ↦ ?_) _
      have h₁ : (U.ι x : X) ∈ (U : Set X) := x.2
      rw [hU] at h₁
      exact h₁ hx
    · exact (Scheme.Hom.comp_apply vh f₁ v).trans ((congrArg f₁ hVz).trans hz)
  · -- near the divisor: a chart
    obtain ⟨W, S₁, eW, heW, t₁, ht₁, q, w₀, ι, _, f, G, hG, Φ₀, hw₀, hqt, hf, hYW, hGc, HΦ₀, hΦ₀⟩ :=
      exists_chart_fromBase hY hloc (g (e₁ y'))
    let W₁ := pullback eW (e₁ ≫ g)
    let gW : W₁ ⟶ W := pullback.fst eW (e₁ ≫ g)
    let aW : W₁ ⟶ X₁ := pullback.snd eW (e₁ ≫ g)
    have hgW : gW ≫ eW = aW ≫ e₁ ≫ g := pullback.condition
    obtain ⟨w₁, -, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := eW) (g := e₁ ≫ g) w₀ y'
      (hw₀.trans (Scheme.Hom.comp_apply _ _ _).symm)
    -- the divisor on `W₁`
    have hf' : IsStrictNormalCrossings (aW ≫ e₁ ≫ p') (pullbackFunctions gW f) := by
      let W₂ := pullback eW g
      let n : W₁ ⟶ W₂ := pullback.lift gW (aW ≫ e₁) (by rw [hgW, Category.assoc])
      have hn₁ : n ≫ pullback.fst eW g = gW := pullback.lift_fst _ _ _
      have hn₂ : n ≫ pullback.snd eW g = aW ≫ e₁ := pullback.lift_snd _ _ _
      have hn : IsPullback n aW (pullback.snd eW g) e₁ := by
        refine IsPullback.of_right (h₁₂ := pullback.fst eW g) (h₂₂ := g) (v₁₃ := eW) ?_ hn₂ (IsPullback.of_hasPullback eW g).flip.flip
        rw [hn₁]
        exact IsPullback.of_hasPullback eW (e₁ ≫ g)
      have hnet : Etale n := MorphismProperty.of_isPullback hn.flip inferInstance
      have hsq₂ : IsPullback (pullback.fst eW g) (pullback.snd eW g ≫ p') (eW ≫ p) t :=
        (IsPullback.of_hasPullback eW g).paste_vert hX
      have h₁ := (hf.of_isPullback hsq₂).comp_etale n
      rw [reassoc_of% hn₂] at h₁
      have h₂ : (fun j ↦ n.appTop ((pullback.fst eW g).appTop (f j))) = pullbackFunctions gW f := by
        funext j
        change (((pullback.fst eW g).appTop ≫ n.appTop) (f j)) = gW.appTop (f j)
        rw [← Scheme.Hom.comp_appTop, hn₁]
      rwa [h₂] at h₁
    have hYW₁ : (gW ≫ eW) ⁻¹' Y = ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j} := by
      ext z
      have h₁ : z ∈ (gW ≫ eW) ⁻¹' Y ↔ gW z ∈ eW ⁻¹' Y := by
        rw [Set.mem_preimage, Scheme.Hom.comp_apply]
        rfl
      rw [h₁, hYW, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
    -- the point
    let ξ' := geometricPointAt W₁ w₁
    have hξ' : ξ'.imagePoint = w₁ := imagePoint_geometricPointAt w₁
    have hξ : (ξ' ≫ gW).imagePoint ∈ ⋃ j, W.zeroLocus {f j} := by
      rw [← hYW, Scheme.Hom.imagePoint_comp, hξ']
      have h₁ : eW (gW w₁) = g (e₁ y') := by
        rw [← Scheme.Hom.comp_apply, hgW, Scheme.Hom.comp_apply, hw₁, Scheme.Hom.comp_apply]
      change eW (gW w₁) ∈ Y
      rw [h₁]
      exact hy
    -- the open subsets
    let u := pullback.fst U.ι eW
    let i := pullback.snd U.ι eW
    let u' := pullback.fst f₁ aW
    let i'W := pullback.snd f₁ aW
    have hi : Set.range i = (⨅ j, W.basicOpen (f j) : W.Opens) := range_eq_iInf_basicOpen hU eW hYW i fun z ↦ by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      rfl
    have hi'W : Set.range i'W = (⨅ j, W₁.basicOpen (pullbackFunctions gW f j) : W₁.Opens) :=
      range_eq_iInf_basicOpen hU (gW ≫ eW) hYW₁ i'W fun z ↦ by
        rw [Scheme.Pullback.range_snd, Set.mem_preimage, hrange, hgW, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    let hW : pullback f₁ aW ⟶ pullback U.ι eW := pullback.lift (u' ≫ e'₁ ≫ h) (i'W ≫ gW) (by
      have h₁ : u' ≫ f₁ = i'W ≫ aW := pullback.condition
      simp only [Category.assoc, hU'.w, hgW, reassoc_of% hsq.w, reassoc_of% h₁])
    have hWu : hW ≫ u = u' ≫ e'₁ ≫ h := pullback.lift_fst _ _ _
    have hWi : hW ≫ i = i'W ≫ gW := pullback.lift_snd _ _ _
    have hui : u ≫ U.ι = i ≫ eW := pullback.condition
    have hu'i : u' ≫ f₁ = i'W ≫ aW := pullback.condition
    -- the groups
    have hF₁ := isSheaf_restrictGroup hF u
    have hF' := isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e'₁) u'
    let Φ := (unitGroupOn hF h e'₁).restrict u u' hW hWu
    have H : Φ.IsInverseImage := (isInverseImage_unitGroupOn hF e'₁).restrict u u' hW hWu
    have hΦ : SectionMap.IsGroupMap (G := restrictGroup F u)
        (G' := restrictGroup (restrictGroup (Scheme.etalePullbackGroup h hF) e'₁) u') Φ :=
      (isGroupMap_unitGroupOn hF e'₁).restrict u u' hW hWu
    -- the schemes over `S₁`
    let S₁' := pullback t₁ t
    let t₁' : S₁' ⟶ S' := pullback.snd t₁ t
    let p'₁ : W₁ ⟶ S₁' := pullback.lift (gW ≫ q) (aW ≫ e₁ ≫ p') (by
      simp only [Category.assoc, hqt, reassoc_of% hgW, hX.w])
    have hp'₁ : p'₁ ≫ t₁' = aW ≫ e₁ ≫ p' := pullback.lift_snd _ _ _
    have wS : gW ≫ q = p'₁ ≫ pullback.fst t₁ t := (pullback.lift_fst _ _ _).symm
    have hf₁ : IsStrictNormalCrossings q f := IsStrictNormalCrossings.of_comp_etale t₁ (by rwa [hqt])
    have hf'₁ : IsStrictNormalCrossings p'₁ (pullbackFunctions gW f) := IsStrictNormalCrossings.of_comp_etale t₁' (by rwa [hp'₁])
    -- the torsor is tame near the point, so it comes from `U`
    have hY₁ : IsNormalCrossingsSupport (e₁ ≫ p') (e₁ ⁻¹' (g ⁻¹' Y)) := (hY.of_isPullback hX).comp_etale e₁
    have hYaW : aW ⁻¹' (e₁ ⁻¹' (g ⁻¹' Y)) = ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j} := by
      rw [← hYW₁, hgW]
      rfl
    have hPt : IsTameNear ξ' p'₁ hi'W (etaleRestrictTorsor u' P').toSheaf :=
      ((hP'.isTameNear_sheaf hY₁ aW hYaW hi'W u' hu'i ξ').of_iso ((Scheme.etalePullbackIsoRestrict u').app P'.toSheaf)).of_comp_etale hf' hi'W
        hp'₁
    have hGc' := isConstructibleSheaf_etalePullback ((ξ' ≫ gW) ≫ q).fromSpecStrictLocalization hGc
    obtain ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ, hPtame⟩ := exists_torsor_near_fromBase wS ξ' hf₁ hf'₁ hξ hi hi'W hWi hG hF₁ hF' HΦ₀ hΦ₀
      H hΦ hGc' (etaleRestrictTorsor u' P') hPt
    -- the torsor on `U` is tame over a smaller neighbourhood
    obtain ⟨V, v, hv, z₀, hz₀, hVt⟩ := exists_isTameOn_nbhd_affine_fromBase hf hi (ξ' ≫ gW) hξ hqt hG hF₁ HΦ₀ hΦ₀ hGc k P hPtame
    let Wk : Scheme.{u} := k.nbhd.left
    let wk : Wk ⟶ W := k.nbhd.hom
    have hke : Etale wk := k.nbhd.prop
    let Wl : Scheme.{u} := l.nbhd.left
    let wl : Wl ⟶ W₁ := l.nbhd.hom
    have hle : Etale wl := l.nbhd.prop
    let bl : Wl ⟶ Wk := b
    have hw : m ≫ nbhdSnd i k ≫ u = (nbhdSnd i'W l ≫ u') ≫ e'₁ ≫ h := by
      rw [reassoc_of% hm, hWu, Category.assoc]
    have hΘ₁ := isEquivariant_restrictTwice hF hWu hm hw hΘ
    -- the neighbourhood of the point of `W₁`
    let V' := pullback bl v
    let vl : V' ⟶ Wl := pullback.fst bl v
    let bv : V' ⟶ V := pullback.snd bl v
    have hvl : vl ≫ bl = bv ≫ v := pullback.condition
    let jk : (((ξ' ≫ gW).affineEtaleNbhdPullbackDiagram i).obj k) ⟶ Wk := nbhdFst i k
    let jl : ((ξ'.affineEtaleNbhdPullbackDiagram i'W).obj l) ⟶ Wl := nbhdFst i'W l
    have hjk : IsOpenImmersion jk := inferInstanceAs (IsOpenImmersion (pullback.fst k.nbhd.hom i))
    have hmj : m ≫ jk = jl ≫ bl := hmb
    let Uv := pullback jk v
    let Uv' := pullback jl vl
    let uv : Uv ⟶ _ := pullback.fst jk v
    let uv' : Uv' ⟶ _ := pullback.fst jl vl
    let mv : Uv' ⟶ Uv := pullback.lift (uv' ≫ m) (pullback.snd jl vl ≫ bv) (by
      rw [Category.assoc, hmj, pullback.condition_assoc, Category.assoc, hvl])
    have hmv₁ : mv ≫ uv = uv' ≫ m := pullback.lift_fst _ _ _
    have hmv₂ : mv ≫ pullback.snd jk v = pullback.snd jl vl ≫ bv := pullback.lift_snd _ _ _
    have hw' : mv ≫ uv ≫ nbhdSnd i k ≫ u = (uv' ≫ nbhdSnd i'W l ≫ u') ≫ e'₁ ≫ h := by
      rw [reassoc_of% hmv₁, hw]
      simp only [Category.assoc]
    have hΘ₂ := hΘ₁.restrict uv uv' mv hmv₁
    have hsq₁ : IsPullback (nbhdSnd i k ≫ u) jk U.ι (wk ≫ eW) :=
      (IsPullback.of_hasPullback k.nbhd.hom i).flip.paste_horiz (IsPullback.of_hasPullback U.ι eW)
    have hsq₂ : IsPullback (nbhdSnd i'W l ≫ u') jl f₁ (wl ≫ aW) :=
      (IsPullback.of_hasPullback l.nbhd.hom i'W).flip.paste_horiz (IsPullback.of_hasPullback f₁ aW)
    have hsq₃ : IsPullback (uv ≫ nbhdSnd i k ≫ u) (pullback.snd jk v) U.ι (v ≫ wk ≫ eW) :=
      (IsPullback.of_hasPullback jk v).paste_horiz hsq₁
    have hsq₄ : IsPullback (uv' ≫ nbhdSnd i'W l ≫ u') (pullback.snd jl vl) f₁ (vl ≫ wl ≫ aW) :=
      (IsPullback.of_hasPullback jl vl).paste_horiz hsq₂
    let P₁ : Torsor _ (restrictGroup F (nbhdSnd i k ≫ u)) := P.ofGroupHom (restrictGroupComp F u (nbhdSnd i k)).hom
    let P₂ : Torsor Uv.smallEtaleTopology (restrictGroup F (uv ≫ nbhdSnd i k ≫ u)) :=
      (etaleRestrictTorsor uv P₁).ofGroupHom (restrictGroupComp F (nbhdSnd i k ≫ u) uv).hom
    have hbk : b ≫ k.nbhd.hom = l.nbhd.hom ≫ gW := hb
    refine ⟨V, Uv, v ≫ wk ≫ eW, inferInstance, uv ≫ nbhdSnd i k ≫ u, inferInstance, pullback.snd jk v, inferInstance, hsq₃, P₂, ?_,
      V', Uv', vl ≫ wl ≫ aW, inferInstance, bv, ?_, uv' ≫ nbhdSnd i'W l ≫ u', inferInstance, pullback.snd jl vl, hsq₄, mv, hmv₂, hw',
      ?_, nonempty_torsorInverseImageMap_of_two_steps hF hw hmv₁ hw' _ hΘ₂⟩
    · -- tameness
      refine IsTameOn.of_iso (A := (etalePullback uv).obj P.toSheaf) ((Scheme.etalePullbackIsoRestrict uv).app P.toSheaf) ?_
      refine IsTamelyRamifiedSheaf.congr ?_ ?_ hVt
      · simp only [Category.assoc, wk]
      · rw [← hYW]
        ext z
        change eW (wk (v z)) ∈ Y ↔ (v ≫ wk ≫ eW) z ∈ Y
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    · rw [← reassoc_of% hvl]
      change vl ≫ b ≫ k.nbhd.hom ≫ eW = _
      rw [reassoc_of% hbk, hgW]
      simp only [Category.assoc, wl]
    · -- the point
      have hlz : l.point.left ≫ bl = z₀ ≫ v := hbp.trans hz₀.symm
      let z₁ : Spec (.of _) ⟶ V' := pullback.lift l.point.left z₀ hlz
      have hz₁ : z₁ ≫ vl = l.point.left := pullback.lift_fst _ _ _
      have hlp : l.point.left ≫ wl = ξ' := Over.w l.point
      refine ⟨z₁ (IsLocalRing.closedPoint _), ?_⟩
      have hξz : ξ' (IsLocalRing.closedPoint _) = w₁ := (ξ'.apply_eq_imagePoint _).trans hξ'
      have hz₂ : (z₁ ≫ vl ≫ wl ≫ aW) (IsLocalRing.closedPoint _) = y' := by
        rw [reassoc_of% hz₁, reassoc_of% hlp, Scheme.Hom.comp_apply, hξz, hw₁]
      rw [← Scheme.Hom.comp_apply]
      exact hz₂

end Main

end SGA.SGA1.ExposeXIII
