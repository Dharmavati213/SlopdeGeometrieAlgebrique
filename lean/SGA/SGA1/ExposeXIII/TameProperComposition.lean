/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameDirectImageProper
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TameBaseChangeR1
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TamePrimeToPCorollaries
import SGA.SGA1.ExposeXIII.TorsorChartFamily

/-!
# SGA 1, Exposé XIII, 2.7 1) for tame torsors

Let `g : X ⟶ S` be proper, `Y` the support of a divisor with normal crossings relative to `S`, `U = X - Y`, and `F` a locally constant sheaf of finite groups on `U` which is tamely
ramified along `Y`. The order of `F` may be divisible by the residue characteristics.

* `isCohomologicallyProperLEZero_homSheaf_of_isTameOn`: the sheaf of maps between two tame torsors commutes with base change.
* `exists_hasInverseTorsor_of_isTameOn`: after a change of base `S' ⟶ S`, each tame torsor under `F` comes from a torsor on `U ×_S S₁`, near each point of `S'`, for some `S₁` étale
  over `S`. This torsor is tame near the fibre. This is the surjectivity of the base change map for `R¹_tame f_* F` (XIII 2.7 1) and 2.8, case b)).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor IsIndFiniteGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Hom

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hfin : IsLocallyConstantConstructible (groupSheaf hF))

include hU hY hfin in
/-- The sheaf of maps between two tame torsors under a locally constant sheaf of finite groups commutes with base change. -/
theorem isCohomologicallyProperLEZero_homSheaf_of_isTameOn {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e] (e' : U₁ ⟶ U) [Etale e'] (f₁ : U₁ ⟶ X₁)
    [IsOpenImmersion f₁] (hsq : IsPullback e' f₁ U.ι e) (P Q : Torsor U₁.smallEtaleTopology (restrictGroup F e'))
    (hP : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ P.toSheaf) (hQ : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ Q.toSheaf) :
    IsCohomologicallyProperLEZero (e ≫ p) f₁ (Torsor.homSheaf P Q) := by
  let V₁ : X₁.Opens := f₁.opensRange
  let j : U₁ ≅ (V₁ : Scheme.{u}) := f₁.isoOpensRange
  have hj : j.hom ≫ V₁.ι = f₁ := by simp [j, V₁]
  have hY₁ := hY.comp_etale e
  have hV₁ : (V₁ : Set X₁) = (e ⁻¹' Y)ᶜ := by
    ext z
    have h₁ : z ∈ (e ⁻¹' Y)ᶜ ↔ e z ∈ (U : Set X) := by
      rw [hU]
      rfl
    rw [h₁]
    constructor
    · rintro ⟨y, rfl⟩
      have h₂ : e (f₁ y) = U.ι (e' y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
      change e (f₁ y) ∈ U
      rw [h₂]
      exact (e' y).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hsq ⟨e z, hz⟩ z rfl
      exact ⟨y, hy⟩
  have hF₁ := isSheaf_restrictGroup hF e'
  have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) :=
    (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin e').of_iso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
  have hdvr (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback (e ≫ p) s))
      (hy : IsMaximalPointOf ((pullback.fst (e ≫ p) s) ⁻¹' (e ⁻¹' Y)) y) :=
    normalCrossingsLocalRingStatement (e ≫ p) (e ⁻¹' Y) hY₁ Ω s y hy.1 hy.2
  have hH := isTamelyRamifiedSheaf_etalePullback_homSheaf hdvr j.inv hF₁ hfin₁ hP hQ
  have hHfin : IsLocallyConstantConstructible ((etalePullback j.inv).obj (Torsor.homSheaf P Q)) :=
    (isLocallyConstantFiniteSheaf_homSheaf P Q (Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hfin₁ Q)).etalePullback j.inv
  exact IsCohomologicallyProperLEZero.of_iso_comp j V₁.ι hj (isCohomologicallyProperLEZero_of_isTamelyRamifiedSheaf hV₁ hY₁ _ hHfin hH)

end Hom

section Class

variable {X S : Scheme.{u}} (p : X ⟶ S) (Y : Set X) (U : X.Opens) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A torsor on the part of `U` over `V`, for `V` étale over `X`, is tame. -/
def IsTameTorsorOver ⦃V : X.Etale⦄ (R : Torsor ((Scheme.Etale.pullback U.ι).obj V).left.smallEtaleTopology
    (restrictGroup F ((Scheme.Etale.pullback U.ι).obj V).hom)) : Prop :=
  IsTameOn (V.hom ≫ p) (V.hom ⁻¹' Y) (pullback.fst V.hom U.ι : ((Scheme.Etale.pullback U.ι).obj V).left ⟶ V.left) R.toSheaf

variable {p Y U} {hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)}
  (hY : IsNormalCrossingsSupport p Y) (hfin : IsLocallyConstantConstructible (groupSheaf hF))

/-- Isomorphic torsors are tame at the same time. -/
lemma IsTameTorsorOver.of_iso ⦃V : X.Etale⦄ {R R' : Torsor ((Scheme.Etale.pullback U.ι).obj V).left.smallEtaleTopology
    (restrictGroup F ((Scheme.Etale.pullback U.ι).obj V).hom)} (i : R ≅ R') (h : IsTameTorsorOver p Y U R) : IsTameTorsorOver p Y U R' :=
  IsTameOn.of_iso (Torsor.forget.mapIso i) h

include hY hfin in
/-- The restriction of a tame torsor is tame. -/
lemma IsTameTorsorOver.restrict ⦃V V₁ : X.Etale⦄ (a : V₁ ⟶ V) {R : Torsor ((Scheme.Etale.pullback U.ι).obj V).left.smallEtaleTopology
    (restrictGroup F ((Scheme.Etale.pullback U.ι).obj V).hom)} (h : IsTameTorsorOver p Y U R) : IsTameTorsorOver p Y U (restrictTorsorAlong U.ι a R) := by
  let E := (Scheme.Etale.pullback U.ι).obj V
  let ρ : ((Scheme.Etale.pullback U.ι).obj V₁).left ⟶ E.left := ((Scheme.Etale.pullback U.ι).map a).left
  have hF₁ := isSheaf_restrictGroup hF E.hom
  have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) :=
    (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin E.hom).of_iso ((Scheme.etalePullbackIsoRestrict E.hom).app (groupSheaf hF))
  have hRfin : IsLocallyConstantConstructible R.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hfin₁ R
  have hV : Etale V.hom := V.prop
  have hV₁ : Etale V₁.hom := V₁.prop
  have haV : a.left ≫ V.hom = V₁.hom := MorphismProperty.Over.w a
  have hae : Etale a.left := by
    have h₁ : Etale (a.left ≫ V.hom) := by
      rw [haV]
      exact hV₁
    exact Etale.of_comp a.left V.hom
  have hρ : ρ ≫ (pullback.fst V.hom U.ι : E.left ⟶ V.left) = (pullback.fst V₁.hom U.ι : ((Scheme.Etale.pullback U.ι).obj V₁).left ⟶ V₁.left) ≫ a.left :=
    pullback.lift_fst _ _ _
  have h₂ := IsTameOn.of_weaklyEtale (hY.comp_etale V.hom) hRfin h a.left (pullback.fst V₁.hom U.ι : ((Scheme.Etale.pullback U.ι).obj V₁).left ⟶ V₁.left) ρ hρ
  have h₃ := h₂.of_iso ((Scheme.etalePullbackIsoRestrict ρ).app R.toSheaf)
  have h₄ : a.left ≫ V.hom ≫ p = V₁.hom ≫ p := by rw [← Category.assoc, haV]
  have h₅ : a.left ⁻¹' (V.hom ⁻¹' Y) = V₁.hom ⁻¹' Y := by
    ext z
    change V.hom (a.left z) ∈ Y ↔ V₁.hom z ∈ Y
    rw [← haV]
    exact iff_of_eq (congrArg (· ∈ Y) (Scheme.Hom.comp_apply a.left V.hom z).symm)
  exact IsTamelyRamifiedSheaf.congr h₄ h₅ h₃

end Class

section Main

variable {S X : Scheme.{u}} [IsAffine S] {g : X ⟶ S} [IsProper g] {Y : Set X} {U : X.Opens} [QuasiCompact U.ι] (hU : (U : Set X) = Yᶜ)
  (hY : IsNormalCrossingsSupport g Y) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsLocallyConstantConstructible (groupSheaf hF))
  (htame : IsTamelyRamifiedSheaf g Y U (groupSheaf hF)) {S' X' U' : Scheme.{u}} {c : S' ⟶ S} {k : X' ⟶ X} {g' : X' ⟶ S'} (hX : IsPullback k g' g c)
  {h : U' ⟶ U} {i' : U' ⟶ X'} [IsOpenImmersion i'] (hU' : IsPullback h i' U.ι k)
  (P' : Torsor U'.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) (𝟙 U')))
  (hP' : IsTameOn (𝟙 X' ≫ g') ((𝟙 X' : X' ⟶ X') ⁻¹' (k ⁻¹' Y)) i' P'.toSheaf)

include hU hY hfin htame hX hU' hP' in
omit [IsAffine S] [IsProper g] [QuasiCompact U.ι] in
/-- Near each point of `X'`, the tame torsor comes from a tame torsor over the inverse image of an affine scheme étale over `X`. -/
theorem exists_hasInverseTorsor_of_isTameOn_local (w : (𝟙 U' ≫ h) ≫ U.ι = i' ≫ k) (y : X') :
    ∃ (N : X'.Etale) (z : N.left) (V : X.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (R : Torsor ((Scheme.Etale.pullback U.ι).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback U.ι).obj V).hom)),
        N.hom z = y ∧ IsAffine V.left ∧ IsTameTorsorOver g Y U R ∧ HasInverseTorsor w (unitGroupOn hF h (𝟙 U')) P' n hn R := by
  let f := U.ι
  let m : U' ⟶ U := 𝟙 U' ≫ h
  have hsq : IsPullback (𝟙 U') i' i' (𝟙 X') := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  obtain ⟨Y₁, X₁, e, _, e', _, φ₁, _, hsq₁, P, hPt, Y₂, X₂, a, _, b, hb, a', _, f₂, hsq₂, b', hb', w', ⟨y₂, hy₂⟩, ⟨Θ⟩⟩ :=
    @isSurjectiveTameBaseChangeR1 _ _ _ _ _ _ hF hU hY hfin htame S' X' U' c g' k h i' hX hU' X' U' (𝟙 X') inferInstance (𝟙 U') inferInstance i' inferInstance
      hsq P' hP' y
  obtain ⟨O, hO, hyO, -⟩ := exists_isAffineOpen_mem_and_subset (x := b y₂) (U := ⊤) trivial
  let O' := b ⁻¹ᵁ O
  let V : X.Etale := Scheme.Etale.mk (O.ι ≫ e)
  let N : X'.Etale := Scheme.Etale.mk (O'.ι ≫ a)
  let n : N.left ⟶ V.left := b ∣_ O
  have hnO : (b ∣_ O) ≫ O.ι = O'.ι ≫ b := morphismRestrict_ι b O
  have hb₁ : b ≫ e = a ≫ k := by rw [hb, Category.id_comp]
  have hn : n ≫ V.hom = N.hom ≫ k := by
    change (b ∣_ O) ≫ O.ι ≫ e = (O'.ι ≫ a) ≫ k
    rw [reassoc_of% hnO, hb₁, Category.assoc]
  let E := (Scheme.Etale.pullback f).obj V
  let E' := (Scheme.Etale.pullback i').obj N
  have hE : Etale E.hom := E.prop
  have hE' : Etale E'.hom := E'.prop
  let pE : E.left ⟶ (O : Scheme.{u}) := pullback.fst (O.ι ≫ e) f
  let pE' : E'.left ⟶ (O' : Scheme.{u}) := pullback.fst (O'.ι ≫ a) i'
  have hpE : E.hom ≫ f = pE ≫ O.ι ≫ e := (pullback.condition (f := O.ι ≫ e) (g := f)).symm
  have hpE' : E'.hom ≫ i' = pE' ≫ O'.ι ≫ a := (pullback.condition (f := O'.ι ≫ a) (g := i')).symm
  let ρ : E.left ⟶ X₁ := hsq₁.lift E.hom (pE ≫ O.ι) (by rw [Category.assoc]; exact hpE)
  have hρ : ρ ≫ e' = E.hom := hsq₁.lift_fst _ _ _
  have hρ₂ : ρ ≫ φ₁ = pE ≫ O.ι := hsq₁.lift_snd _ _ _
  let ρ' : E'.left ⟶ X₂ := hsq₂.lift E'.hom (pE' ≫ O'.ι) (by rw [Category.assoc]; exact hpE')
  have hρ' : ρ' ≫ a' = E'.hom := hsq₂.lift_fst _ _ _
  have hρ'₂ : ρ' ≫ f₂ = pE' ≫ O'.ι := hsq₂.lift_snd _ _ _
  have hρe : Etale ρ := by
    have : Etale (ρ ≫ e') := by rw [hρ]; exact hE
    exact Etale.of_comp ρ e'
  have hρ'e : Etale ρ' := by
    have : Etale (ρ' ≫ a') := by rw [hρ']; exact hE'
    exact Etale.of_comp ρ' a'
  let m₂ : E'.left ⟶ E.left := SectionMap.directImageMap w n hn
  have hm₂ : m₂ ≫ E.hom = E'.hom ≫ m := SectionMap.directImageMap_hom w n hn
  have hm₂' : m₂ ≫ pE = pE' ≫ n := SectionMap.directImageMap_fst w n hn
  have hm : m₂ ≫ ρ = ρ' ≫ b' := by
    apply hsq₁.hom_ext
    · rw [Category.assoc, hρ, hm₂, Category.assoc, w', reassoc_of% hρ']
    · rw [Category.assoc, hρ₂, reassoc_of% hm₂', Category.assoc, hb', reassoc_of% hρ'₂]
      exact congrArg (pE' ≫ ·) hnO
  have hid : Etale (𝟙 U') := inferInstance
  obtain ⟨Θ₂, hΘ₂⟩ := @exists_isEquivariant_restrict _ _ h F hF _ _ _ e' _ (𝟙 U') hid a' _ b' w' P P' _ _ ρ hρe ρ' hρ'e E.hom hE E'.hom hE' hρ hρ' m₂ hm hm₂ Θ
  refine ⟨N, ⟨y₂, hyO⟩, V, n, hn, (etaleRestrictTorsor ρ P).ofGroupHom (restrictGroupTwice F hρ).hom, ?_, hO, ?_, Θ₂, hΘ₂⟩
  · exact (Scheme.Hom.comp_apply O'.ι a _).trans hy₂
  · -- the torsor is tame
    have hF₁ := isSheaf_restrictGroup hF e'
    have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) :=
      (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin e').of_iso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
    have hPfin : IsLocallyConstantConstructible P.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hfin₁ P
    have h₂ := IsTameOn.of_weaklyEtale (hY.comp_etale e) hPfin hPt O.ι (pE : E.left ⟶ (O : Scheme.{u})) ρ hρ₂
    have h₃ := h₂.of_iso ((Scheme.etalePullbackIsoRestrict ρ).app P.toSheaf)
    have h₄ : O.ι ≫ e ≫ g = (O.ι ≫ e) ≫ g := (Category.assoc _ _ _).symm
    have h₅ : O.ι ⁻¹' (e ⁻¹' Y) = (O.ι ≫ e) ⁻¹' Y := by
      ext z
      change e (O.ι z) ∈ Y ↔ (O.ι ≫ e) z ∈ Y
      exact iff_of_eq (congrArg (· ∈ Y) (Scheme.Hom.comp_apply O.ι e z).symm)
    exact IsTamelyRamifiedSheaf.congr h₄ h₅ h₃

include hU hY hfin htame hX hU' hP' in
/-- **XIII 2.7 1) and 2.8 for `R¹_tame`, case b)**, the surjectivity of the base change map: let `g : X ⟶ S` be proper, with `S` affine, `Y` the support of a divisor with normal
crossings relative to `S`, `U = X - Y` (with `U ⟶ X` quasi-compact), and `F` a locally constant sheaf of finite groups on `U`, tamely ramified along `Y`. Let `S' ⟶ S` be any change
of base, and `P'` a tame torsor under `F` on `U' = U ×_S S'`. Near each point of `S'`, the torsor `P'` comes from a torsor on `U ×_S S₁`, for some `S₁` étale over `S`. This torsor
is tame near each point of the fibre. -/
theorem exists_hasInverseTorsor_of_isTameOn (w : (𝟙 U' ≫ h) ≫ U.ι = i' ≫ k) (s' : S') :
    ∃ (S₃ : S'.Etale) (s₃ : S₃.left) (S₁ : S.Etale) (l : S₃.left ⟶ S₁.left) (hl : l ≫ S₁.hom = S₃.hom ≫ c)
      (R : Torsor ((Scheme.Etale.pullback U.ι).obj ((Scheme.Etale.pullback g).obj S₁)).left.smallEtaleTopology
        (restrictGroup F ((Scheme.Etale.pullback U.ι).obj ((Scheme.Etale.pullback g).obj S₁)).hom)),
      S₃.hom s₃ = s' ∧ HasInverseTorsor w (unitGroupOn hF h (𝟙 U')) P' (N := (Scheme.Etale.pullback g').obj S₃) (V := (Scheme.Etale.pullback g).obj S₁)
        (SectionMap.directImageMap hX.w l hl) (SectionMap.directImageMap_hom hX.w l hl) R ∧
        ∀ y : ((Scheme.Etale.pullback g').obj S₃).left, ∃ (V₃ : X.Etale) (d : V₃ ⟶ (Scheme.Etale.pullback g).obj S₁) (v : V₃.left),
          d.left v = SectionMap.directImageMap hX.w l hl y ∧ IsTameTorsorOver g Y U (restrictTorsorAlong U.ι d R) := by
  have hUm : IsPullback (𝟙 U' ≫ h) i' U.ι k := by
    rw [Category.id_comp]
    exact hU'
  refine exists_hasInverseTorsor_of_isProper_of_family hX w hF (isIndFiniteGroup_of_isLocallyConstantFiniteSheaf hF hfin)
    (isInverseImage_unitGroupOn hF (𝟙 U')) (isGroupMap_unitGroupOn hF (𝟙 U')) P' (fun V R ↦ IsTameTorsorOver g Y U R) (fun V R R' i hR ↦ hR.of_iso i)
    (fun V V₁ a R hR ↦ hR.restrict hY hfin a) (fun {N V} n hn P Q hP hQ ↦ ?_)
    (fun y ↦ exists_hasInverseTorsor_of_isTameOn_local hU hY hF hfin htame hX hU' P' hP' w y) s'
  let vh : V.left ⟶ X := V.hom
  let nh : N.left ⟶ X' := N.hom
  have hVe : Etale vh := V.prop
  have hNe : Etale nh := N.prop
  have hHV := isCohomologicallyProperLEZero_homSheaf_of_isTameOn hU hY hF hfin vh ((Scheme.Etale.pullback U.ι).obj V).hom (pullback.fst vh U.ι)
    (isPullback_pullback_obj V) P Q hP hQ
  have hb : n ≫ vh = nh ≫ k := hn
  have hσ : n ≫ vh ≫ g = (nh ≫ g') ≫ c := by rw [reassoc_of% hb, hX.w, Category.assoc]
  have := etale_pullback_lift hX hb hσ
  exact hHV.isIso_of_etale hσ (isPullback_directImageMap hUm n hn)

end Main

end SGA.SGA1.ExposeXIII
