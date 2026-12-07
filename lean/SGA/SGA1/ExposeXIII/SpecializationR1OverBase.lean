/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA1.ExposeXIII.SpecializationR1
import SGA.SGA1.ExposeXIII.SpecializationTorsorsOverBase

/-!
# SGA 1, Exposé XIII, 1.14 and 1.16 for `R¹f_* F`, with the hypotheses of SGA

Let `f : X ⟶ S` be locally `1`-aspherical for a set `L` of primes, and `F` a locally constant sheaf of ind-`L`-groups on `X`, such that `(F, f)` is
cohomologically proper in dimension `≤ 1`.

* `isConstantAlongSpecializations_R1_of_isLocallyOneAspherical`: the specialization maps of `R¹f_* F` are bijective (XIII 1.14).
* `isLocallyConstantFiniteSheaf_R1_of_isLocallyOneAspherical`: if `R¹f_* F` is constructible, it is locally constant (XIII 1.16).
* `isConstantAlongSpecializations_directImageR1`, `isLocallyConstantFiniteSheaf_directImageR1`: the same for the sheaf `directImageR1 f hF`.

In the file `SpecializationR1`, there are more hypotheses: `f` is quasi-compact, quasi-separated, and locally `1`-aspherical after every change of base,
and `F` has finite values. Here the neighbourhoods of a geometric point come from the cohomological properness for the change of base to the strict
localization (`exists_torsor_nbhd_of_isStrictlyHenselian`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

section Near

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} {XA : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A}
  (hA : IsPullback gA fA f a) {FA : XA.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFA : Presieve.IsSheaf XA.smallEtaleTopology (FA ⋙ forget GrpCat))
  {Φ : SectionMap gA (F ⋙ forget GrpCat) (FA ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hA hFA HΦ hΦ in
/-- Let `F` be a sheaf of groups on `X` such that `a₁` is surjective after every change of base, and `A` a strictly henselian ring over `S`. Every torsor
under `F` on `X ×_S Spec A` comes from a torsor on `X ×_S Y₁`, for a scheme `Y₁` étale over `S` and a map `Spec A ⟶ Y₁`. -/
theorem exists_torsor_nbhd_of_isStrictlyHenselian (H : IsSurjectiveBaseChangeR1 (𝟙 S) f hF) (P' : Torsor XA.smallEtaleTopology FA) :
    ∃ (N : S.Etale) (k : Spec A ⟶ N.left) (_ : k ≫ N.hom = a) (P : R1Torsor f F N) (n : XA ⟶ overEtale f N) (hn : n ≫ overProj f N = gA)
      (_ : n ≫ overBase f N = fA ≫ k), IsInverseTorsor Φ n hn P P' := by
  -- the two inverse images of the group
  have hS := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup gA hF) (𝟙 XA)
  have hHΦ : (Φ.comp (SectionMap.id (FA ⋙ forget GrpCat)) (𝟙 XA ≫ gA) rfl).IsInverseImage := HΦ.comp SectionMap.isInverseImage_id _ rfl
  have hhΦ : (Φ.comp (SectionMap.id (FA ⋙ forget GrpCat)) (𝟙 XA ≫ gA) rfl).IsGroupMap := hΦ.comp SectionMap.isGroupMap_id _ rfl
  obtain ⟨ι, hι, hιΦ⟩ := SectionMap.exists_groupIso hF hS hFA (isInverseImage_unitGroupOn hF (𝟙 XA)) (isGroupMap_unitGroupOn hF (𝟙 XA)) hHΦ hhΦ
  have hιΦ' {W : X.Etale} {V : XA.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ 𝟙 XA ≫ gA) (hk' : k ≫ W.hom = V.hom ≫ gA)
      (g : F.obj (op W)) : ι.app (op V) ((unitGroupOn hF gA (𝟙 XA)).gapp k hk g) = Φ.gapp k hk' g := by
    refine (hιΦ W V k hk g).trans ?_
    refine (SectionMap.comp_app Φ (SectionMap.id (FA ⋙ forget GrpCat)) (𝟙 XA ≫ gA) rfl (W := W) (V := V) (N := V) k hk' (𝟙 _)
      ((Category.id_comp _).trans (Category.comp_id _).symm) k hk (Category.id_comp _) g).trans ?_
    exact SectionMap.id_app_id _ _
  -- the torsor comes from a scheme étale over `S`
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, P₁, Y₂, X₂, a₂, _, b₂, hb₂, a', _, f₂, hsq₂, b', hb', w, hy, ⟨Θ⟩⟩ :=
    H a (𝟙 _) a gA fA (IsPullback.of_vert_isIso ⟨by simp⟩) hA (𝟙 _) (𝟙 _) fA (IsPullback.of_horiz_isIso ⟨by simp⟩) (P'.ofGroupHom ι)
      (closedPoint A)
  obtain ⟨σ', hσ'⟩ := exists_section_of_isStrictlyHenselian a₂ hy
  -- the maps to `X₁` and `X₂`
  let τ : XA ⟶ X₂ := hsq₂.lift (𝟙 _) (fA ≫ σ') (by rw [Category.id_comp, Category.assoc, hσ', Category.comp_id])
  have hτ₁ : τ ≫ a' = 𝟙 _ := hsq₂.lift_fst _ _ _
  have hτ₂ : τ ≫ f₂ = fA ≫ σ' := hsq₂.lift_snd _ _ _
  let m : XA ⟶ X₁ := τ ≫ b'
  have hm₁ : m ≫ e' = gA := by rw [Category.assoc, w, reassoc_of% hτ₁, Category.id_comp]
  have hm₂ : m ≫ f₁ = fA ≫ σ' ≫ b₂ := by rw [Category.assoc, hb', reassoc_of% hτ₂]
  -- the torsor `P'` is the inverse image of `P₁`
  let ΦP := Φ.restrictSource e' m hm₁
  let P'₀ := P'.ofGroupHom ι
  let Θ₀ : SectionMap τ (etaleRestrictTorsor a' P'₀).obj P'₀.obj := (SectionMap.id P'₀.obj).restrictSource a' τ hτ₁
  let Θ₁ : SectionMap m P₁.obj P'.obj := Θ.sectionMap.comp Θ₀ m rfl
  have hΘ₁ : SectionMap.IsEquivariant (G := restrictGroup F e') ΦP Θ₁ := fun W N j hj x p ↦ by
    let V := (Scheme.Etale.pullback b').obj W
    have hl : j ≫ W.hom = (N.hom ≫ τ) ≫ b' := by rw [hj, Category.assoc]
    let l : N.left ⟶ V.left := pullback.lift j (N.hom ≫ τ) hl
    have hl₁ : l ≫ pullback.fst W.hom b' = j := pullback.lift_fst _ _ _
    have hl₂ : l ≫ V.hom = N.hom ≫ τ := pullback.lift_snd _ _ _
    let r : N ⟶ (Scheme.Etale.map a').obj V := MorphismProperty.Over.homMk l (by
      change l ≫ V.hom ≫ a' = N.hom
      rw [reassoc_of% hl₂, hτ₁]
      exact Category.comp_id _)
    let y : (restrictGroup (Scheme.etalePullbackGroup gA hF) (𝟙 XA)).obj (op ((Scheme.Etale.map a').obj V)) :=
      SectionMap.gapp (G := restrictGroup F e') (G' := (Scheme.Etale.map a').op ⋙ restrictGroup (Scheme.etalePullbackGroup gA hF) (𝟙 XA))
        ((unitGroupOn hF gA (𝟙 XA)).restrict e' a' b' w) (V := V) (pullback.fst W.hom b') pullback.condition x
    have e₁ := Θ.isEquivariant_sectionMap hF w (W := W) (V := V) (pullback.fst W.hom b') pullback.condition x p
    have e₂ : Θ₁.app j hj (x • p) = P'₀.obj.map r.op (Θ.sectionMap.app (V := V) (pullback.fst W.hom b') pullback.condition (x • p)) := rfl
    have e₃ : Θ₁.app j hj p = P'₀.obj.map r.op (Θ.sectionMap.app (V := V) (pullback.fst W.hom b') pullback.condition p) := rfl
    -- the image of `x`
    let W₀ := (Scheme.Etale.map e').obj W
    have hj₀ : j ≫ W₀.hom = N.hom ≫ 𝟙 XA ≫ gA := by
      change j ≫ W.hom ≫ e' = _
      rw [reassoc_of% hl, w, reassoc_of% hτ₁]
    have hj₀' : j ≫ W₀.hom = N.hom ≫ gA := hj₀.trans (congrArg (N.hom ≫ ·) (Category.id_comp _))
    have e₄ : (restrictGroup (Scheme.etalePullbackGroup gA hF) (𝟙 XA)).map r.op y = (unitGroupOn hF gA (𝟙 XA)).gapp (W := W₀) j hj₀ x :=
      (unitGroupOn hF gA (𝟙 XA)).map_app (W := W₀) (V := (Scheme.Etale.map a').obj V) (V' := N) (pullback.fst W.hom b') (by
        change pullback.fst W.hom b' ≫ W.hom ≫ e' = (pullback.snd W.hom b' ≫ a') ≫ 𝟙 XA ≫ gA
        rw [pullback.condition_assoc, w, Category.assoc]) r j hj₀ hl₁ x
    have e₅ : ι.app (op N) ((unitGroupOn hF gA (𝟙 XA)).gapp (W := W₀) j hj₀ x) = Φ.gapp (W := W₀) j hj₀' x := hιΦ' (W := W₀) j hj₀ hj₀' x
    refine e₂.trans ((congrArg (P'₀.obj.map r.op) e₁).trans ?_)
    refine (P'₀.map_smul' r.op y _).trans ?_
    have e₆ : ι.app (op N) ((restrictGroup (Scheme.etalePullbackGroup gA hF) (𝟙 XA)).map r.op y) = Φ.gapp (W := W₀) j hj₀' x :=
      (congrArg (ι.app (op N)) e₄).trans e₅
    exact congrArg (fun z : FA.obj (op N) ↦ z • (show P'.obj.obj (op N) from Θ₁.app j hj p)) e₆
  -- the torsor on the fibre product
  let W : S.Etale := Scheme.Etale.mk e
  let r : overEtale f W ⟶ X₁ := hsq₁.lift (overProj f W) (overBase f W) pullback.condition.symm
  have hr₁ : r ≫ e' = overProj f W := hsq₁.lift_fst _ _ _
  have hr₂ : r ≫ f₁ = overBase f W := hsq₁.lift_snd _ _ _
  let Φr := (idOn F (overProj f W)).restrictSource e' r hr₁
  have HΦr : Φr.IsInverseImage := (isInverseImage_idOn (F := F) (overProj f W)).restrictSource e' r hr₁
  have hΦr : SectionMap.IsGroupMap (G := restrictGroup F e') (G' := restrictGroup F (overProj f W)) Φr :=
    (isGroupMap_idOn (F := F) (overProj f W)).restrictSource e' r hr₁
  have hF₁ := isSheaf_restrictGroup hF e'
  obtain ⟨P, ΘP, hΘP⟩ := SectionMap.exists_torsor hF₁ (isSheaf_restrictGroup hF (overProj f W)) HΦr hΦr P₁
  have hkw : fA ≫ σ' ≫ b₂ = m ≫ f₁ := hm₂.symm
  have hfac : (fA ≫ σ' ≫ b₂) ≫ W.hom = gA ≫ f := by
    change (fA ≫ σ' ≫ b₂) ≫ e = gA ≫ f
    rw [hkw, Category.assoc, ← hsq₁.w, ← Category.assoc, hm₁]
  let n : XA ⟶ overEtale f W := pullback.lift (fA ≫ σ' ≫ b₂) gA hfac
  have hn₁ : n ≫ overBase f W = fA ≫ σ' ≫ b₂ := pullback.lift_fst _ _ _
  have hn₂ : n ≫ overProj f W = gA := pullback.lift_snd _ _ _
  have hnr : n ≫ r = m := by
    apply hsq₁.hom_ext
    · rw [Category.assoc, hr₁, hn₂, hm₁]
    · rw [Category.assoc, hr₂, hn₁, hm₂]
  obtain ⟨P'₁, hP'₁⟩ := exists_isInverseTorsor hF hFA HΦ hΦ n hn₂ P
  have e₁ : SectionMap.IsTorsorInverseImage (G := restrictGroup F e') ΦP P₁ P'₁ := by
    refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F e') (G' := restrictGroup F (overProj f W)) (Φ := Φr)
      (Φ' := Φ.restrictSource (overProj f W) n hn₂) (ht := hnr) (fun C N j hj x ↦ ?_) ⟨ΘP, hΘP⟩ hP'₁
    have hl : j ≫ C.hom = (N.hom ≫ n) ≫ r := by rw [hj, Category.assoc, hnr]
    let l : N.left ⟶ pullback C.hom r := pullback.lift j (N.hom ≫ n) hl
    have hl₁ : l ≫ pullback.fst C.hom r = j := pullback.lift_fst _ _ _
    have hl₂ : l ≫ pullback.snd C.hom r = N.hom ≫ n := pullback.lift_snd _ _ _
    let b : (Scheme.Etale.map (overProj f W)).obj ((Scheme.Etale.pullback r).obj C) ⟶ (Scheme.Etale.map e').obj C :=
      MorphismProperty.Over.homMk (pullback.fst C.hom r) (by
        change pullback.fst C.hom r ≫ C.hom ≫ e' = pullback.snd C.hom r ≫ overProj f W
        rw [pullback.condition_assoc, hr₁])
    have hj₀ : j ≫ C.hom ≫ e' = N.hom ≫ gA := by rw [reassoc_of% hj, hm₁]
    have hl₀ : l ≫ pullback.snd C.hom r ≫ overProj f W = N.hom ≫ gA := by rw [reassoc_of% hl₂, hn₂]
    exact Φ.app_map (W := (Scheme.Etale.map e').obj C) (W' := (Scheme.Etale.map (overProj f W)).obj ((Scheme.Etale.pullback r).obj C)) (V := N)
      l hl₀ b j hj₀ hl₁ x
  obtain ⟨i⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso (HΦ.restrictSource e' m hm₁)
    (hΦ.restrictSource e' m hm₁) e₁ ⟨Θ₁, hΘ₁⟩
  refine ⟨W, σ' ≫ b₂, ?_, P, n, hn₂, hn₁, hP'₁.of_iso (Iso.refl _) i⟩
  change (σ' ≫ b₂) ≫ e = a
  rw [Category.assoc, hb₂, reassoc_of% hσ', Category.id_comp]

end Near

section Injective

variable (hlc : Scheme.IsLocallyConstantSheaf (groupSheaf hF)) (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF)
  (hf : f.IsLocallyZeroAcyclic)

include hlc hcp hf in
/-- Two torsors with the same class near a point `t` of the strict localization at `s` are isomorphic near `s`. -/
theorem isLocallyIsoOverAt_of_specialization_of_isLocallyZeroAcyclic {N : S.Etale} (P Q : R1Torsor f F N) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (k : Spec s.strictLocalization ⟶ N.left) (hk : k ≫ N.hom = s.fromSpecStrictLocalization) {K : Type u} [Field K]
    [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec s.strictLocalization) (h : IsLocallyIsoOverAt (overBase f N) P Q ((t ≫ k) (closedPoint K))) :
    IsLocallyIsoOverAt (overBase f N) P Q ((s.toSpecStrictLocalization ≫ k) (closedPoint Ω)) := by
  have hN : Etale N.hom := N.prop
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Spec (.of Ω) ⟶ N.left, ξ = s.toSpecStrictLocalization ≫ k := ⟨_, rfl⟩
  have hs : ξ ≫ N.hom = s := by
    rw [hξ, Category.assoc, hk]
    exact s.toSpecStrictLocalization_fromSpecStrictLocalization
  subst hs
  have hk' := inv_strictLocalizationMap_comp ξ k hk hξ.symm
  obtain ⟨W, w, _, ⟨w₀, hw₀⟩, ⟨φ⟩⟩ := h
  obtain ⟨z, hz, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed w (t ≫ k) w₀ (hw₀.trans (congrArg (t ≫ k) (Subsingleton.elim _ _)))
  obtain ⟨W', w', _, z', hz', hφ'⟩ := exists_iso_of_specialization_of_isLocallyZeroAcyclic hF hlc hcp hf (isPullback_over f N) P Q ξ
    (t ≫ inv (N.hom.strictLocalizationMap ξ)) w z (by rw [hz, Category.assoc, hk']) φ
  refine ⟨W', w', inferInstance, ⟨z' (closedPoint Ω), ?_⟩, hφ'⟩
  rw [← Scheme.Hom.comp_apply, hz']
  exact congr($hξ (closedPoint Ω))

end Injective

section Main

variable {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}

/-- **XIII 1.14, the specialization maps of `R¹f_* F` are injective**: let `f : X ⟶ S` be locally `0`-acyclic and `F` a locally constant sheaf of groups
on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 0`. The hypotheses are those of SGA. -/
theorem injective_specialization_R1_of_isLocallyZeroAcyclic (hlc : Scheme.IsLocallyConstantSheaf (groupSheaf hF)) (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF)
    (hf : f.IsLocallyZeroAcyclic) (hA : IsDirectImageR1 f F A c) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec s.strictLocalization)
    (htt : t ≫ (Scheme.Etale.top (Spec s.strictLocalization)).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t) :
    Function.Injective ((sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A)).app
      (W := Scheme.Etale.top (Spec s.strictLocalization)) (V := Scheme.Etale.top (Spec (.of K))) t htt) := by
  intro b b' hbb
  obtain ⟨N, k, hk, Q, Q', rfl, rfl⟩ := hA.exists_common_class (hF := hF) s b b'
  have hk' : k ≫ N.hom = s.fromSpecStrictLocalization := hk.trans (Category.id_comp _)
  have hz : (t ≫ k) ≫ N.hom = t ≫ s.fromSpecStrictLocalization := by rw [Category.assoc, hk']
  have e₁ := app_unit_eq_valueAt (A := A) s t k hk htt hz (c N Q)
  have e₂ := app_unit_eq_valueAt (A := A) s t k hk htt hz (c N Q')
  obtain ⟨W, b, w, hw, hb⟩ := exists_map_eq_of_valueAt_eq s t (e₁.symm.trans (hbb.trans e₂))
  have hloc := hA.isLocallyIsoOverAt_of_map_eq (hF := hF) b hb w
  rw [hw] at hloc
  exact hA.app_class_eq (hF := hF) s k hk (isLocallyIsoOverAt_of_specialization_of_isLocallyZeroAcyclic hlc hcp hf Q Q' s k hk' t hloc)

/-- **XIII 1.14, the specialization maps of `R¹f_* F` are surjective**: let `f : X ⟶ S` be locally `1`-aspherical for a set `L` of primes, and `F` a locally
constant sheaf of ind-`L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 1`. The hypotheses are those of SGA. -/
theorem surjective_specialization_R1_of_isLocallyOneAspherical {L : Set ℕ} (hL : IsLocallyConstantIndLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsLocallyOneAspherical L f) (hA : IsDirectImageR1 f F A c)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec s.strictLocalization)
    (htt : t ≫ (Scheme.Etale.top (Spec s.strictLocalization)).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t) :
    Function.Surjective ((sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A)).app
      (W := Scheme.Etale.top (Spec s.strictLocalization)) (V := Scheme.Etale.top (Spec (.of K))) t htt) := by
  intro y
  -- the element is the class of a torsor near the image of `t`
  obtain ⟨W, z, hz, x, rfl⟩ := exists_valueAt_eq s t y
  obtain ⟨W₁, a₁, P, ⟨w₁, hw₁⟩, hP⟩ := hA.exists_local W x (z (closedPoint K))
  have ha₁ := Scheme.etale_etaleHom_left a₁
  obtain ⟨z₁, hz₁, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a₁.left z w₁ (hw₁.trans (congrArg z (Subsingleton.elim _ _)))
  have hz₁W : z₁ ≫ W₁.hom = t ≫ s.fromSpecStrictLocalization := by
    have h₁ : a₁.left ≫ W.hom = W₁.hom := MorphismProperty.Over.w a₁
    rw [← h₁, reassoc_of% hz₁, hz]
  have hx : valueAt A s t z hz x = valueAt A s t z₁ hz₁W (c W₁ P) := by
    rw [← hP]
    exact (valueAt_map s t a₁ z₁ hz₁W z hz hz₁ x).symm
  -- the strict localization and the geometric fibre
  let σ := s.fromSpecStrictLocalization
  let gA : pullback σ f ⟶ X := pullback.snd σ f
  let fA : pullback σ f ⟶ Spec s.strictLocalization := pullback.fst σ f
  have hsqA : IsPullback gA fA f σ := (IsPullback.of_hasPullback σ f).flip
  let m : pullback fA t ⟶ pullback σ f := pullback.fst fA t
  let fK : pullback fA t ⟶ Spec (.of K) := pullback.snd fA t
  have hsqK : IsPullback m fK fA t := IsPullback.of_hasPullback fA t
  have hFA := Scheme.isSheaf_etalePullbackGroup gA hF
  have HΦA := SectionMap.isInverseImage_unitGroup (m := gA) hF
  have hΦA := SectionMap.isGroupMap_unitGroup (m := gA) hF
  have hFK := Scheme.isSheaf_etalePullbackGroup m hFA
  have HΦK := SectionMap.isInverseImage_unitGroup (m := m) hFA
  have hΦK := SectionMap.isGroupMap_unitGroup (m := m) hFA
  have HΦX := HΦA.comp HΦK (m ≫ gA) rfl
  have hΦX := hΦA.comp hΦK (m ≫ gA) rfl
  have hfac : (fK ≫ z₁) ≫ W₁.hom = (m ≫ gA) ≫ f := by
    rw [Category.assoc, hz₁W, Category.assoc, hsqA.w, ← Category.assoc, ← hsqK.w, Category.assoc]
  let n₁ : pullback fA t ⟶ overEtale f W₁ := pullback.lift (fK ≫ z₁) (m ≫ gA) hfac
  have hn₁ : n₁ ≫ overProj f W₁ = m ≫ gA := pullback.lift_snd _ _ _
  obtain ⟨R, hR⟩ := exists_isInverseTorsor hF hFK HΦX hΦX n₁ hn₁ P
  -- the torsor on the geometric fibre comes from a neighbourhood of `s`
  obtain ⟨PA, Θ, hΘ⟩ := exists_torsor_specialization_of_isLocallyOneAspherical hsqA hsqK hFA hFK HΦA hΦA HΦK hΦK
    (Scheme.Hom.isLocallyIntegral_of_weaklyEtale s.fromSpecStrictLocalization) hL hcp.2 hf R
  obtain ⟨Nl, k, hk', Pl, π, hπ, hπb, hPl⟩ := exists_torsor_nbhd_of_isStrictlyHenselian hsqA hFA HΦA hΦA hcp.2 PA
  have hmπ : (m ≫ π) ≫ overProj f Nl = m ≫ gA := by rw [Category.assoc, hπ]
  have hPR := hPl.comp ⟨Θ, hΘ⟩ (t := m ≫ π) rfl hmπ
  have hk : k ≫ Nl.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫ s.fromSpecStrictLocalization := hk'.trans (Category.id_comp _).symm
  have hkz : (t ≫ k) ≫ Nl.hom = t ≫ s.fromSpecStrictLocalization := by rw [Category.assoc, hk']
  refine ⟨(sheafUnitMap s.fromSpecStrictLocalization A).app (W := Nl) (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c Nl Pl),
    ?_⟩
  rw [app_unit_eq_valueAt (A := A) s t k hk htt hkz, hx]
  -- the two torsors on a common neighbourhood of the image of `t`
  let N := Scheme.Etale.fibreProd W₁ Nl
  let b₁ : N ⟶ W₁ := Scheme.Etale.fibreFst W₁ Nl
  let b₂ : N ⟶ Nl := Scheme.Etale.fibreSnd W₁ Nl
  let zN : Spec (.of K) ⟶ N.left := pullback.lift z₁ (t ≫ k) (hz₁W.trans hkz.symm)
  have hzN₁ : zN ≫ b₁.left = z₁ := pullback.lift_fst _ _ _
  have hzN₂ : zN ≫ b₂.left = t ≫ k := pullback.lift_snd _ _ _
  have hzN : zN ≫ N.hom = t ≫ s.fromSpecStrictLocalization := by
    have h₁ : b₁.left ≫ W₁.hom = N.hom := MorphismProperty.Over.w b₁
    rw [← h₁, reassoc_of% hzN₁, hz₁W]
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF b₁ P
  obtain ⟨Q', hQ'⟩ := exists_isRestriction hF b₂ Pl
  have e₁ : valueAt A s t z₁ hz₁W (c W₁ P) = valueAt A s t zN hzN (c N Q) := by
    rw [← hA.map_eq b₁ P Q hQ]
    exact (valueAt_map s t b₁ zN hzN z₁ hz₁W hzN₁ _).symm
  have e₂ : valueAt A s t (t ≫ k) hkz (c Nl Pl) = valueAt A s t zN hzN (c N Q') := by
    rw [← hA.map_eq b₂ Pl Q' hQ']
    exact (valueAt_map s t b₂ zN hzN (t ≫ k) hkz hzN₂ _).symm
  rw [e₁, e₂]
  -- they have the same inverse image on the geometric fibre
  have hfacN : (fK ≫ zN) ≫ N.hom = (m ≫ gA) ≫ f := by
    rw [Category.assoc, hzN, Category.assoc, hsqA.w, ← Category.assoc, ← hsqK.w, Category.assoc]
  let n : pullback fA t ⟶ overEtale f N := pullback.lift (fK ≫ zN) (m ≫ gA) hfacN
  have hn : n ≫ overProj f N = m ≫ gA := pullback.lift_snd _ _ _
  have hn' : n ≫ overBase f N = fK ≫ zN := pullback.lift_fst _ _ _
  have hnb₁ : n ≫ overMap f b₁ = n₁ := by
    apply (isPullback_over f W₁).hom_ext
    · rw [Category.assoc, overMap_proj, hn, hn₁]
    · rw [Category.assoc, overMap_base, reassoc_of% hn', hzN₁]
      exact (pullback.lift_fst _ _ _).symm
  have hnb₂ : n ≫ overMap f b₂ = m ≫ π := by
    apply (isPullback_over f Nl).hom_ext
    · rw [Category.assoc, overMap_proj, hn, hmπ]
    · rw [Category.assoc, overMap_base, reassoc_of% hn', hzN₂, Category.assoc, hπb, ← reassoc_of% hsqK.w]
  have hRQ := hQ.desc hF hFK HΦX hΦX hR hn hnb₁
  have hRQ' := hQ'.desc hF hFK HΦX hΦX hPR hn hnb₂
  have hloc := isLocallyIsoOverAt_of_isInverseTorsor hcp.1 (t ≫ σ) zN hzN (hsqK.paste_horiz hsqA) hFK HΦX hΦX hn' hRQ hRQ'
  obtain ⟨M, a, ⟨v, hv⟩, ha⟩ := hA.exists_map_eq (hF := hF) hloc
  have hae := Scheme.etale_etaleHom_left a
  obtain ⟨zM, hzM, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a.left zN v (hv.trans (congrArg zN (Subsingleton.elim _ _)))
  have hzM' : zM ≫ M.hom = t ≫ s.fromSpecStrictLocalization := by
    have h₁ : a.left ≫ N.hom = M.hom := MorphismProperty.Over.w a
    rw [← h₁, reassoc_of% hzM, hzN]
  rw [← valueAt_map s t a zM hzM' zN hzN hzM, ← valueAt_map s t a zM hzM' zN hzN hzM, ha]

/-- **XIII 1.14, for the sheaf `R¹f_* F`**: let `f : X ⟶ S` be locally `1`-aspherical for a set `L` of primes, and `F` a locally constant sheaf of
ind-`L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 1`. Then the specialization maps of `R¹f_* F` are bijective. The
hypotheses are those of SGA. (Geometric points have values in algebraically closed fields.) -/
theorem isConstantAlongSpecializations_R1_of_isLocallyOneAspherical {L : Set ℕ} (hL : IsLocallyConstantIndLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsLocallyOneAspherical L f) (hA : IsDirectImageR1 f F A c) :
    IsConstantAlongSpecializations A := by
  intro Ω _ _ s K _ _ t
  have htt : t ≫ (Scheme.Etale.top (Spec s.strictLocalization)).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  exact (SectionMap.bijective_app_top_iff (isInverseImage_sheafUnitMap t _) htt).1
    ⟨injective_specialization_R1_of_isLocallyZeroAcyclic (hL.isLocallyConstantSheaf hF) hcp.1 hf.isLocallyZeroAcyclic hA s t htt,
      surjective_specialization_R1_of_isLocallyOneAspherical hL hcp hf hA s t htt⟩

/-- **XIII 1.16, for `R¹f_* F`**: with the hypotheses of `isConstantAlongSpecializations_R1_of_isLocallyOneAspherical`, if `R¹f_* F` is constructible, it
is locally constant (with finite values). Here `R¹f_* F` is constructible locally for the étale topology on `S`, which is weaker than in SGA. -/
theorem isLocallyConstantFiniteSheaf_R1_of_isLocallyOneAspherical {L : Set ℕ} (hL : IsLocallyConstantIndLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsLocallyOneAspherical L f) (hA : IsDirectImageR1 f F A c)
    (hcons : IsEtaleLocallyConstructible A) : Scheme.IsLocallyConstantFiniteSheaf A :=
  isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations hcons 
    (isConstantAlongSpecializations_R1_of_isLocallyOneAspherical hL hcp hf hA)

/-- **XIII 1.14** for the sheaf `R¹f_* F` itself: see `isConstantAlongSpecializations_R1_of_isLocallyOneAspherical`. -/
theorem isConstantAlongSpecializations_directImageR1 {L : Set ℕ} (hL : IsLocallyConstantIndLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsLocallyOneAspherical L f) :
    IsConstantAlongSpecializations (directImageR1 f hF) :=
  isConstantAlongSpecializations_R1_of_isLocallyOneAspherical hL hcp hf (isDirectImageR1_directImageR1 f hF)

/-- **XIII 1.16** for the sheaf `R¹f_* F` itself: see `isLocallyConstantFiniteSheaf_R1_of_isLocallyOneAspherical`. -/
theorem isLocallyConstantFiniteSheaf_directImageR1 {L : Set ℕ} (hL : IsLocallyConstantIndLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsLocallyOneAspherical L f)
    (hcons : IsEtaleLocallyConstructible (directImageR1 f hF)) : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f hF) :=
  isLocallyConstantFiniteSheaf_R1_of_isLocallyOneAspherical hL hcp hf (isDirectImageR1_directImageR1 f hF) hcons

end Main

end SGA.SGA1.ExposeXIII
