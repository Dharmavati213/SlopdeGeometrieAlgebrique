/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FibresLE
import SGA.SGA1.ExposeXIII.TameStrata

/-!
# SGA 1, Exposé XIII, 2.4 2): charts near the points of a stratum

Notation of `SGA.SGA1.ExposeXIII.TameStrata`: a divisor with strictly normal crossings, a stratum, the Kummer covering `V ⟶ U` of level `e`. Let `T` be a
part of the stratum such that `e` is divisible by all the `d ≤ N` that are invertible at a point of `T`.

* `exists_stratumChart_kummer`: if `A` is a locally constant sheaf of finite sets on `U`, tame near the points of `T`, whose fibres have at most `N`
  elements, there is a chart near each point of `T`.
* `exists_section_of_isTameTorsorNear`: a torsor under a sheaf of groups with these properties, tame near a point over `T`, has a section over
  `V ×_X W`, for a neighbourhood `W` of the point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- Sections through each point, for a base change of the covering. -/
lemma HasSections.of_isPullback_base {V U V' U' K : Scheme.{u}} {v : V ⟶ U} {m : V' ⟶ V} {v' : V' ⟶ U'} {c : U' ⟶ U} (hm : IsPullback m v' v c)
    {k : K ⟶ U'} (h : HasSections (pullback.snd v' k)) : HasSections (pullback.snd v (k ≫ c)) := by
  let q : pullback v (k ≫ c) ⟶ V' := hm.lift (pullback.fst _ _) (pullback.snd _ _ ≫ k) (by rw [pullback.condition, Category.assoc])
  have hq : IsPullback q (pullback.snd v (k ≫ c)) v' k := by
    refine IsPullback.of_right (h₁₂ := m) (h₂₂ := c) (v₁₃ := v) ?_ (hm.lift_snd _ _ _) hm
    rw [hm.lift_fst]
    exact IsPullback.of_hasPullback _ _
  exact h.of_iso hq.isoPullback hq.isoPullback_hom_snd

section Self

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {I : Set ι}
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤)))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

omit [Finite ι] in
/-- The Kummer covering of the strict localization has a section through each point over itself. -/
lemma hasSections_kummerRestrict_self {n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ} (hn : ∀ j, IsUnit (n j : ξ.strictLocalization)) :
    HasSections (pullback.snd (kummerRestrict ξ (f := f) n) (kummerRestrict ξ (f := f) n)) := fun z ↦ by
  let κ := (pullback (kummerRestrict ξ (f := f) n) (kummerRestrict ξ (f := f) n)).residueField z
  let ζ₀ : Spec κ ⟶ pullback (kummerRestrict ξ (f := f) n) (kummerRestrict ξ (f := f) n) := Scheme.fromSpecResidueField _ z
  obtain ⟨ζ, hζ, -⟩ := exists_kummerCoord_eq ξ hn (K := κ) (b := ζ₀ ≫ pullback.snd _ _) (b' := ζ₀ ≫ pullback.fst _ _) rfl
    (by rw [Category.assoc, Category.assoc, pullback.condition])
  let s : kummerOpen ξ (f := f) n ⟶ pullback (kummerRestrict ξ (f := f) n) (kummerRestrict ξ (f := f) n) :=
    pullback.lift (kummerOpenHom ξ (kummerScale ξ ζ)) (𝟙 _) (by rw [kummerOpenHom_kummerRestrict, Category.id_comp])
  have hs : (ζ₀ ≫ pullback.snd _ _) ≫ s = ζ₀ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      exact hζ.symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  refine ⟨s, pullback.lift_snd _ _ _, (ζ₀ ≫ pullback.snd _ _) (closedPoint κ), ?_⟩
  refine (Scheme.Hom.comp_apply _ s _).symm.trans (congr($hs (closedPoint κ)).trans ?_)
  exact Scheme.fromSpecResidueField_apply _ _

/-- The Kummer covering of `U` has a section through each point over a scheme `K` which maps to `Ū` and to the Kummer covering. -/
lemma hasSections_kummerCover_self (hξ : ξ.imagePoint ∈ stratum f I) {K : Scheme.{u}} (a : K ⟶ Spec ξ.strictLocalization) (c : K ⟶ U)
    (hac : a ≫ ξ.fromSpecStrictLocalization = c ≫ i) (g : K ⟶ globalKummer f I fun _ ↦ e) (hg : g ≫ globalKummerMap f I (fun _ ↦ e) = c ≫ i) :
    HasSections (pullback.snd (kummerCover I hi he).hom c) := by
  obtain rfl : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} = I := Set.ext hξ
  have hen : IsUnit (e : ξ.strictLocalization) := by
    have h := he.map (ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom).hom
    rwa [map_natCast] at h
  let n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ := fun _ ↦ e
  obtain ⟨l, hl⟩ := exists_isPullback_kummerRestrict (f := f) ξ n
  let c₁ := complementToOpen ξ hi
  have hc₁ : c₁ ≫ i = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization := complementToOpen_comp ξ hi
  let m : kummerOpen ξ n ⟶ pullback (globalKummerMap f _ n) i := pullback.lift l (kummerRestrict ξ n ≫ c₁) (by
    rw [hl.w, Category.assoc, hc₁])
  have hm : IsPullback m (kummerRestrict ξ n) (pullback.snd (globalKummerMap f _ n) i) c₁ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := i) (v₁₃ := globalKummerMap f _ n) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hc₁]
    exact hl
  have hsec : HasSections (pullback.snd (pullback.snd (globalKummerMap f _ n) i) (kummerRestrict ξ n ≫ c₁)) :=
    .of_isPullback_base hm (hasSections_kummerRestrict_self ξ (n := n) fun _ ↦ hen)
  let b : K ⟶ (complementOpens ξ f : Scheme.{u}) := pullback.lift a c hac ≫ (complementIso ξ hi).inv
  have hb₁ : b ≫ (complementOpens ξ f).ι = a := by
    rw [← complementIso_hom_fst ξ hi, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hb₂ : b ≫ c₁ = c := by
    change (_ ≫ (complementIso ξ hi).inv) ≫ (complementIso ξ hi).hom ≫ pullback.snd _ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  let κ : K ⟶ kummerOpen ξ n := hl.lift g b (by rw [hg, reassoc_of% hb₁, hac])
  have hκ : κ ≫ kummerRestrict ξ n = b := hl.lift_snd _ _ _
  exact hsec.pullback_snd_of_comp κ (by rw [reassoc_of% hκ, hb₂])

end Self

section Charts

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {I : Set ι} (hI : I.Nonempty)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤))) (he0 : 0 < e)
  {N : ℕ} {T : Set X} (hTI : T ⊆ stratum f I)
  (hTe : ∀ x ∈ T, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ X.basicOpen (d : Γ(X, ⊤)) → d ∣ e)

include hf in
/-- A tame sheaf is tame near each geometric point. -/
lemma IsTameOn.isTameNear_self {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (h : IsTameOn p (⋃ j, X.zeroLocus {f j}) i A) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) : IsTameNear ξ p hi A := by
  have h₁ := h.isTameNear (isNormalCrossingsSupport_iUnion_zeroLocus hf) hA (e := 𝟙 X) (f := f) (by ext; rfl) hi (𝟙 U)
    (by rw [Category.id_comp, Category.comp_id]) ξ
  refine IsTamelyRamifiedSheaf.of_iso ((Scheme.etalePullback (complementToOpen ξ hi)).mapIso (etalePullbackIdIso A)) ?_
  exact IsTamelyRamifiedSheaf.congr (by rw [Category.id_comp]) rfl h₁

variable {W : X.Etale}

include hf hI hTI hTe he0 in
/-- A tame covering `G` of `U ×_X W`, whose fibres have at most `N` elements, has sections over `V ×_X W'`, for a neighbourhood `W'` of a point over
`T`. -/
theorem exists_hasSections_nbhd_kummerCover {A : Sheaf (overEtale i W).smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameOn (W.hom ≫ p) (W.hom ⁻¹' ⋃ j, X.zeroLocus {f j}) (overBase i W) A) (hN : HasFibresLE A N) {G : (overEtale i W).Etale}
    [IsFinite G.hom] (φ : (etaleYoneda _).obj G ≅ A) (w : W.left) (hw : W.hom w ∈ T) :
    ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      HasSections (pullback.snd G.hom (((overCover i (kummerCover I hi he)).map a).left ≫ (coverObj i (kummerCover I hi he) W).hom)) := by
  have hW : Etale W.hom := W.prop
  have hV := isFinite_kummerCover I hi he he0
  have hV₁ := quasiCompact_kummerCover I hi he he0
  have hV₂ := quasiSeparated_kummerCover I hi he he0
  let ξ := geometricPointAt W.left w
  have hξ : ξ.imagePoint = w := imagePoint_geometricPointAt w
  have hY : W.hom ⁻¹' ⋃ j, X.zeroLocus {f j} = ⋃ j, W.left.zeroLocus {pullbackFunctions W.hom f j} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
  have hfW : IsStrictNormalCrossings (W.hom ≫ p) (pullbackFunctions W.hom f) := hf.comp_etale W.hom
  rw [hY] at hAt
  have hnear : IsTameNear ξ (W.hom ≫ p) (range_nbhd hi W.hom) A := IsTameOn.isTameNear_self hfW (range_nbhd hi W.hom) hA hAt ξ
  have hG : IsTameCoveringNear hi p ξ G :=
    IsTamelyRamifiedSheaf.of_iso ((Scheme.etalePullback (complementToOpen ξ (range_nbhd hi W.hom))).mapIso φ.symm) hnear
  have hsec := hasSections_kummerCover hf hI hi he ξ (hξ.symm ▸ hTI hw) hG (hN.of_iso φ.symm) (fun d hd hdN hdu ↦ by
    refine hTe _ hw d hd hdN ?_
    have h₁ := imagePoint_mem_basicOpen_natCast (ξ ≫ W.hom) d ((isUnit_natCast_strictLocalization_iff ξ d).1 hdu)
    rw [Scheme.Hom.imagePoint_comp] at h₁
    rwa [hξ] at h₁)
  obtain ⟨W', a, ha, h⟩ := exists_hasSections_nbhd ξ hsec
  exact ⟨W', a, hξ ▸ ha, h⟩

omit [IsOpenImmersion i] in
/-- Sections of a covering over `V ×_X W'`, seen over `U` and over `U ×_X W`. -/
lemma hasSections_overCover_iff {V B : U.Etale} {W' : X.Etale} (a : W' ⟶ W) :
    HasSections (pullback.snd ((Scheme.Etale.pullback (overProj i W)).obj B).hom (((overCover i V).map a).left ≫ (coverObj i V W).hom)) ↔
      HasSections (pullback.snd B.hom ((overCover i V).obj W').hom) := by
  have h₁ : (((overCover i V).map a).left ≫ (coverObj i V W).hom) ≫ overProj i W = ((overCover i V).obj W').hom := by
    have h₂ : (coverObj i V W).hom ≫ overProj i W = ((overCover i V).obj W).hom := MorphismProperty.Over.w (overCoverSnd i V W)
    rw [Category.assoc, h₂]
    exact MorphismProperty.Over.w ((overCover i V).map a)
  rw [← h₁]
  exact hasSections_pullback_snd_iff B.hom (overProj i W) _

include hTI he0 in
/-- The Kummer covering has sections over itself, near the points of the stratum. -/
theorem exists_hasSections_nbhd_kummerCover_self (w : W.left) (hw : W.hom w ∈ T) : ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
    HasSections (pullback.snd (kummerCover I hi he).hom ((overCover i (kummerCover I hi he)).obj W').hom) := by
  have hW : Etale W.hom := W.prop
  have hV := isFinite_kummerCover I hi he he0
  have hV₁ := quasiCompact_kummerCover I hi he he0
  have hV₂ := quasiSeparated_kummerCover I hi he he0
  let V := kummerCover I hi he
  let ξ := geometricPointAt W.left w
  have hξ : ξ.imagePoint = w := imagePoint_geometricPointAt w
  have hVf : IsFinite ((Scheme.Etale.pullback (overProj i W)).obj V).hom := inferInstanceAs (IsFinite (pullback.snd V.hom (overProj i W)))
  have hξ' : (ξ ≫ W.hom).imagePoint ∈ stratum f I := by
    rw [Scheme.Hom.imagePoint_comp, hξ]
    exact hTI hw
  have hsec : HasSections (pullback.snd V.hom ((strictCover V ξ ≫ (coverObj i V W).hom) ≫ overProj i W)) := by
    have h₁ : (coverObj i V W).hom ≫ overBase i W = pullback.fst W.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
    have h₂ : (coverObj i V W).hom ≫ overProj i W = pullback.snd W.hom (V.hom ≫ i) ≫ V.hom := pullback.lift_snd _ _ _
    refine hasSections_kummerCover_self hi he (ξ ≫ W.hom) hξ'
      (pullback.fst ξ.fromSpecStrictLocalization (pullback.fst W.hom (V.hom ≫ i)) ≫ W.hom.strictLocalizationMap ξ) _ ?_
      (strictCover V ξ ≫ pullback.snd W.hom (V.hom ≫ i) ≫ pullback.fst (globalKummerMap f I fun _ ↦ e) i) ?_
    · rw [Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Category.assoc, Category.assoc]
      refine (pullback.condition_assoc _).trans ?_
      refine congrArg (strictCover V ξ ≫ ·) ?_
      rw [← Category.assoc, h₂, Category.assoc]
      exact pullback.condition
    · have h₃ : pullback.snd W.hom (V.hom ≫ i) ≫ pullback.fst (globalKummerMap f I fun _ ↦ e) i ≫ globalKummerMap f I (fun _ ↦ e) =
          (coverObj i V W).hom ≫ overProj i W ≫ i := by
        rw [pullback.condition, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ i) h₂.symm
      refine (Category.assoc _ _ _).trans ((congrArg (strictCover V ξ ≫ ·) ((Category.assoc _ _ _).trans h₃)).trans ?_)
      rw [Category.assoc, Category.assoc]
  obtain ⟨W', a, ha, h⟩ := exists_hasSections_nbhd (i := i) (V := V) ξ (G := (Scheme.Etale.pullback (overProj i W)).obj V)
    ((hasSections_pullback_snd_iff V.hom (overProj i W) _).2 hsec)
  exact ⟨W', a, hξ ▸ ha, (hasSections_overCover_iff a).1 h⟩

include hf hI hTI hTe he0 in
/-- **Charts exist near the points of a stratum.** -/
theorem exists_stratumChart_kummer {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameOn p (⋃ j, X.zeroLocus {f j}) i A) (hN : HasFibresLE A N) {x : X} (hx : x ∈ T) :
    ∃ (W₀ : X.Etale) (w₀ : W₀.left), W₀.hom w₀ = x ∧ Nonempty (StratumChart i (kummerCover I hi he) A W₀) := by
  have hV := isFinite_kummerCover I hi he he0
  have hVs := surjective_kummerCover I hi he he0
  have hV₁ := quasiCompact_kummerCover I hi he he0
  have hV₂ := quasiSeparated_kummerCover I hi he he0
  let V := kummerCover I hi he
  obtain ⟨B, hB, ⟨φ⟩⟩ := hA.exists_etaleYoneda_iso
  let W := Scheme.Etale.top X
  have hW : Etale W.hom := W.prop
  let B' := (Scheme.Etale.pullback (overProj i W)).obj B
  have hB' : IsFinite B'.hom := inferInstanceAs (IsFinite (pullback.snd B.hom (overProj i W)))
  have hAW := hAt.of_weaklyEtale (isNormalCrossingsSupport_iUnion_zeroLocus hf) hA W.hom (overBase i W) (overProj i W) pullback.condition.symm
  obtain ⟨W₁, a₁, ⟨w₁, hw₁⟩, h₁⟩ := exists_hasSections_nbhd_kummerCover (W := W) hf hI hi he he0 hTI hTe (hA.etalePullback (overProj i W)) hAW
    (hN.etalePullback _) (G := B') ((Scheme.etalePullbackYonedaIso (overProj i W) B).symm ≪≫ (Scheme.etalePullback (overProj i W)).mapIso φ) x hx
  have hx₁ : W₁.hom w₁ = x := by
    have h₂ : a₁.left ≫ W.hom = W₁.hom := MorphismProperty.Over.w a₁
    rw [← h₂]
    exact hw₁
  obtain ⟨W₂, a₂, ⟨w₂, hw₂⟩, h₂⟩ := exists_hasSections_nbhd_kummerCover_self (W := W₁) (T := T) hi he he0 hTI w₁ (hx₁.symm ▸ hx)
  have hx₂ : W₂.hom w₂ = x := by
    have h₃ : a₂.left ≫ W₁.hom = W₂.hom := MorphismProperty.Over.w a₂
    rw [← h₃]
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg W₁.hom hw₂).trans hx₁)
  have hB₂ : HasSections (pullback.snd B.hom ((overCover i V).obj W₂).hom) :=
    ((hasSections_overCover_iff a₁).1 h₁).pullback_snd_of_comp ((overCover i V).map a₂).left (MorphismProperty.Over.w _)
  obtain ⟨W₀, a, ⟨w₀, hw₀⟩, hC⟩ := ((isConnectedAlong_kummerCover hf hI hi he he0).mono hTI).exists_stratumChart φ w₂ (hx₂.symm ▸ hx) hB₂ h₂
  refine ⟨W₀, w₀, ?_, hC⟩
  have h₃ : a.left ≫ W₂.hom = W₀.hom := MorphismProperty.Over.w a
  rw [← h₃]
  exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg W₂.hom hw₀).trans hx₂)

include hf hI hTI hTe he0 in
/-- A tame torsor has a section over `V ×_X W'`, for a neighbourhood `W'` of a point over `T`. -/
theorem exists_section_of_isTameOn {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
    (hA : IsLocallyConstantConstructible (groupSheaf hF)) (hN : HasFibresLE (groupSheaf hF) N) (P : R1Torsor i F W)
    (hP : IsTameOn (W.hom ≫ p) (W.hom ⁻¹' ⋃ j, X.zeroLocus {f j}) (overBase i W) P.toSheaf) (w : W.left) (hw : W.hom w ∈ T) :
    ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      ∀ Q : R1Torsor i F W', IsRestriction a P Q → Nonempty (Q.obj.obj (op (coverObj i (kummerCover I hi he) W'))) := by
  have hVq := quasiCompact_kummerCover I hi he he0
  let V := kummerCover I hi he
  let e₀ := overProj i W
  have hFW : groupSheaf (isSheaf_restrictGroup hF e₀) = (Scheme.etaleRestrict e₀).obj (groupSheaf hF) := rfl
  have hA' : IsLocallyConstantConstructible (groupSheaf (isSheaf_restrictGroup hF e₀)) :=
    (hA.etalePullback e₀).of_iso ((Scheme.etalePullbackIsoRestrict e₀).app _)
  have hPlc : IsLocallyConstantConstructible P.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor (isSheaf_restrictGroup hF e₀) hA' P
  have hPN : HasFibresLE P.toSheaf N := hasFibresLE_torsor (isSheaf_restrictGroup hF e₀) (hN.etaleRestrict e₀) P
  obtain ⟨G, hG, ⟨φ⟩⟩ := hPlc.exists_etaleYoneda_iso
  obtain ⟨W', a, ⟨w', hw'⟩, hsec⟩ := exists_hasSections_nbhd_kummerCover hf hI hi he he0 hTI hTe hPlc hP hPN φ w hw
  refine ⟨W', a, ⟨w', hw'⟩, fun Q hQ ↦ ?_⟩
  obtain ⟨Θ, -⟩ := hQ
  let k : ((overCover i V).obj W').left ⟶ overEtale i W := ((overCover i V).map a).left ≫ (coverObj i V W).hom
  have hk : k = (coverObj i V W').hom ≫ overMap i a := overCover_map_left i V a
  have hke : Etale k := by
    have h₁ : Etale ((overCover i V).map a).left := etale_left _
    have h₂ : Etale (coverObj i V W).hom := (coverObj i V W).prop
    exact inferInstanceAs (Etale (((overCover i V).map a).left ≫ (coverObj i V W).hom))
  -- a point of `G` over `V ×_X W'`
  have hT' : W'.hom w' ∈ T := by
    have h₁ : a.left ≫ W.hom = W'.hom := MorphismProperty.Over.w a
    rw [← h₁]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W.hom hw') ▸ hw
  obtain ⟨v⟩ := ((isConnectedAlong_kummerCover hf hI hi he he0).mono hTI).nonempty (W := W') w' hT'
  obtain ⟨Y, g, y, ⟨s⟩, hy⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top (overEtale i W))) (k v)
  have hYg : g.left = Y.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w g)
  let s' : Y ⟶ G := φ.inv.hom.app (op Y) s
  have hs' : G.hom (s'.left y) = k v := by
    have h₁ : s'.left ≫ G.hom = Y.hom := MorphismProperty.Over.w s'
    refine (Scheme.Hom.comp_apply s'.left G.hom y).symm.trans ?_
    exact (congr($(h₁.trans hYg.symm) y)).trans hy
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := G.hom) (g := k) (s'.left y) v hs'
  obtain ⟨t, ht₀, -⟩ := hsec z
  have ht : t ≫ pullback.snd G.hom k = 𝟙 _ := ht₀
  let K : (overEtale i W).Etale := Scheme.Etale.mk k
  let τ : K ⟶ G := MorphismProperty.Over.homMk (t ≫ pullback.fst G.hom k) (by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition, reassoc_of% ht]
    rfl)
  exact ⟨Θ.app (W := K) (V := coverObj i V W') (𝟙 _) ((Category.id_comp _).trans hk) (φ.hom.hom.app (op K) τ)⟩

end Charts

end SGA.SGA1.ExposeXIII
