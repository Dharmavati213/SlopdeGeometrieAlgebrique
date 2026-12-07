/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1
import SGA.SGA1.ExposeXIII.SpecializationTorsorsSurjective
import SGA.SGA1.ExposeXIII.TorsorSpreadMap

/-!
# SGA 1, Exposé XIII, 1.14 and 1.16 for the sheaf `R¹f_* F`

Let `f : X ⟶ S` be quasi-compact, quasi-separated and universally locally `1`-aspherical for a set `L` of primes. Let `F` be a locally constant
sheaf of `L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 1`.

* `isConstantAlongSpecializations_R1`: the specialization maps of `R¹f_* F` are bijective (XIII 1.14).
* `isLocallyConstantFiniteSheaf_R1`: if `R¹f_* F` is constructible, it is locally constant (XIII 1.16).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

section Compose

variable {T T' : Scheme.{u}} {q : T ⟶ X} {m : T' ⟶ T} {FT : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {FT' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {Φ : SectionMap q (F ⋙ forget GrpCat) (FT ⋙ forget GrpCat)} {Φm : SectionMap m (FT ⋙ forget GrpCat) (FT' ⋙ forget GrpCat)}

/-- An inverse image of an inverse image is an inverse image. -/
lemma IsInverseTorsor.comp {U : S.Etale} {n : T ⟶ overEtale f U} {hn : n ≫ overProj f U = q} {P : R1Torsor f F U}
    {R : Torsor T.smallEtaleTopology FT} {R' : Torsor T'.smallEtaleTopology FT'} (h₁ : IsInverseTorsor Φ n hn P R)
    (h₂ : Φm.IsTorsorInverseImage R R') {t : T' ⟶ overEtale f U} (ht : m ≫ n = t) (ht' : t ≫ overProj f U = m ≫ q) :
    IsInverseTorsor (Φ.comp Φm (m ≫ q) rfl) t ht' P R' := by
  refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (overProj f U)) (ht := ht) (fun W N j hj g ↦ ?_) h₁ h₂
  have hj₀ : j ≫ W.hom ≫ overProj f U = N.hom ≫ m ≫ q := by rw [reassoc_of% hj, ht']
  have hk₀ : pullback.fst W.hom n ≫ W.hom ≫ overProj f U = pullback.snd W.hom n ≫ q := by rw [pullback.condition_assoc, hn]
  have hl : j ≫ W.hom = (N.hom ≫ m) ≫ n := by rw [hj, Category.assoc, ht]
  exact (Φ.comp_app Φm (m ≫ q) rfl (W := (Scheme.Etale.map (overProj f U)).obj W) (V := (Scheme.Etale.pullback n).obj W) (N := N)
    (pullback.fst W.hom n) hk₀ (pullback.lift j (N.hom ≫ m) hl) (pullback.lift_snd _ _ _) j hj₀ (pullback.lift_fst _ _ _) g).symm

end Compose

section Injective

/-- The map from the strict localization at a geometric point of `N`, for `N` étale over `S`. -/
lemma inv_strictLocalizationMap_comp {N : S.Etale} [Etale N.hom] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ N.left)
    (k : Spec (ξ ≫ N.hom).strictLocalization ⟶ N.left) (hk : k ≫ N.hom = (ξ ≫ N.hom).fromSpecStrictLocalization)
    (hk' : (ξ ≫ N.hom).toSpecStrictLocalization ≫ k = ξ) : inv (N.hom.strictLocalizationMap ξ) ≫ ξ.fromSpecStrictLocalization = k := by
  let σ := N.hom.strictLocalizationMap ξ
  have hσ : σ ≫ (ξ ≫ N.hom).fromSpecStrictLocalization = ξ.fromSpecStrictLocalization ≫ N.hom :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ N.hom
  have hσ' : ξ.toSpecStrictLocalization ≫ σ = (ξ ≫ N.hom).toSpecStrictLocalization := Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap ξ N.hom
  have hc : inv σ ≫ ξ.fromSpecStrictLocalization ≫ N.hom = (ξ ≫ N.hom).fromSpecStrictLocalization := by
    rw [← hσ, IsIso.inv_hom_id_assoc]
  refine Scheme.eq_of_etale_of_closedPoint_eq N.hom (by rw [Category.assoc, hc, hk]) (ξ ≫ N.hom).strictLocalizationToField ?_
  have h₁ : Spec.map (ξ ≫ N.hom).strictLocalizationToField = (ξ ≫ N.hom).toSpecStrictLocalization := rfl
  rw [h₁, hk', ← hσ', Category.assoc, IsIso.hom_inv_id_assoc]
  exact ξ.toSpecStrictLocalization_fromSpecStrictLocalization

variable {L : Set ℕ} (hL : IsLocallyConstantLGroup L F) (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF)
  (hf : f.IsUniversallyLocallyZeroAcyclic)

include hL hcp hf in
/-- Two torsors with the same class near a point `t` of the strict localization at `s` are isomorphic near `s`. -/
theorem isLocallyIsoOverAt_of_specialization {N : S.Etale} (P Q : R1Torsor f F N) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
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
  obtain ⟨W', w', _, z', hz', hφ'⟩ := exists_iso_of_specialization hF (hL.isLocallyConstantFiniteSheaf hF) hcp hf (isPullback_over f N) P Q ξ
    (t ≫ inv (N.hom.strictLocalizationMap ξ)) w z (by rw [hz, Category.assoc, hk']) φ
  refine ⟨W', w', inferInstance, ⟨z' (closedPoint Ω), ?_⟩, hφ'⟩
  rw [← Scheme.Hom.comp_apply, hz']
  exact congr($hξ (closedPoint Ω))

end Injective

section Surjective

include hF in
/-- Two torsors with isomorphic inverse images at a geometric point are isomorphic near this point, if `(F, f)` is cohomologically proper in
dimension `≤ 0`. -/
theorem isLocallyIsoOverAt_of_isInverseTorsor (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF) {N : S.Etale} {P Q : R1Torsor f F N}
    {K : Type u} [Field K] (τ : Spec (.of K) ⟶ S) (z : Spec (.of K) ⟶ N.left) (hz : z ≫ N.hom = τ) {XK : Scheme.{u}} {q : XK ⟶ X}
    {fK : XK ⟶ Spec (.of K)} (hK : IsPullback q fK f τ) {FK : XK.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hFK : Presieve.IsSheaf XK.smallEtaleTopology (FK ⋙ forget GrpCat)) {Φ : SectionMap q (F ⋙ forget GrpCat) (FK ⋙ forget GrpCat)}
    (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) {n : XK ⟶ overEtale f N} {hn : n ≫ overProj f N = q} (hn' : n ≫ overBase f N = fK ≫ z)
    {R : Torsor XK.smallEtaleTopology FK} (hP : IsInverseTorsor Φ n hn P R) (hQ : IsInverseTorsor Φ n hn Q R) :
    IsLocallyIsoOverAt (overBase f N) P Q (z (closedPoint K)) := by
  have hN : Etale N.hom := N.prop
  have hG := isSheaf_restrictGroup hF (overProj f N)
  -- the base change of `N` to `Spec K`, and its point
  let g₁ : pullback N.hom τ ⟶ N.left := pullback.fst N.hom τ
  let eY' : pullback N.hom τ ⟶ Spec (.of K) := pullback.snd N.hom τ
  let ζ : Spec (.of K) ⟶ pullback N.hom τ := pullback.lift z (𝟙 _) (by rw [hz, Category.id_comp])
  have hζ₁ : ζ ≫ g₁ = z := pullback.lift_fst _ _ _
  have hζ₂ : ζ ≫ eY' = 𝟙 _ := pullback.lift_snd _ _ _
  have hζe : Etale ζ := by
    have h₁ : Etale (ζ ≫ eY') := by rw [hζ₂]; infer_instance
    exact Etale.of_comp ζ eY'
  let h₁ := pullback.fst (overBase f N) g₁
  let f'₁ := pullback.snd (overBase f N) g₁
  have key := hcp.2 τ (𝟙 _) τ (IsPullback.of_vert_isIso ⟨by simp⟩) N.hom (overProj f N) (overBase f N) (isPullback_over f N) eY' g₁
    (IsPullback.of_hasPullback N.hom τ) h₁ f'₁ (IsPullback.of_hasPullback (overBase f N) g₁) P Q (ζ (closedPoint K))
  have hpt : g₁ (ζ (closedPoint K)) = z (closedPoint K) := by rw [← Scheme.Hom.comp_apply, hζ₁]
  rw [← hpt]
  refine key ⟨_, ζ, inferInstance, ⟨closedPoint K, rfl⟩, ?_⟩
  -- the scheme over the point, and its map to `XK`
  let ρ := pullback.fst f'₁ ζ
  have hρ : ρ ≫ f'₁ = pullback.snd f'₁ ζ ≫ ζ := pullback.condition
  have hfac : ((ρ ≫ h₁) ≫ overProj f N) ≫ f = pullback.snd f'₁ ζ ≫ τ := by
    have e₁ : h₁ ≫ overBase f N = f'₁ ≫ g₁ := pullback.condition
    have e₂ := (isPullback_over f N).w
    rw [Category.assoc, Category.assoc, e₂, reassoc_of% e₁, reassoc_of% hρ, reassoc_of% hζ₁, hz]
  let κ : pullback f'₁ ζ ⟶ XK := hK.lift ((ρ ≫ h₁) ≫ overProj f N) (pullback.snd f'₁ ζ) hfac
  have hκ₁ : κ ≫ q = (ρ ≫ h₁) ≫ overProj f N := hK.lift_fst _ _ _
  have hκ₂ : κ ≫ fK = pullback.snd f'₁ ζ := hK.lift_snd _ _ _
  have hκn : κ ≫ n = ρ ≫ h₁ := by
    have e₁ : h₁ ≫ overBase f N = f'₁ ≫ g₁ := pullback.condition
    apply (isPullback_over f N).hom_ext
    · rw [Category.assoc, hn, hκ₁]
    · rw [Category.assoc, hn', reassoc_of% hκ₂, Category.assoc, e₁, reassoc_of% hρ, hζ₁]
  -- the groups
  let GZ := restrictGroup (Scheme.etalePullbackGroup h₁ hG) ρ
  have hGZ : Presieve.IsSheaf _ (GZ ⋙ forget GrpCat) := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h₁ hG) ρ
  let Ψ : SectionMap (ρ ≫ h₁) (restrictGroup F (overProj f N) ⋙ forget GrpCat) (GZ ⋙ forget GrpCat) :=
    (SectionMap.unitGroup h₁ hG).restrictTarget ρ (ρ ≫ h₁) rfl
  have HΨ : Ψ.IsInverseImage := (SectionMap.isInverseImage_unitGroup (m := h₁) hG).restrictTarget ρ (ρ ≫ h₁) rfl
  have hΨ : SectionMap.IsGroupMap (G' := GZ) Ψ := (SectionMap.isGroupMap_unitGroup (m := h₁) hG).restrictTarget ρ (ρ ≫ h₁) rfl
  have Hn : (Φ.restrictSource (overProj f N) n hn).IsInverseImage := HΦ.restrictSource (overProj f N) n hn
  have hΦn : SectionMap.IsGroupMap (G := restrictGroup F (overProj f N)) (Φ.restrictSource (overProj f N) n hn) :=
    hΦ.restrictSource (overProj f N) n hn
  obtain ⟨Φκ, HΦκ, hΦκ, hcomp⟩ := exists_sectionMap_comp_eq (G := restrictGroup F (overProj f N)) hG hFK hGZ Hn hΦn (ρ ≫ h₁) hκn HΨ hΨ
  -- the inverse images
  obtain ⟨RZ, ΘZ, hΘZ⟩ := SectionMap.exists_torsor hFK hGZ HΦκ hΦκ R
  have hRZ {P₀ : R1Torsor f F N} (h₀ : IsInverseTorsor Φ n hn P₀ R) :
      SectionMap.IsTorsorInverseImage (G := restrictGroup F (overProj f N)) (G' := GZ) Ψ P₀ RZ :=
    SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (overProj f N)) (ht := hκn) hcomp h₀ ⟨ΘZ, hΘZ⟩
  have hres (P₀ : R1Torsor f F N) : SectionMap.IsTorsorInverseImage (G := restrictGroup F (overProj f N)) (G' := GZ) Ψ P₀
      (etaleRestrictTorsor ρ (etalePullbackTorsor h₁ hG P₀)) :=
    ⟨(SectionMap.unitTorsor hG P₀).restrictTarget ρ (ρ ≫ h₁) rfl, (SectionMap.isEquivariant_unitTorsor (m := h₁) hG P₀).restrictTarget ρ _ rfl⟩
  obtain ⟨i⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso HΨ hΨ (hres P) (hRZ hP)
  obtain ⟨i'⟩ := SectionMap.IsTorsorInverseImage.nonempty_iso HΨ hΨ (hres Q) (hRZ hQ)
  exact ⟨i ≪≫ i'.symm⟩

end Surjective

section Main

variable {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}

/-- A map from the strict localization to an étale scheme lifts along an étale map, if its image of the geometric point lifts. -/
lemma exists_lift_strictLocalization {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {U V : S.Etale} (a : V ⟶ U)
    (k : Spec s.strictLocalization ⟶ U.left) (h : (s.toSpecStrictLocalization ≫ k) (closedPoint Ω) ∈ Set.range a.left) :
    ∃ k' : Spec s.strictLocalization ⟶ V.left, k' ≫ a.left = k := by
  have ha := Scheme.etale_etaleHom_left a
  obtain ⟨v, hv⟩ := h
  obtain ⟨z, hz, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a.left (s.toSpecStrictLocalization ≫ k) v
    (hv.trans (congrArg _ (Subsingleton.elim _ _)))
  obtain ⟨k', hk', -⟩ := Scheme.exists_lift_of_isStrictlyHenselian s.strictLocalizationToField k a.left z hz
  exact ⟨k', hk'⟩

include hF in
/-- A section over the strict localization of the sheaf `R¹f_* F` is the class of a torsor over an étale neighbourhood. -/
lemma IsDirectImageR1.exists_class (hA : IsDirectImageR1 f F A c) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (b : ((etalePullback s.fromSpecStrictLocalization).obj A).obj.obj (op (Scheme.Etale.top (Spec s.strictLocalization)))) :
    ∃ (V : S.Etale) (k : Spec s.strictLocalization ⟶ V.left) (hk : k ≫ V.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫
      s.fromSpecStrictLocalization) (P : R1Torsor f F V), (sheafUnitMap s.fromSpecStrictLocalization A).app (W := V)
        (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c V P) = b := by
  obtain ⟨l, y, hy⟩ := exists_nbhd_app_eq s b
  let k := s.etaleNbhdHom l.nbhd l.point
  obtain ⟨V, a, P, hr, hP⟩ := hA.exists_local l.nbhd y ((s.toSpecStrictLocalization ≫ k) (closedPoint Ω))
  obtain ⟨k', hk'⟩ := exists_lift_strictLocalization s a k hr
  have hkV : k' ≫ V.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫ s.fromSpecStrictLocalization := by
    have h₁ : a.left ≫ l.nbhd.hom = V.hom := MorphismProperty.Over.w a
    rw [← h₁, reassoc_of% hk']
    exact (s.etaleNbhdHom_comp_hom _ _).trans (Category.id_comp _).symm
  refine ⟨V, k', hkV, P, ?_⟩
  rw [← hP, ← hy]
  exact (sheafUnitMap s.fromSpecStrictLocalization A).app_map (W := l.nbhd) (W' := V) (V := Scheme.Etale.top (Spec s.strictLocalization)) k' hkV a k
    ((s.etaleNbhdHom_comp_hom _ _).trans (Category.id_comp _).symm) hk' y

include hF in
/-- Torsors with the same class near the image of a point are isomorphic near this image. -/
lemma IsDirectImageR1.isLocallyIsoOverAt_of_map_eq (hA : IsDirectImageR1 f F A c) {N W : S.Etale} (b : W ⟶ N) {Q Q' : R1Torsor f F N}
    (hb : A.obj.map b.op (c N Q) = A.obj.map b.op (c N Q')) (w : W.left) : IsLocallyIsoOverAt (overBase f N) Q Q' (b.left w) := by
  obtain ⟨R, hR⟩ := exists_isRestriction hF b Q
  obtain ⟨R', hR'⟩ := exists_isRestriction hF b Q'
  rw [hA.map_eq b Q R hR, hA.map_eq b Q' R' hR'] at hb
  obtain ⟨V₀, v, _, ⟨v₀, hv₀⟩, ⟨φ⟩⟩ := hA.eq_local W R R' hb w
  obtain ⟨R₁, hR₁⟩ := exists_isRestriction hF (etaleOverHom W v) R
  obtain ⟨R₁', hR₁'⟩ := exists_isRestriction hF (etaleOverHom W v) R'
  obtain ⟨ψ⟩ := hR₁.nonempty_iso_of_etaleRestrictTorsor hR₁' φ
  let v' : V₀ ⟶ N.left := v ≫ b.left
  have hbe := Scheme.etale_etaleHom_left b
  have hv' : Etale v' := inferInstance
  let j : etaleOver N v' ⟶ etaleOver W v := MorphismProperty.Over.homMk (𝟙 _) (by
    have h₁ : b.left ≫ N.hom = W.hom := MorphismProperty.Over.w b
    change 𝟙 _ ≫ v ≫ W.hom = (v ≫ b.left) ≫ N.hom
    rw [Category.id_comp, Category.assoc, h₁])
  have hj : j ≫ etaleOverHom W v ≫ b = etaleOverHom N v' := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  obtain ⟨T₁, hT₁⟩ := exists_isRestriction hF j R₁
  obtain ⟨T₁', hT₁'⟩ := exists_isRestriction hF j R₁'
  have h₁ : IsRestriction (etaleOverHom N v') Q T₁ := hj ▸ (hR.comp hR₁).comp hT₁
  have h₂ : IsRestriction (etaleOverHom N v') Q' T₁' := hj ▸ (hR'.comp hR₁').comp hT₁'
  obtain ⟨i⟩ : Nonempty (T₁ ≅ T₁') := (hT₁.of_iso ψ (Iso.refl _)).nonempty_iso (isInverseImage_idOn _) (isGroupMap_idOn _) hT₁'
  refine ⟨V₀, v', hv', ⟨v₀, ?_⟩, h₁.nonempty_etaleRestrictTorsor_iso hF h₂ i⟩
  exact (Scheme.Hom.comp_apply v b.left v₀).trans (congrArg b.left hv₀)

include hF in
/-- Two sections over the strict localization are the classes of two torsors over one étale neighbourhood. -/
lemma IsDirectImageR1.exists_common_class (hA : IsDirectImageR1 f F A c) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (b b' : ((etalePullback s.fromSpecStrictLocalization).obj A).obj.obj (op (Scheme.Etale.top (Spec s.strictLocalization)))) :
    ∃ (N : S.Etale) (k : Spec s.strictLocalization ⟶ N.left) (hk : k ≫ N.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫
      s.fromSpecStrictLocalization) (Q Q' : R1Torsor f F N),
        (sheafUnitMap s.fromSpecStrictLocalization A).app (W := N) (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c N Q) = b ∧
        (sheafUnitMap s.fromSpecStrictLocalization A).app (W := N) (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c N Q') = b' := by
  obtain ⟨V, k, hk, P, hP⟩ := hA.exists_class (hF := hF) s b
  obtain ⟨V', k', hk', P', hP'⟩ := hA.exists_class (hF := hF) s b'
  let N := Scheme.Etale.fibreProd V V'
  let a₁ : N ⟶ V := Scheme.Etale.fibreFst V V'
  let a₂ : N ⟶ V' := Scheme.Etale.fibreSnd V V'
  let kN : Spec s.strictLocalization ⟶ N.left := pullback.lift k k' (hk.trans hk'.symm)
  have hkN₁ : kN ≫ a₁.left = k := pullback.lift_fst _ _ _
  have hkN₂ : kN ≫ a₂.left = k' := pullback.lift_snd _ _ _
  have hkN : kN ≫ N.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫ s.fromSpecStrictLocalization := by
    have h₁ : a₁.left ≫ V.hom = N.hom := MorphismProperty.Over.w a₁
    rw [← h₁, reassoc_of% hkN₁, hk]
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF a₁ P
  obtain ⟨Q', hQ'⟩ := exists_isRestriction hF a₂ P'
  refine ⟨N, kN, hkN, Q, Q', ?_, ?_⟩
  · rw [← hA.map_eq a₁ P Q hQ, ← hP]
    exact (sheafUnitMap s.fromSpecStrictLocalization A).app_map (W := V) (W' := N) (V := Scheme.Etale.top (Spec s.strictLocalization)) kN hkN a₁ k
      hk hkN₁ _
  · rw [← hA.map_eq a₂ P' Q' hQ', ← hP']
    exact (sheafUnitMap s.fromSpecStrictLocalization A).app_map (W := V') (W' := N) (V := Scheme.Etale.top (Spec s.strictLocalization)) kN hkN a₂ k'
      hk' hkN₂ _

include hF in
/-- Torsors which are isomorphic near the closed point have the same class on the strict localization. -/
lemma IsDirectImageR1.app_class_eq (hA : IsDirectImageR1 f F A c) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {N : S.Etale}
    (k : Spec s.strictLocalization ⟶ N.left) (hk : k ≫ N.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫
      s.fromSpecStrictLocalization) {Q Q' : R1Torsor f F N}
    (h : IsLocallyIsoOverAt (overBase f N) Q Q' ((s.toSpecStrictLocalization ≫ k) (closedPoint Ω))) :
    (sheafUnitMap s.fromSpecStrictLocalization A).app (W := N) (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c N Q) =
      (sheafUnitMap s.fromSpecStrictLocalization A).app (W := N) (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c N Q') := by
  obtain ⟨M, a, hr, ha⟩ := hA.exists_map_eq (hF := hF) h
  obtain ⟨kM, hkM⟩ := exists_lift_strictLocalization s a k hr
  have hkM' : kM ≫ M.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫ s.fromSpecStrictLocalization := by
    have h₁ : a.left ≫ N.hom = M.hom := MorphismProperty.Over.w a
    rw [← h₁, reassoc_of% hkM, hk]
  have e₃ (x : A.obj.obj (op N)) := (sheafUnitMap s.fromSpecStrictLocalization A).app_map (W := N) (W' := M)
    (V := Scheme.Etale.top (Spec s.strictLocalization)) kM hkM' a k hk hkM x
  rw [← e₃, ← e₃, ha]

section Value

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec s.strictLocalization)

variable (A) in
/-- The value at the point `t` of a section of `A` over an étale scheme. -/
noncomputable def valueAt {W : S.Etale} (z : Spec (.of K) ⟶ W.left) (hz : z ≫ W.hom = t ≫ s.fromSpecStrictLocalization)
    (x : A.obj.obj (op W)) :
    ((etalePullback t).obj ((etalePullback s.fromSpecStrictLocalization).obj A)).obj.obj (op (Scheme.Etale.top (Spec (.of K)))) :=
  ((sheafUnitMap s.fromSpecStrictLocalization A).comp (sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A))
    (t ≫ s.fromSpecStrictLocalization) rfl).app (W := W) (V := Scheme.Etale.top (Spec (.of K))) z (hz.trans (Category.id_comp _).symm) x

lemma valueAt_map {W W' : S.Etale} (a : W' ⟶ W) (z' : Spec (.of K) ⟶ W'.left) (hz' : z' ≫ W'.hom = t ≫ s.fromSpecStrictLocalization)
    (z : Spec (.of K) ⟶ W.left) (hz : z ≫ W.hom = t ≫ s.fromSpecStrictLocalization) (h : z' ≫ a.left = z) (x : A.obj.obj (op W)) :
    valueAt A s t z' hz' (A.obj.map a.op x) = valueAt A s t z hz x :=
  ((sheafUnitMap s.fromSpecStrictLocalization A).comp (sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A))
    (t ≫ s.fromSpecStrictLocalization) rfl).app_map (W := W) (W' := W') (V := Scheme.Etale.top (Spec (.of K))) z' _ a z _ h x

lemma app_unit_eq_valueAt {W : S.Etale} (k : Spec s.strictLocalization ⟶ W.left)
    (hk : k ≫ W.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫ s.fromSpecStrictLocalization)
    (htt : t ≫ (Scheme.Etale.top (Spec s.strictLocalization)).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t)
    (hz : (t ≫ k) ≫ W.hom = t ≫ s.fromSpecStrictLocalization) (x : A.obj.obj (op W)) :
    (sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A)).app (W := Scheme.Etale.top (Spec s.strictLocalization))
      (V := Scheme.Etale.top (Spec (.of K))) t htt ((sheafUnitMap s.fromSpecStrictLocalization A).app (W := W)
        (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk x) = valueAt A s t (t ≫ k) hz x :=
  ((sheafUnitMap s.fromSpecStrictLocalization A).comp_app (sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A))
    (t ≫ s.fromSpecStrictLocalization) rfl (W := W) (V := Scheme.Etale.top (Spec s.strictLocalization)) (N := Scheme.Etale.top (Spec (.of K)))
    k hk t htt (t ≫ k) (hz.trans (Category.id_comp _).symm) rfl x).symm

/-- Sections with the same value at `t` agree near the image of `t`. -/
lemma exists_map_eq_of_valueAt_eq {W : S.Etale} {z : Spec (.of K) ⟶ W.left} {hz : z ≫ W.hom = t ≫ s.fromSpecStrictLocalization}
    {x y : A.obj.obj (op W)} (h : valueAt A s t z hz x = valueAt A s t z hz y) :
    ∃ (W' : S.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = z (closedPoint K) ∧ A.obj.map b.op x = A.obj.map b.op y :=
  ((isInverseImage_sheafUnitMap s.fromSpecStrictLocalization A).comp
    (isInverseImage_sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A)) (t ≫ s.fromSpecStrictLocalization) rfl).eq_local W x y
      (Scheme.Etale.top (Spec (.of K))) z _ h (closedPoint K)

/-- Every element is the value of a section over an étale scheme. -/
lemma exists_valueAt_eq [IsSepClosed K]
    (y : ((etalePullback t).obj ((etalePullback s.fromSpecStrictLocalization).obj A)).obj.obj (op (Scheme.Etale.top (Spec (.of K))))) :
    ∃ (W : S.Etale) (z : Spec (.of K) ⟶ W.left) (hz : z ≫ W.hom = t ≫ s.fromSpecStrictLocalization) (x : A.obj.obj (op W)),
      valueAt A s t z hz x = y := by
  let Υ := (sheafUnitMap s.fromSpecStrictLocalization A).comp (sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A))
    (t ≫ s.fromSpecStrictLocalization) rfl
  obtain ⟨V, a, W, k, hk, x, ⟨v, -⟩, hx⟩ := ((isInverseImage_sheafUnitMap s.fromSpecStrictLocalization A).comp
    (isInverseImage_sheafUnitMap t ((etalePullback s.fromSpecStrictLocalization).obj A)) (t ≫ s.fromSpecStrictLocalization) rfl).exists_local
      (Scheme.Etale.top (Spec (.of K))) y (closedPoint K)
  have hV : Etale V.hom := V.prop
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom (𝟙 (Spec (.of K))) v (Subsingleton.elim (α := ↥(Spec (.of K))) _ _)
  let r : Scheme.Etale.top (Spec (.of K)) ⟶ V := MorphismProperty.Over.homMk σ hσ
  have hr : r ≫ a = 𝟙 _ := (Scheme.Etale.isTerminalTop _).hom_ext _ _
  have hz : (σ ≫ k) ≫ W.hom = t ≫ s.fromSpecStrictLocalization := by rw [Category.assoc, hk, reassoc_of% hσ]
  refine ⟨W, σ ≫ k, hz, x, ?_⟩
  have h₁ := Υ.map_app (W := W) (V := V) (V' := Scheme.Etale.top (Spec (.of K))) k hk r (σ ≫ k) (hz.trans (Category.id_comp _).symm) rfl x
  let D := ((etalePullback t).obj ((etalePullback s.fromSpecStrictLocalization).obj A)).obj
  have h₂ : D.map r.op (D.map a.op y) = y := by
    rw [← Functor.map_comp_apply, ← op_comp, hr, op_id, Functor.map_id_apply]
  exact h₁.symm.trans ((congrArg (D.map r.op) hx.symm).trans h₂)

end Value

/-- **XIII 1.14, the specialization maps of `R¹f_* F` are injective**: let `f : X ⟶ S` be universally locally `0`-acyclic and `F` a locally constant
sheaf of `L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 0`. -/
theorem injective_specialization_R1 {L : Set ℕ} (hL : IsLocallyConstantLGroup L F) (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF)
    (hf : f.IsUniversallyLocallyZeroAcyclic) (hA : IsDirectImageR1 f F A c) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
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
  exact hA.app_class_eq (hF := hF) s k hk (isLocallyIsoOverAt_of_specialization hL hcp hf Q Q' s k hk' t hloc)

/-- **XIII 1.14, the specialization maps of `R¹f_* F` are surjective**: let `f : X ⟶ S` be quasi-compact, quasi-separated and universally locally
`1`-aspherical for a set `L` of primes, and `F` a locally constant sheaf of `L`-groups on `X`, such that `(F, f)` is cohomologically proper in
dimension `≤ 1`. -/
theorem surjective_specialization_R1 [QuasiCompact f] [QuasiSeparated f] {L : Set ℕ} (hL : IsLocallyConstantLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsUniversallyLocallyOneAspherical L f) (hA : IsDirectImageR1 f F A c)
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
  obtain ⟨PA, Θ, hΘ⟩ := exists_torsor_specialization hsqA hsqK hFA hFK HΦA hΦA HΦK hΦK hL hcp.2 hf R
  obtain ⟨l, Pl, ⟨Θl⟩⟩ := exists_torsor_of_strictLocalization f s hF hFA (HΦA.isInverseImageMap_hom hΦA) PA
  let π : pullback σ f ⟶ overEtale f l.nbhd := (s.affineEtaleNbhdPullbackCone f).π.app l
  have hπ : π ≫ overProj f l.nbhd = gA := Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd f s l
  have hPl : IsInverseTorsor (SectionMap.unitGroup gA hF) π hπ Pl PA := ⟨Θl.sectionMap hΦA, Θl.isEquivariant_sectionMap hΦA⟩
  have hmπ : (m ≫ π) ≫ overProj f l.nbhd = m ≫ gA := by rw [Category.assoc, hπ]
  have hPR := hPl.comp ⟨Θ, hΘ⟩ (t := m ≫ π) rfl hmπ
  let k := s.etaleNbhdHom l.nbhd l.point
  have hk : k ≫ l.nbhd.hom = (Scheme.Etale.top (Spec s.strictLocalization)).hom ≫ s.fromSpecStrictLocalization :=
    (s.etaleNbhdHom_comp_hom _ _).trans (Category.id_comp _).symm
  have hk' : k ≫ l.nbhd.hom = s.fromSpecStrictLocalization := s.etaleNbhdHom_comp_hom _ _
  have hkz : (t ≫ k) ≫ l.nbhd.hom = t ≫ s.fromSpecStrictLocalization := by rw [Category.assoc, hk']
  refine ⟨(sheafUnitMap s.fromSpecStrictLocalization A).app (W := l.nbhd) (V := Scheme.Etale.top (Spec s.strictLocalization)) k hk (c l.nbhd Pl),
    ?_⟩
  rw [app_unit_eq_valueAt (A := A) s t k hk htt hkz, hx]
  -- the two torsors on a common neighbourhood of the image of `t`
  let N := Scheme.Etale.fibreProd W₁ l.nbhd
  let b₁ : N ⟶ W₁ := Scheme.Etale.fibreFst W₁ l.nbhd
  let b₂ : N ⟶ l.nbhd := Scheme.Etale.fibreSnd W₁ l.nbhd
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
  have e₂ : valueAt A s t (t ≫ k) hkz (c l.nbhd Pl) = valueAt A s t zN hzN (c N Q') := by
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
  have hπb : π ≫ overBase f l.nbhd = fA ≫ k := (s.isPullback_affineEtaleNbhdPullbackCone f l).w
  have hnb₂ : n ≫ overMap f b₂ = m ≫ π := by
    apply (isPullback_over f l.nbhd).hom_ext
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

/-- **XIII 1.14, for the sheaf `R¹f_* F`**: let `f : X ⟶ S` be quasi-compact, quasi-separated and universally locally `1`-aspherical for a set `L`
of primes, and `F` a locally constant sheaf of `L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 1`. Then the
specialization maps of `R¹f_* F` are bijective.

Differences from SGA: `F` has finite values (SGA: ind-`L`-groups), `f` is locally `1`-aspherical after every change of base (SGA: locally
`1`-aspherical), and `f` is quasi-compact and quasi-separated (SGA does not say so, but it computes the stalks of `R¹f_* F`). -/
theorem isConstantAlongSpecializations_R1 [QuasiCompact f] [QuasiSeparated f] {L : Set ℕ} (hL : IsLocallyConstantLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsUniversallyLocallyOneAspherical L f) (hA : IsDirectImageR1 f F A c) :
    IsConstantAlongSpecializations A := by
  intro Ω _ _ s K _ _ t
  have htt : t ≫ (Scheme.Etale.top (Spec s.strictLocalization)).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  exact (SectionMap.bijective_app_top_iff (isInverseImage_sheafUnitMap t _) htt).1
    ⟨injective_specialization_R1 hL hcp.1 hf.isUniversallyLocallyZeroAcyclic hA s t htt, surjective_specialization_R1 hL hcp hf hA s t htt⟩

/-- **XIII 1.16, for `R¹f_* F`**: with the hypotheses of `isConstantAlongSpecializations_R1`, if `R¹f_* F` is constructible, it is locally constant
(with finite values). Here `R¹f_* F` is constructible locally for the étale topology on `S`, which is weaker than in SGA. The other differences
from SGA are those of `isConstantAlongSpecializations_R1`. -/
theorem isLocallyConstantFiniteSheaf_R1 [QuasiCompact f] [QuasiSeparated f] {L : Set ℕ} (hL : IsLocallyConstantLGroup L F)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (hf : IsUniversallyLocallyOneAspherical L f) (hA : IsDirectImageR1 f F A c)
    (hcons : IsEtaleLocallyConstructible A) : Scheme.IsLocallyConstantFiniteSheaf A :=
  isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations hcons (isConstantAlongSpecializations_R1 hL hcp hf hA)

end Main

end SGA.SGA1.ExposeXIII
