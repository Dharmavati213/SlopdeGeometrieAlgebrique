/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.IndLGroups
import SGA.SGA1.ExposeXIII.SpecializationOverBase
import SGA.SGA1.ExposeXIII.SpecializationTorsorsSurjective

/-!
# SGA 1, Exposé XIII, 1.14: `a₁` is surjective, for a locally `1`-aspherical morphism and a sheaf of ind-`L`-groups

* `exists_torsor_generic_of_isIndLGroup`: on a normal integral affine scheme `S` with separably closed function field, a torsor under a locally
  constant sheaf of ind-`L`-groups on the generic fibre of `f : X ⟶ S` comes from `X`, if `f` is locally `1`-aspherical for `L`.
* `exists_torsor_specialization_of_isLocallyOneAspherical`: XIII 1.14, the map `a₁` is surjective, with the hypotheses of SGA: `f` is locally
  `1`-aspherical for `L`, and `F` is a locally constant sheaf of ind-`L`-groups.

In the file `SpecializationTorsorsSurjective`, `f` is locally `1`-aspherical after every change of base, and `F` has finite values.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup etalePullback etalePullbackTorsor RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Generic

variable {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] {X : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ}
  (hf : IsLocallyOneAspherical L f) {Xη : Scheme.{u}} {j : Xη ⟶ X} {fη : Xη ⟶ Spec S.functionField}
  (hj : IsPullback j fη f (S.fromSpecStalk (genericPoint S)))
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hL : IsLocallyConstantIndLGroup L F)
  {Fη : Xη.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFη : Presieve.IsSheaf Xη.smallEtaleTopology (Fη ⋙ forget GrpCat))
  {Φ : SectionMap j (F ⋙ forget GrpCat) (Fη ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

variable [IsAffine S]

include hf hj hF hL hFη HΦ in
/-- The group on `X` and the one on the generic fibre have the same sections. -/
lemma bijective_family_generic_of_isIndLGroup (V : X.Etale) : Function.Bijective (Φ.family V) := by
  have hV : Etale V.hom := V.prop
  have hV' : Etale ((Scheme.Etale.pullback j).obj V).hom := ((Scheme.Etale.pullback j).obj V).prop
  refine (SectionMap.bijective_app_iff (A := groupSheaf hF) (A' := groupSheaf hFη) HΦ (W := V) (V := (Scheme.Etale.pullback j).obj V)
    (pullback.fst V.hom j) pullback.condition).2 ?_
  have hj' : IsPullback (pullback.fst V.hom j) (pullback.snd V.hom j ≫ fη) (V.hom ≫ f) (S.fromSpecStalk (genericPoint S)) :=
    (IsPullback.of_hasPullback V.hom j).paste_vert hj
  have haff := isAffineHom_generic hj'
  exact restrictsBijectively_generic (hf.isLocallyZeroAcyclic.comp_etale V.hom) hj'
    ((hL.isLocallyConstantSheaf hF).etalePullback V.hom)

include hf hj hL hFη HΦ hΦ in
/-- A torsor on the generic fibre has a section near each point of `X`. -/
lemma exists_section_nbhd_generic_of_isIndLGroup (Pη : Torsor Xη.smallEtaleTopology Fη) (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (Pη.obj.obj (op ((Scheme.Etale.pullback j).obj W))) := by
  have haff := isAffineHom_generic hj
  let y : Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X := ExposeV.geometricPointAt X x
  have hyx (z) : y z = x := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply x _)
  let Z := pullback y.fromSpecStrictLocalization j
  let κ : Z ⟶ Xη := pullback.snd y.fromSpecStrictLocalization j
  have hZ : IsOneAspherical L Z := isOneAspherical_generic_strictLocalization hf hj y
  -- the group is constant on `Z`
  obtain ⟨V, e, _, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL x
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e y v (hv.trans (hyx _).symm)
  obtain ⟨g, hg, -⟩ := Scheme.exists_lift_of_isStrictlyHenselian y.strictLocalizationToField y.fromSpecStrictLocalization e l
    (hl.trans y.toSpecStrictLocalization_fromSpecStrictLocalization.symm)
  have hZe : (pullback.fst y.fromSpecStrictLocalization j ≫ g) ≫ e = κ ≫ j := by rw [Category.assoc, hg, pullback.condition]
  have hFZ := Scheme.isSheaf_etalePullbackGroup κ hFη
  have H₁ := (HΦ.comp (SectionMap.isInverseImage_unitGroup (m := κ) hFη) (κ ≫ j) rfl).restrictSource e _ hZe
  have h₁ : SectionMap.IsGroupMap (G := restrictGroup F e) _ :=
    (hΦ.comp (SectionMap.isGroupMap_unitGroup (m := κ) hFη) (κ ≫ j) rfl).restrictSource e _ hZe
  obtain ⟨γZ⟩ := nonempty_constantGroup_of_sectionMap (G := restrictGroup F e) H₁ h₁ γ
  have hZa : IsAffine Z := by
    have h₂ : IsAffineHom (pullback.fst y.fromSpecStrictLocalization j) := MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ haff
    exact isAffine_of_isAffineHom (pullback.fst y.fromSpecStrictLocalization j)
  obtain ⟨σ⟩ := nonempty_section_of_isOneAspherical_of_isIndLGroup hFZ γZ hC hZ (etalePullbackTorsor κ hFη Pη)
  -- the section comes from a neighbourhood
  have hκ : κ = pullback.snd y.fromSpecStrictLocalization j ≫ 𝟙 Xη := (Category.comp_id _).symm
  let i : (etalePullback κ).obj Pη.toSheaf ≅ (etalePullback (pullback.snd y.fromSpecStrictLocalization j ≫ 𝟙 Xη)).obj Pη.toSheaf :=
    eqToIso (by rw [← hκ])
  obtain ⟨k, ⟨s⟩⟩ := nonempty_section_nbhd y j (𝟙 Xη) (A := Pη.toSheaf) (i.hom.hom.app _ σ)
  let r : (Scheme.Etale.pullback j).obj k.nbhd ⟶ Scheme.Etale.mk (nbhdSnd j k ≫ 𝟙 Xη) :=
    MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨w, hw⟩ := imagePoint_mem_range_nbhd y k
  exact ⟨k.nbhd, w, hw.trans ((y.apply_eq_imagePoint (closedPoint _)).symm.trans (hyx _)), ⟨Pη.obj.map r.op s⟩⟩

include hf hj hF hL hFη HΦ hΦ in
/-- Let `S` be affine, normal and integral with separably closed function field, `f : X ⟶ S` locally `1`-aspherical for `L`, and `F` a locally
constant sheaf of ind-`L`-groups on `X`. Every torsor under `F` on the generic fibre comes from a torsor on `X`. -/
theorem exists_torsor_generic_of_isIndLGroup (Pη : Torsor Xη.smallEtaleTopology Fη) :
    ∃ (P : Torsor X.smallEtaleTopology F) (Θ : SectionMap j P.obj Pη.obj), Φ.IsEquivariant Θ := by
  have hb := bijective_family_generic_of_isIndLGroup hf hj hF hL hFη HΦ
  -- the group is the direct image
  let ι : F ≅ (Scheme.Etale.pullback j).op ⋙ Fη := NatIso.ofComponents (fun W ↦
      (MulEquiv.ofBijective (hΦ.hom W.unop) (hb W.unop)).toGrpIso) fun {W W'} a ↦ by
    ext g
    exact (Φ.family_naturality a.unop g).symm
  -- the torsor has sections locally on `X`
  have hP : Pη.IsLocallyTrivialAlong X.smallEtaleTopology (Scheme.Etale.pullback j) := fun T ↦
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t ↦ by
      obtain ⟨W, w, hw, ⟨s⟩⟩ := exists_section_nbhd_generic_of_isIndLGroup hf hj hL hFη HΦ hΦ Pη (T.hom t)
      obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := W.hom) t w hw.symm
      exact ⟨Scheme.Etale.fibreProd T W, Scheme.Etale.fibreFst T W, z,
        ⟨Pη.obj.map ((Scheme.Etale.pullback j).map (Scheme.Etale.fibreSnd T W)).op s⟩, hz₁⟩
  let P := Pη.pushforward (Scheme.Etale.pullback j) ι hP
  let Θ : SectionMap j P.obj Pη.obj := SectionMap.ofFamily (A := P.obj) (A' := Pη.obj) (fun W x ↦ x) fun W W' a x ↦ rfl
  refine ⟨P, Θ, fun W V k hk g x ↦ ?_⟩
  refine (Pη.map_smul' (Scheme.Etale.toPullback k hk).op (hΦ.hom W g) _).trans ?_
  exact congrArg (· • Θ.app k hk x) (Φ.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) g)

end Generic

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} {K : Type u} [Field K] [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A}
  {XA XK : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a) {m : XK ⟶ XA} {fK : XK ⟶ Spec (.of K)}
  (hK : IsPullback m fK fA t) {FA : XA.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFA : Presieve.IsSheaf XA.smallEtaleTopology (FA ⋙ forget GrpCat))
  {FK : XK.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFK : Presieve.IsSheaf XK.smallEtaleTopology (FK ⋙ forget GrpCat))
  {ΦA : SectionMap gA (F ⋙ forget GrpCat) (FA ⋙ forget GrpCat)} (HΦA : ΦA.IsInverseImage) (hΦA : ΦA.IsGroupMap)
  {ΦK : SectionMap m (FA ⋙ forget GrpCat) (FK ⋙ forget GrpCat)} (HΦK : ΦK.IsInverseImage) (hΦK : ΦK.IsGroupMap)

include hA hK hFA hFK HΦA hΦA HΦK hΦK in
/-- **XIII 1.14, the map `a₁` is surjective**: let `f : X ⟶ S` be locally `1`-aspherical for a set `L` of primes, and `F` a locally constant sheaf of
ind-`L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 1`. (Only the surjectivity in this condition is used.) Let `Spec A ⟶ S`
be the strict localization of `S` at a geometric point (or any strictly henselian `Spec A` which gives integral maps between strict localizations), and
`Spec K ⟶ Spec A` with `K` separably closed. Every torsor under `F` on `X ×_S Spec K` comes from a torsor on `X ×_S Spec A`.

The hypotheses are those of SGA. The stalks of `R¹f_* F` are replaced by the classes of torsors on `X ×_S Spec A` and on the geometric fibre. -/
theorem exists_torsor_specialization_of_isLocallyOneAspherical (ha : a.IsLocallyIntegral) {L : Set ℕ} (hL : IsLocallyConstantIndLGroup L F) (H : IsSurjectiveBaseChangeR1 (𝟙 S) f hF)
    (hf : IsLocallyOneAspherical L f) (P' : Torsor XK.smallEtaleTopology FK) :
    ∃ (P : Torsor XA.smallEtaleTopology FA) (Θ : SectionMap m P.obj P'.obj), ΦK.IsEquivariant Θ := by
  obtain ⟨A', _, _, _, _, φ, _, u, hu, hφ⟩ := exists_normal_strictlyHenselian_isLocallyIntegral t
  -- the base change to `A'`
  let XA' := pullback fA (Spec.map φ)
  let b : XA' ⟶ XA := pullback.fst fA (Spec.map φ)
  let fA' : XA' ⟶ Spec A' := pullback.snd fA (Spec.map φ)
  have hb : IsPullback b fA' fA (Spec.map φ) := IsPullback.of_hasPullback fA (Spec.map φ)
  have hacyc : IsLocallyOneAspherical L fA' := isLocallyAcyclicFor_of_isPullback hf (hb.paste_horiz hA) (hφ.comp ha)
  have hFA' := Scheme.isSheaf_etalePullbackGroup b hFA
  have HΦb := SectionMap.isInverseImage_unitGroup (m := b) hFA
  have hΦb := SectionMap.isGroupMap_unitGroup (m := b) hFA
  -- the generic fibre
  let η := (Spec A').fromSpecStalk (genericPoint (Spec A'))
  let Xη := pullback fA' η
  let j : Xη ⟶ XA' := pullback.fst fA' η
  let fη : Xη ⟶ Spec (Spec A').functionField := pullback.snd fA' η
  have hj : IsPullback j fη fA' η := IsPullback.of_hasPullback fA' η
  have hFη := Scheme.isSheaf_etalePullbackGroup j hFA'
  have HΦj := SectionMap.isInverseImage_unitGroup (m := j) hFA'
  have hΦj := SectionMap.isGroupMap_unitGroup (m := j) hFA'
  -- the geometric fibre
  have hKs := isStrictlyHenselian_of_isSepClosed K
  have hηs : IsStrictlyHenselian (Spec A').functionField := isStrictlyHenselian_of_isSepClosed (Spec A').functionField
  let ψ : (Spec A').functionField ⟶ .of K := Spec.preimage u
  have hψ : Spec.map ψ = u := Spec.map_preimage u
  have hψl : IsLocalHom ψ.hom := ⟨fun c hc ↦ by
    by_contra hn
    have h0 : c = 0 := by
      by_contra hne
      exact hn (isUnit_iff_ne_zero.2 hne)
    rw [h0, map_zero] at hc
    exact not_isUnit_zero hc⟩
  have hbj : IsPullback (j ≫ b) fη fA (η ≫ Spec.map φ) := hj.paste_horiz hb
  let c : XK ⟶ Xη := hbj.lift m (fK ≫ u) (by rw [hK.w, Category.assoc, ← hu])
  have hc₁ : c ≫ j ≫ b = m := hbj.lift_fst _ _ _
  have hc₂ : c ≫ fη = fK ≫ u := hbj.lift_snd _ _ _
  have hc : IsPullback c fK fη (Spec.map ψ) := by
    refine IsPullback.of_right (h₁₂ := j ≫ b) (h₂₂ := η ≫ Spec.map φ) (v₁₃ := fA) ?_ (by rw [hc₂, hψ]) hbj
    rw [hc₁, hψ, hu]
    exact hK
  -- the groups
  let Φη := (SectionMap.unitGroup b hFA).comp (SectionMap.unitGroup j hFA') (j ≫ b) rfl
  have HΦη : Φη.IsInverseImage := HΦb.comp HΦj (j ≫ b) rfl
  have hΦη : Φη.IsGroupMap := hΦb.comp hΦj (j ≫ b) rfl
  obtain ⟨Φc, HΦc, hΦc, hcomp⟩ := exists_sectionMap_comp_eq hFA hFη hFK HΦη hΦη m hc₁ HΦK hΦK
  have HΦA' := HΦA.comp HΦb (b ≫ gA) rfl
  have hΦA' := hΦA.comp hΦb (b ≫ gA) rfl
  have HΦAη := HΦA.comp HΦη ((j ≫ b) ≫ gA) rfl
  have hΦAη := hΦA.comp hΦη ((j ≫ b) ≫ gA) rfl
  -- from the geometric fibre to the generic fibre, to `X ×_S Spec A'`, to `X ×_S Spec A`
  obtain ⟨Pη, Θη, hΘη⟩ := exists_torsor_of_isLocalHom (hbj.paste_horiz hA) hc hFη hFK HΦAη hΦAη HΦc hΦc H P'
  obtain ⟨PA', ΘA', hΘA'⟩ := exists_torsor_generic_of_isIndLGroup hacyc hj hFA' (hL.inverseImage HΦA' hΦA') hFη HΦj hΦj Pη
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_of_isLocalHom hA hb hFA hFA' HΦA hΦA HΦb hΦb H PA'
  refine ⟨P, (Θ.comp ΘA' (j ≫ b) rfl).comp Θη m hc₁, fun W V k hk g x ↦ ?_⟩
  exact ((hΘ.comp hΘA' (j ≫ b) rfl).comp hΘη m hc₁ k hk g x).trans (congrArg (· • _) (hcomp k hk g))

end Main

end SGA.SGA1.ExposeXIII
