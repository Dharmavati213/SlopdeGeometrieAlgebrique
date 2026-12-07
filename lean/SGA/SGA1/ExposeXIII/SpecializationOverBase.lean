/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAcyclicityIntegral
import SGA.SGA1.ExposeXIII.SpecializationTorsors

/-!
# SGA 1, Exposé XIII, 1.14 and 1.16 for a locally `0`-acyclic morphism

In XIII 1.14, SGA assumes that `f : X ⟶ S` is locally `0`-acyclic. The files `SpecializationSections`, `SpecializationConstructible` and
`SpecializationTorsors` assume more: that every base change of `f` is locally `0`-acyclic. Here we only use the hypothesis of SGA: the proof needs the
local acyclicity over normal strictly local schemes which are integral over a strict localization of `S`, and there it follows from the one over `S`
(`isLocallyAcyclicFor_of_isPullback`).

* `isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic`: XIII 1.14, the map `a₀` is bijective, for sheaves of sets.
* `isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic`: XIII 1.16 for sheaves of sets.
* `exists_iso_of_specialization_of_isLocallyZeroAcyclic`: XIII 1.14, the map `a₁` is injective, for every locally constant sheaf of groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePushforward etaleBaseChangeMap etaleRestrictTorsor RestrictsBijectively
  IsLocallyConstantSheaf IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section LocallyConstant

variable {X : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A torsor under a locally constant sheaf of groups is a locally constant sheaf. -/
theorem isLocallyConstantSheaf_torsor (hF₀ : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
    (hF : Scheme.IsLocallyConstantSheaf (groupSheaf hF₀)) (P : Torsor X.smallEtaleTopology G) : Scheme.IsLocallyConstantSheaf P.toSheaf := by
  intro x
  obtain ⟨U, hU, hP⟩ := Scheme.exists_etale_trivialization P
  obtain ⟨W, e, _, w, hw, E, ⟨i⟩⟩ := hF x
  obtain ⟨y, z, hz⟩ : ∃ y, ∃ z : (U y).left, (U y).hom z = x := by
    obtain ⟨Z, f, z, ⟨y, ⟨g⟩⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (hU (Scheme.Etale.top X)) x
    refine ⟨y, g.left z, ?_⟩
    have h₁ : g.left ≫ (U y).hom = f.left := by
      have h₂ := MorphismProperty.Over.w g
      have h₃ := MorphismProperty.Over.w f
      exact h₂.trans (h₃.symm.trans (Category.comp_id _))
    exact ((Scheme.Hom.comp_apply g.left (U y).hom z).symm.trans congr($h₁ z)).trans hz
  have : Etale (U y).hom := (U y).prop
  obtain ⟨j⟩ := Scheme.nonempty_etalePullback_torsor_iso hF₀ P (U y).hom (hP y)
  obtain ⟨t, -, ht⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := (U y).hom) w z (hw.trans hz.symm)
  refine ⟨pullback e (U y).hom, pullback.snd e (U y).hom ≫ (U y).hom, inferInstance, t, ?_, E, ⟨?_⟩⟩
  · exact (Scheme.Hom.comp_apply _ _ t).trans ((congrArg _ ht).trans hz)
  · exact ((Scheme.etalePullbackComp _ _).app _).symm ≪≫ (etalePullback _).mapIso j ≪≫
      Scheme.etalePullbackPullbackIso (U y).hom e _ ≪≫ (etalePullback _).mapIso i ≪≫
      (Scheme.etalePullbackConstantSheafIso (pullback.fst e (U y).hom)).app E

/-- If the torsor `Q` is a locally constant sheaf, so is `Hom(P, Q)`. -/
theorem isLocallyConstantSheaf_homSheaf (P Q : Torsor X.smallEtaleTopology G) (hQ : Scheme.IsLocallyConstantSheaf Q.toSheaf) :
    Scheme.IsLocallyConstantSheaf (Torsor.homSheaf P Q) := by
  intro x
  obtain ⟨Z, f, z, ⟨p⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top X)) x
  let v : Z.left ⟶ X := Z.hom
  have hv : Etale v := Z.prop
  have hZ : Scheme.Etale.mk v ≅ Z := MorphismProperty.Over.isoMk (Iso.refl _) (by simp [v])
  let j : (etalePullback v).obj (Torsor.homSheaf P Q) ≅ (etalePullback v).obj Q.toSheaf :=
    (Scheme.etalePullbackIsoRestrict v).app _ ≪≫ restrictHomSheafIso P Q v (P.obj.map hZ.hom.op p) ≪≫
      ((Scheme.etalePullbackIsoRestrict v).app _).symm
  obtain ⟨W, e, _, w, hw, E, ⟨i⟩⟩ := ((hQ.etalePullback v).of_iso j.symm) z
  have hfz : v z = x := by
    have h₁ : f.left = v := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
    exact congr($h₁.symm z).trans hz
  refine ⟨W, e ≫ v, inferInstance, w, ?_, E, ⟨((Scheme.etalePullbackComp e v).app _).symm ≪≫ i⟩⟩
  rw [Scheme.Hom.comp_apply, hw, hfz]

end LocallyConstant

section Sets

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- **XIII 1.14 in degree `0`, for sheaves of sets.** Let `F` be a locally constant sheaf of sets on `X`, such that `(F, f)` is
cohomologically proper in dimension `≤ 0`, and let `f` be locally `0`-acyclic. Let `T = Spec A ⟶ S` be the strict localization of `S` at a geometric point
(or any strictly henselian `T` which gives integral maps between strict localizations), and `t : Spec K ⟶ T` with `K` separably closed. Then `F` has the
same sections on `X ×_S T` and on `X ×_S Spec K`.

The hypothesis on `f` is the one of SGA. SGA: the specialization morphism `(f_* F)_{s̄₂} ⟶ (f_* F)_{s̄₁}` is bijective. Here the two stalks are replaced
by the sections on `X ×_S T` and on the geometric fibre, which are the same as the stalks. -/
theorem restrictsBijectively_specialization_of_isLocallyZeroAcyclic (hF : Scheme.IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsLocallyZeroAcyclic) {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} (ha : a.IsLocallyIntegral) {K : Type u} [Field K]
    [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A} {XA XK : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a)
    {m : XK ⟶ XA} {fK : XK ⟶ Spec (.of K)} (hK : IsPullback m fK fA t) : RestrictsBijectively m ((etalePullback gA).obj F) := by
  obtain ⟨A', _, _, _, _, φ, _, u, hu, hφ⟩ := exists_normal_strictlyHenselian_isLocallyIntegral t
  have hid {Z : Scheme.{u}} (z : Z ⟶ Spec A) : IsPullback z (𝟙 Z) (𝟙 (Spec A)) z := IsPullback.of_vert_isIso ⟨by simp⟩
  let G := (etalePullback gA).obj F
  have hG : Scheme.IsLocallyConstantSheaf G := hF.etalePullback gA
  have hfA : IsCohomologicallyProperLEZero (𝟙 (Spec A)) fA G := hfF.baseChange
    (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback a (𝟙 _) (𝟙 S) a) hA
  -- the base change to `A'`
  let XA' := pullback fA (Spec.map φ)
  let b : XA' ⟶ XA := pullback.fst fA (Spec.map φ)
  let fA' : XA' ⟶ Spec A' := pullback.snd fA (Spec.map φ)
  have hb : IsPullback b fA' fA (Spec.map φ) := IsPullback.of_hasPullback fA (Spec.map φ)
  have h₁ : RestrictsBijectively b G := hfA.restrictsBijectively_of_isLocalHom hb
  have hfA' : IsCohomologicallyProperLEZero (𝟙 (Spec A')) fA' ((etalePullback b).obj G) := hfA.baseChange (hid (Spec.map φ)) hb
  have hacyc : fA'.IsLocallyZeroAcyclic := isLocallyAcyclicFor_of_isPullback hf (hb.paste_horiz hA) (hφ.comp ha)
  -- the generic fibre
  let η := (Spec A').fromSpecStalk (genericPoint (Spec A'))
  let Xη := pullback fA' η
  let j : Xη ⟶ XA' := pullback.fst fA' η
  let fη : Xη ⟶ Spec (Spec A').functionField := pullback.snd fA' η
  have hj : IsPullback j fη fA' η := IsPullback.of_hasPullback fA' η
  have hjqc : QuasiCompact j := MorphismProperty.pullback_fst (P := @QuasiCompact) fA' η inferInstance
  have h₂ : RestrictsBijectively j ((etalePullback b).obj G) := restrictsBijectively_generic hacyc hj (hG.etalePullback b)
  have hfη : IsCohomologicallyProperLEZero (𝟙 (Spec (Spec A').functionField)) fη ((etalePullback j).obj ((etalePullback b).obj G)) :=
    hfA'.baseChange (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback η (𝟙 _) (𝟙 (Spec A')) η) hj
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
  have h₃ : RestrictsBijectively c ((etalePullback j).obj ((etalePullback b).obj G)) := hfη.restrictsBijectively_of_isLocalHom hc
  have h₄ : RestrictsBijectively (c ≫ j) ((etalePullback b).obj G) := h₂.comp_iff_left.2 h₃
  have h₅ : RestrictsBijectively ((c ≫ j) ≫ b) G := h₁.comp_iff_left.2 h₄
  exact h₅.of_eq (by rw [Category.assoc, hc₁])

/-- **XIII 1.14, the map `a₀`, for sheaves of sets**: let `f` be locally `0`-acyclic, and `F` a locally constant sheaf of sets on
`X`, such that `(F, f)` is cohomologically proper in dimension `≤ 0`. Then the specialization maps `(f_* F)_{s̄₂} ⟶ (f_* F)_{s̄₁}` are
bijective. -/
theorem isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic (hF : IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsLocallyZeroAcyclic) : IsConstantAlongSpecializations ((etalePushforward f).obj F) := by
  intro Ω _ _ s K _ _ t
  let a := s.fromSpecStrictLocalization
  let XA := pullback f a
  let gA : XA ⟶ X := pullback.fst f a
  let fA : XA ⟶ Spec s.strictLocalization := pullback.snd f a
  have hA : IsPullback gA fA f a := IsPullback.of_hasPullback f a
  have hK : IsPullback (pullback.fst fA t) (pullback.snd fA t) fA t := IsPullback.of_hasPullback fA t
  have h₁ : IsIso ((etaleBaseChangeMap hA.w).app F) := hfF.isIso_etaleBaseChangeMap hA
  have hfA : IsCohomologicallyProperLEZero (𝟙 (Spec s.strictLocalization)) fA ((etalePullback gA).obj F) :=
    hfF.baseChange (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback a (𝟙 _) (𝟙 S) a) hA
  have h₂ : IsIso ((etaleBaseChangeMap hK.w).app ((etalePullback gA).obj F)) := hfA.isIso_etaleBaseChangeMap hK
  have h₃ : RestrictsBijectively t ((etalePushforward fA).obj ((etalePullback gA).obj F)) :=
    RestrictsBijectively.pushforward hK.w _ (restrictsBijectively_specialization_of_isLocallyZeroAcyclic hF hfF hf
      (Scheme.Hom.isLocallyIntegral_of_weaklyEtale s.fromSpecStrictLocalization) hA hK)
  exact h₃.of_iso (asIso ((etaleBaseChangeMap hA.w).app F)).symm

/-- **XIII 1.16, for sheaves of sets**: let `f` be locally `0`-acyclic, and `F` a locally constant sheaf of sets on `X`, such that
`(F, f)` is cohomologically proper in dimension `≤ 0`. If `f_* F` is constructible, it is locally constant (with finite values). Here `f_* F` is constructible locally for the étale topology on `S`, which is weaker than in SGA. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic (hF : IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsLocallyZeroAcyclic) (hc : IsEtaleLocallyConstructible ((etalePushforward f).obj F)) :
    IsLocallyConstantFiniteSheaf ((etalePushforward f).obj F) :=
  isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations hc (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF hfF hf)

end Sets

section Groups

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

/-- **XIII 1.14, the map `a₁` is injective**: let `f : X ⟶ S` be locally `0`-acyclic, and `F` a locally constant sheaf of groups on `X`, such that
`(F, f)` is cohomologically proper in dimension `≤ 0`. Let `S₁` be étale over `S`, `X₁ = X ×_S S₁`, and `P`, `Q` torsors on `X₁` under `F`. Let `s` be a
geometric point of `S₁`, and `t` a geometric point of the strict localization of `S₁` at `s`. If `P` and `Q` are isomorphic on `X₁ ×_{S₁} W`, for an étale
neighbourhood `W` of `t`, then they are isomorphic on `X₁ ×_{S₁} W'`, for an étale neighbourhood `W'` of `s`.

The hypotheses are those of SGA. The stalk of `R¹f_* F` at `s` consists of the classes of such torsors, so this says that the map
`(R¹f_* F)_{s̄₂} ⟶ (R¹f_* F)_{s̄₁}` is injective, where `s̄₂` is the image of `s` and `s̄₁` the image of `t`. -/
theorem exists_iso_of_specialization_of_isLocallyZeroAcyclic (hlc : Scheme.IsLocallyConstantSheaf (groupSheaf hF))
    (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) f F hF) (hf : f.IsLocallyZeroAcyclic) {S₁ X₁ : Scheme.{u}} {e : S₁ ⟶ S} [Etale e]
    {e' : X₁ ⟶ X} [Etale e'] {f₁ : X₁ ⟶ S₁} (hsq : IsPullback e' f₁ f e) (P Q : Torsor X₁.smallEtaleTopology (restrictGroup F e'))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S₁) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Spec s.strictLocalization) {W : Scheme.{u}} (w : W ⟶ S₁) [Etale w] (z : Spec (.of K) ⟶ W)
    (hz : z ≫ w = t ≫ s.fromSpecStrictLocalization)
    (φ : etaleRestrictTorsor (pullback.fst f₁ w) P ≅ etaleRestrictTorsor (pullback.fst f₁ w) Q) :
    ∃ (W' : Scheme.{u}) (w' : W' ⟶ S₁) (_ : Etale w') (z' : Spec (.of Ω) ⟶ W'), z' ≫ w' = s ∧
      Nonempty (etaleRestrictTorsor (pullback.fst f₁ w') P ≅ etaleRestrictTorsor (pullback.fst f₁ w') Q) := by
  have hF₁ := isSheaf_restrictGroup hF e'
  have hlc₁ : Scheme.IsLocallyConstantSheaf (groupSheaf hF₁) :=
    (hlc.etalePullback e').of_iso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
  have hH : Scheme.IsLocallyConstantSheaf (Torsor.homSheaf P Q) :=
    isLocallyConstantSheaf_homSheaf P Q (isLocallyConstantSheaf_torsor hF₁ hlc₁ Q)
  have hcpe : IsCohomologicallyProperLEZero e f₁ (Torsor.homSheaf P Q) := by
    have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).1 hcp e e' f₁ hsq P Q
    rwa [Category.comp_id] at h₁
  have hcpH : IsCohomologicallyProperLEZero (𝟙 S₁) f₁ (Torsor.homSheaf P Q) := hcpe.of_etale_base
  have hA := isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hH hcpH
    (isLocallyAcyclicFor_of_isPullback hf hsq (Scheme.Hom.isLocallyIntegral_of_weaklyEtale e))
  obtain ⟨x⟩ := (Scheme.nonempty_etalePushforward_homSheaf_iff f₁ P Q w).2 ⟨φ⟩
  obtain ⟨l, hl⟩ := hA.exists_section_nbhd s t (Scheme.Etale.mk w) z hz x
  let W' : Scheme.{u} := l.nbhd.left
  let w' : W' ⟶ S₁ := l.nbhd.hom
  have hw' : Etale w' := l.nbhd.prop
  let j : Scheme.Etale.mk w' ⟶ l.nbhd := MorphismProperty.Over.homMk (𝟙 _) (Category.id_comp _)
  have h₁ : Nonempty (((etalePushforward f₁).obj (Torsor.homSheaf P Q)).obj.obj (op (Scheme.Etale.mk w'))) :=
    hl.map (((etalePushforward f₁).obj (Torsor.homSheaf P Q)).obj.map j.op)
  exact ⟨W', w', hw', l.point.left, Over.w l.point, (Scheme.nonempty_etalePushforward_homSheaf_iff f₁ P Q w').1 h₁⟩

end Groups

end SGA.SGA1.ExposeXIII
