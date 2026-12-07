/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstant
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafPushforwardNormal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NormalSepClosedConstantDirectImage

/-!
# SGA 1, Exposé XIII, 1.14: sections over the generic fibre

Let `f : X ⟶ S` be locally `0`-acyclic, with `S` normal and integral, with separably closed function field, and let `η` be the generic
point of `S`. If `F` is a locally constant sheaf of sets on `X`, its sections on `X` and on the fibre `X_η` are the same
(`restrictsBijectively_generic`). This is the main step of XIII 1.14 in degree `0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleBaseChangeMap RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Constant

/-- Near each point, a section of a constant sheaf is the restriction of a global section. -/
lemma exists_global_section_of_isConstant {P : Scheme.{u}} (K : Sheaf P.smallEtaleTopology (Type u))
    [Sheaf.IsConstant P.smallEtaleTopology K] {W : P.Etale} (x : K.obj.obj (op W)) (w : W.left) :
    ∃ (V : P.Etale) (a : V ⟶ W) (c : K.obj.obj (op (Scheme.Etale.top P))), w ∈ Set.range a.left ∧
      K.obj.map a.op x = K.obj.map ((Scheme.Etale.isTerminalTop P).from V).op c := by
  obtain ⟨E, ⟨i⟩⟩ := K.mem_essImage_of_isConstant
  let C := (Functor.const P.Etaleᵒᵖ).obj E
  let τ : C ⟶ K.obj := toSheafify P.smallEtaleTopology C ≫ i.hom.hom
  have hs : Presheaf.IsLocallySurjective P.smallEtaleTopology (toSheafify P.smallEtaleTopology C) :=
    (P.smallEtaleTopology.W_toSheafify C).isLocallySurjective
  let x' := i.inv.hom.app (op W) x
  have hx' : i.hom.hom.app (op W) x' = x := congrArg (fun ψ ↦ ψ.hom.app (op W) x) i.inv_hom_id
  obtain ⟨V, a, v, ⟨e, he⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
    (Presheaf.imageSieve_mem P.smallEtaleTopology (toSheafify P.smallEtaleTopology C) x') w
  refine ⟨V, a, τ.app (op (Scheme.Etale.top P)) e, ⟨v, hv⟩, ?_⟩
  have h₁ : τ.app (op V) e = K.obj.map a.op x := by
    refine (congrArg (i.hom.hom.app (op V)) he).trans ?_
    exact (NatTrans.naturality_apply i.hom.hom a.op x').trans (congrArg _ hx')
  rw [← h₁]
  exact NatTrans.naturality_apply τ ((Scheme.Etale.isTerminalTop P).from V).op e

/-- The sections of a constant sheaf do not change along a map between connected schemes. -/
theorem restrictsBijectively_of_isConstant {P P' : Scheme.{u}} [ConnectedSpace P] [ConnectedSpace P'] (q : P' ⟶ P)
    (K : Sheaf P.smallEtaleTopology (Type u)) [Sheaf.IsConstant P.smallEtaleTopology K] : RestrictsBijectively q K := by
  let Θ := SectionMap.ofFamily (Scheme.etaleUnitApp q K) (Scheme.isInverseImageMap_unit q K).naturality
  have H : Θ.IsInverseImage := SectionMap.isInverseImage_ofFamily (Scheme.isInverseImageMap_unit q K)
  have hm : q ≫ (Scheme.Etale.top P).hom = (Scheme.Etale.top P').hom ≫ q := (Category.comp_id _).trans (Category.id_comp _).symm
  refine (SectionMap.bijective_app_top_iff H hm).1 ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨p'⟩ : Nonempty P' := inferInstance
    obtain ⟨W, b, w, -, hb⟩ := H.eq_local _ x y _ _ hm hxy p'
    exact Scheme.eq_of_etaleAgreementLocus_nonempty K ⟨b.left w, W, b, w, hb, rfl⟩
  · obtain ⟨p'⟩ : Nonempty P' := inferInstance
    obtain ⟨V, a, W, k, hk, x, ⟨v, rfl⟩, hx⟩ := H.exists_local _ z p'
    obtain ⟨W₁, b, c, ⟨w₁, hw₁⟩, hc⟩ := exists_global_section_of_isConstant K x (k v)
    obtain ⟨V₁, b', l, ⟨v₁, hv₁⟩, hl⟩ := Scheme.exists_etale_lift_of_left_eq (Scheme.Etale.toPullback k hk) b v w₁ (by
      rw [hw₁]
      exact (congr($(Scheme.Etale.toPullback_left_fst k hk) v)).symm.trans (Scheme.Hom.comp_apply _ _ _))
    have hcon : Sheaf.IsConstant P'.smallEtaleTopology ((etalePullback q).obj K) := Scheme.isConstant_etalePullback q K
    refine ⟨c, Scheme.eq_of_etaleAgreementLocus_nonempty _ ⟨(b' ≫ a).left v₁, V₁, b' ≫ a, v₁, ?_, rfl⟩⟩
    -- both sections come from `c` on `V₁`
    have hk₁ : (l.left ≫ pullback.fst W₁.hom q) ≫ W₁.hom = V₁.hom ≫ q := by
      have h₁ : l.left ≫ pullback.snd W₁.hom q = V₁.hom := MorphismProperty.Over.w l
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    have hk₂ : b'.left ≫ k = (l.left ≫ pullback.fst W₁.hom q) ≫ b.left := by
      have h₁ := congrArg (fun r : V₁ ⟶ _ ↦ r.left ≫ pullback.fst W.hom q) hl
      have h₂ : ((Scheme.Etale.pullback q).map b).left ≫ pullback.fst W.hom q = pullback.fst W₁.hom q ≫ b.left :=
        Scheme.Etale.pullback_map_left_fst q b
      have h₃ := Scheme.Etale.toPullback_left_fst k hk
      calc b'.left ≫ k = b'.left ≫ (Scheme.Etale.toPullback k hk).left ≫ pullback.fst W.hom q := congrArg (b'.left ≫ ·) h₃.symm
        _ = (b' ≫ Scheme.Etale.toPullback k hk).left ≫ pullback.fst W.hom q := (Category.assoc _ _ _).symm
        _ = (l ≫ (Scheme.Etale.pullback q).map b).left ≫ pullback.fst W.hom q := h₁.symm
        _ = l.left ≫ ((Scheme.Etale.pullback q).map b).left ≫ pullback.fst W.hom q := Category.assoc _ _ _
        _ = _ := (congrArg (l.left ≫ ·) h₂).trans (Category.assoc _ _ _).symm
    have hk₃ : (b'.left ≫ k) ≫ W.hom = V₁.hom ≫ q := by
      rw [Category.assoc, hk, ← Category.assoc]
      exact congrArg (· ≫ q) (MorphismProperty.Over.w b')
    have e₁ : Θ.app (b'.left ≫ k) hk₃ x = Θ.app _ hk₁ (K.obj.map b.op x) := (Θ.app_map _ hk₁ b _ hk₃ hk₂.symm x).symm
    have hk₄ : (l.left ≫ pullback.fst W₁.hom q) ≫ ((Scheme.Etale.isTerminalTop P).from W₁).left =
        (b' ≫ a).left ≫ q := by
      have h₁ : ((Scheme.Etale.isTerminalTop P).from W₁).left = W₁.hom :=
        (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop P).from W₁))
      have h₂ : (b' ≫ a).left = V₁.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w (b' ≫ a))
      rw [h₁, h₂]
      exact hk₁
    have hk₅ : ((b' ≫ a).left ≫ q) ≫ (Scheme.Etale.top P).hom = V₁.hom ≫ q := by
      have h₂ : (b' ≫ a).left = V₁.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w (b' ≫ a))
      rw [h₂]
      exact Category.comp_id _
    have e₂ : Θ.app _ hk₁ (K.obj.map ((Scheme.Etale.isTerminalTop P).from W₁).op c) = Θ.app _ hk₅ c :=
      Θ.app_map _ hk₁ ((Scheme.Etale.isTerminalTop P).from W₁) _ hk₅ hk₄ c
    let B := (etalePullback q).obj K
    have e₃ : B.obj.map (b' ≫ a).op (Θ.app (W := Scheme.Etale.top P) (V := Scheme.Etale.top P') q hm c) = Θ.app _ hk₅ c :=
      Θ.map_app (W := Scheme.Etale.top P) (V := Scheme.Etale.top P') (V' := V₁) q hm (b' ≫ a) _ hk₅ rfl c
    have e₄ : B.obj.map b'.op (Θ.app k hk x) = Θ.app _ hk₃ x := Θ.map_app k hk b' _ hk₃ rfl x
    have e₅ : B.obj.map (b' ≫ a).op z = B.obj.map b'.op (B.obj.map a.op z) := by rw [op_comp, Functor.map_comp_apply]
    exact e₃.trans (e₂.symm.trans ((congrArg (Θ.app _ hk₁) hc.symm).trans (e₁.symm.trans (e₄.symm.trans
      ((congrArg (B.obj.map b'.op) hx.symm).trans e₅.symm)))))

end Constant

section Normal

/-- The spectrum of a local ring is connected. -/
lemma connectedSpace_spec_of_isLocalRing (A : CommRingCat.{u}) [IsLocalRing A] : ConnectedSpace ↥(Spec A) := by
  have hp : PreconnectedSpace ↥(Spec A) := preconnectedSpace_iff_clopen.2 fun s hs ↦ by
    by_cases hc : closedPoint A ∈ s
    · exact Or.inr (Set.eq_univ_of_forall fun x ↦ (specializes_closedPoint (R := A) x).mem_open hs.2 hc)
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
      exact (specializes_closedPoint (R := A) x).mem_open hs.compl.2 hc hx
  exact { toPreconnectedSpace := hp, toNonempty := ⟨closedPoint A⟩ }

variable {S : Scheme.{u}} [IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω] in
/-- The local rings of a normal integral scheme with separably closed function field are their own strict localizations. -/
lemma isIso_specMap_toStrictLocalization (y : Spec (.of Ω) ⟶ S) : IsIso (Spec.map y.toStrictLocalization) := by
  let A := S.presheaf.stalk y.imagePoint
  have : IsIntegrallyClosed A := IsNormal.stalk_normal y.imagePoint
  obtain ⟨hA, hk⟩ := normal_local_domain_sepClosed_fractionField_isStrictlyHenselian A S.functionField
  let α : A ⟶ .of Ω := y.toStrictLocalization ≫ y.strictLocalizationToField
  have hα₁ : Spec.map α = y.toSpecStrictLocalization ≫ Spec.map y.toStrictLocalization := Spec.map_comp _ _
  have hαl : IsLocalHom α.hom := by
    have h₁ : IsLocalHom y.strictLocalizationToField.hom := inferInstance
    exact inferInstanceAs (IsLocalHom (y.strictLocalizationToField.hom.comp y.toStrictLocalization.hom))
  have hg : Spec.map α ≫ S.fromSpecStalk y.imagePoint = y := by
    rw [hα₁, Category.assoc]
    exact y.toSpecStrictLocalization_fromSpecStrictLocalization
  let := y.residueFieldAlgebra
  let := y.stalkAlgebra
  have := Scheme.Hom.isScalarTower_stalkAlgebra y
  have hval (z : y.strictLocalization) : y.strictLocalizationToField z ∈ Set.range α := by
    have h₁ := IsLocalRing.StrictHenselization.pointHom_mem_separableClosure A Ω z
    have h₂ : separableClosure (ResidueField A) Ω = ⊥ := IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _
    rw [h₂] at h₁
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h₁
    obtain ⟨a, rfl⟩ := residue_surjective c
    refine ⟨a, Eq.trans ?_ hc⟩
    exact congr($(y.toStrictLocalization_strictLocalizationToField) a)
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := y.existsUnique_lift_strictLocalization α (S.fromSpecStalk y.imagePoint) hg hval
  refine ⟨ψ, ?_, ?_⟩
  · refine y.eq_id_of_strictLocalization ?_ ?_
    · rw [Category.assoc, hψ₁]
      rfl
    · rw [← Category.assoc, ← hα₁, hψ₂]
  · rw [← cancel_mono (S.fromSpecStalk y.imagePoint), Category.assoc, Category.id_comp]
    exact hψ₁

omit [IsSepClosed Ω] in
lemma mono_fromSpecStrictLocalization (y : Spec (.of Ω) ⟶ S) : Mono y.fromSpecStrictLocalization := by
  have h₁ := isIso_specMap_toStrictLocalization y
  exact mono_comp (Spec.map y.toStrictLocalization) (S.fromSpecStalk y.imagePoint)

omit [IsSepClosed Ω] in
/-- The generic point of `S` lifts to the strict localizations of `S`. -/
lemma exists_generic_lift (y : Spec (.of Ω) ⟶ S) : ∃ t : Spec S.functionField ⟶ Spec y.strictLocalization,
    t ≫ y.fromSpecStrictLocalization = S.fromSpecStalk (genericPoint S) := by
  have h₁ := isIso_specMap_toStrictLocalization y
  have h₂ : genericPoint S ⤳ y.imagePoint := genericPoint_specializes _
  refine ⟨Spec.map (S.presheaf.stalkSpecializes h₂) ≫ inv (Spec.map y.toStrictLocalization), ?_⟩
  rw [Scheme.Hom.fromSpecStrictLocalization, Category.assoc, IsIso.inv_hom_id_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

variable {X : Scheme.{u}} {f : X ⟶ S} (hf : f.IsLocallyZeroAcyclic)

include hf in
/-- The fibre over the generic point of `S` of the strict localization of `X` at a geometric point is connected. -/
lemma connectedSpace_generic_strictLocalization (y : Spec (.of Ω) ⟶ X) {Xη : Scheme.{u}} {j : Xη ⟶ X} {fη : Xη ⟶ Spec S.functionField}
    (hj : IsPullback j fη f (S.fromSpecStalk (genericPoint S))) : ConnectedSpace ↥(pullback y.fromSpecStrictLocalization j) := by
  obtain ⟨t, ht⟩ := exists_generic_lift (y ≫ f)
  have hm := mono_fromSpecStrictLocalization (y ≫ f)
  have hgc := Scheme.Hom.geometricallyConnected_strictLocalizationMap hf y
  have h₁ : ConnectedSpace ↥(pullback (f.strictLocalizationMap y) t) :=
    pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := f.strictLocalizationMap y)) _ _
  have h₂ : IsPullback t (𝟙 _) (y ≫ f).fromSpecStrictLocalization (S.fromSpecStalk (genericPoint S)) := by
    have e₁ : IsPullback t (𝟙 _) (𝟙 _) t := IsPullback.of_vert_isIso ⟨by simp⟩
    have e₂ := e₁.paste_horiz (IsKernelPair.id_of_mono (y ≫ f).fromSpecStrictLocalization)
    rwa [Category.comp_id, ht] at e₂
  have h₃ := (IsPullback.of_hasPullback (f.strictLocalizationMap y) t).paste_vert h₂
  rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization] at h₃
  have h₄ := (IsPullback.of_hasPullback y.fromSpecStrictLocalization j).paste_vert hj
  exact (h₄.isoIsPullback _ _ h₃).hom.homeomorph.connectedSpace_iff.2 h₁

include hf in
/-- **The main step of XIII 1.14**: let `S` be normal and integral with separably closed function field, and `f : X ⟶ S` locally
`0`-acyclic. The sections of a locally constant sheaf of sets on `X` and on the generic fibre are the same. -/
theorem restrictsBijectively_generic {Xη : Scheme.{u}} {j : Xη ⟶ X} {fη : Xη ⟶ Spec S.functionField}
    (hj : IsPullback j fη f (S.fromSpecStalk (genericPoint S))) [QuasiCompact j] {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : Scheme.IsLocallyConstantSheaf F) : RestrictsBijectively j F := by
  have w : j ≫ 𝟙 X = j ≫ 𝟙 X := rfl
  have hiso : IsIso ((etaleBaseChangeMap w).app F) := by
    have hcons := Scheme.isConservative_pointSmallEtale (fun y : X ↦ X.fromSpecAlgClosure y) (by
      refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨y, _, X.fromSpecAlgClosure_apply y⟩)
    rw [hcons.jointlyReflectIsomorphisms_type.isIso_iff]
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hΨ
    rw [isIso_iff_bijective]
    let y : Spec (.of _) ⟶ X := X.fromSpecAlgClosure x
    refine Scheme.bijective_sheafFiber_etaleBaseChangeMap_of_bijective w F y
      ((𝟙 X : X ⟶ X).bijective_pushforwardStalkToStrictLocalization (y ≫ 𝟙 X) F).2 ?_
    rw [Scheme.bijective_etaleSquareRestrict_iff]
    -- the two schemes are connected
    have h₁ : ConnectedSpace ↥(pullback y.fromSpecStrictLocalization j) := connectedSpace_generic_strictLocalization hf y hj
    have h₂ : ConnectedSpace ↥(pullback (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X)) := by
      have h₃ : ConnectedSpace ↥(Spec (y ≫ 𝟙 X).strictLocalization) :=
        connectedSpace_spec_of_isLocalRing _
      exact (asIso (pullback.fst (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X))).hom.homeomorph.connectedSpace_iff.2 h₃
    -- the sheaf is constant on the strict localization
    have h₃ : Sheaf.IsConstant _ ((etalePullback (pullback.snd (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X))).obj F) := by
      obtain ⟨W, e, he, w₀, hw₀, E, ⟨i⟩⟩ := hF (y ≫ 𝟙 X).imagePoint
      obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e (y ≫ 𝟙 X) w₀
        (hw₀.trans ((y ≫ 𝟙 X).apply_eq_imagePoint _).symm)
      obtain ⟨g, hg, -⟩ := Scheme.exists_lift_of_isStrictlyHenselian (y ≫ 𝟙 X).strictLocalizationToField
        (y ≫ 𝟙 X).fromSpecStrictLocalization e l
        (hl.trans (y ≫ 𝟙 X).toSpecStrictLocalization_fromSpecStrictLocalization.symm)
      have hp : (pullback.fst (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X) ≫ g) ≫ e =
          pullback.snd (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X) := by
        refine (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) hg).trans ?_)
        exact pullback.condition.trans (Category.comp_id _)
      have hE : Sheaf.IsConstant W.smallEtaleTopology ((etalePullback e).obj F) := Sheaf.isConstant_of_iso _ i
      let a := pullback.fst (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X) ≫ g
      have h₄ : Sheaf.IsConstant (pullback (y ≫ 𝟙 X).fromSpecStrictLocalization (𝟙 X)).smallEtaleTopology
          ((etalePullback e ⋙ etalePullback a).obj F) := Scheme.isConstant_etalePullback a ((etalePullback e).obj F)
      exact Sheaf.isConstant_congr _ ((Scheme.etalePullbackComp a e).app F ≪≫ eqToIso (by rw [hp]))
    exact restrictsBijectively_of_isConstant _ _
  exact RestrictsBijectively.of_isIso_etaleBaseChangeMap w F (.of_isIso (𝟙 X) _)

end Normal

end SGA.SGA1.ExposeXIII
