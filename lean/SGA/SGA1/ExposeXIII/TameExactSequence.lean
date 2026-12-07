/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameEtaleLocal
import SGA.SGA1.ExposeXIII.TameQuotients
import SGA.SGA1.ExposeXIII.TorsorClassesFinite

/-!
# SGA 1, Exposé XIII, 2.1.6: the exact sequence `1 → H¹(X, i_* F) → H¹_tame(U, F) → H⁰(X, R¹_tame i_* F)`

Let `U = X - Y`, where `Y` is the support of a divisor with normal crossings relative to `S`, and let `F` be a tamely ramified sheaf of groups on `U`.

* `IsTamelyRamifiedSheaf.of_etale_local_of_any`: tameness can be checked étale locally on `X`, for every sheaf of sets.
* `isTamelyRamifiedSheaf_torsor_of_isTrivialAlong`: an `F`-torsor which is trivial locally on `X` is tame.
* `mem_H1Tame_of_isTrivialAlong`, `h1TameEquiv`: the exact sequence. The classes in `H¹_tame(U, F)` which are trivial locally on `X` are the elements of `H¹(X, i_* F)`.

A class in `H¹(U, F)` is trivial locally on `X` if and only if its image in `H⁰(X, R¹i_* F)` is trivial. We use the first form.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- A sheaf is locally constant with finite values if it becomes so after a surjective étale map. -/
lemma isLocallyConstantFiniteSheaf_of_etale_surjective {T' T : Scheme.{u}} (a : T' ⟶ T) [Etale a] [Surjective a] {A : Sheaf T.smallEtaleTopology (Type u)}
    (h : Scheme.IsLocallyConstantFiniteSheaf ((etalePullback a).obj A)) : Scheme.IsLocallyConstantFiniteSheaf A := by
  intro z
  obtain ⟨z', rfl⟩ := a.surjective z
  obtain ⟨W, e, _, w, hw, E, hE, ⟨i⟩⟩ := h z'
  refine ⟨W, e ≫ a, inferInstance, w, ?_, E, hE, ⟨((Scheme.etalePullbackComp e a).app _).symm ≪≫ i⟩⟩
  rw [Scheme.Hom.comp_apply, hw]

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- Tameness can be checked étale locally, for every sheaf of sets `A` on `U`. Suppose that each point of `Y` is in the image of an étale `v : V ⟶ X`, such that the restriction of `A`
to `V` is tame. Then `A` is tame. -/
theorem IsTamelyRamifiedSheaf.of_etale_local_of_any (hY : IsNormalCrossingsSupport p Y) {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (h : ∀ x ∈ Y, ∃ (V : Scheme.{u}) (v : V ⟶ X) (_ : Etale v), x ∈ Set.range v ∧
      IsTamelyRamifiedSheaf (v ≫ p) (v ⁻¹' Y) (v ⁻¹ᵁ U) ((etalePullback (v ∣_ U)).obj A)) : IsTamelyRamifiedSheaf p Y U A := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨V, v, hv, ⟨v₀, hv₀⟩, hVt⟩ := h (pullback.fst p s y) hy.1
  -- the geometric fibres
  let Z := pullback p s
  let Z' := pullback (v ≫ p) s
  let π : Z ⟶ X := pullback.fst p s
  let π' : Z' ⟶ V := pullback.fst (v ≫ p) s
  let m : Z' ⟶ Z := pullback.lift (π' ≫ v) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hm₁ : m ≫ π = π' ≫ v := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p s = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsq : IsPullback m π' π v := by
    refine IsPullback.of_right (h₁₂ := pullback.snd p s) (h₂₂ := p) (v₁₃ := s) ?_ hm₁ (IsPullback.of_hasPullback p s).flip
    rw [hm₂]
    exact (IsPullback.of_hasPullback (v ≫ p) s).flip
  have hme : Etale m := MorphismProperty.of_isPullback hsq.flip hv
  obtain ⟨y', hy', -⟩ := Scheme.exists_preimage_of_isPullback hsq y v₀ hv₀.symm
  subst hy'
  have hmem : π' y' ∈ v ⁻¹' Y := by
    change v (π' y') ∈ Y
    rw [← Scheme.Hom.comp_apply, ← hm₁, Scheme.Hom.comp_apply]
    exact hy.1
  have hmax : IsMaximalPointOf (π' ⁻¹' (v ⁻¹' Y)) y' := by
    refine ⟨hmem, fun z hz hzy ↦ Scheme.eq_of_specializes_of_etale m hzy (hy.2 _ ?_ (hzy.map m.continuous))⟩
    change π (m z) ∈ Y
    rw [← Scheme.Hom.comp_apply, hm₁, Scheme.Hom.comp_apply]
    exact hz
  obtain ⟨hdom, hD⟩ := normalCrossingsLocalRingStatement p Y hY Ω s (m y') hy.1 hy.2
  obtain ⟨hdom', hD'⟩ := normalCrossingsLocalRingStatement (v ≫ p) _ (hY.comp_etale v) Ω s y' hmax.1 hmax.2
  let D := Z.presheaf.stalk (m y')
  let D' := Z'.presheaf.stalk y'
  let K' := FractionRing D'
  let _ : Algebra D D' := (m.stalkMap y').hom.toAlgebra
  have hloc : IsLocalHom (algebraMap D D') := inferInstanceAs (IsLocalHom (m.stalkMap y').hom)
  have hfl : Module.Flat D D' := Flat.stalkMap m y'
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hunr : Algebra.FormallyUnramified D D' := FormallyUnramified.stalkMap m y'
  have heft : Algebra.EssFiniteType D D' := LocallyOfFiniteType.stalkMap m y'
  have hmm : (maximalIdeal D).map (algebraMap D D') = maximalIdeal D' := Algebra.FormallyUnramified.map_maximalIdeal
  have hsep : Algebra.IsSeparable (ResidueField D) (ResidueField D') := inferInstance
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  have t₁ : IsScalarTower D D' K' := inferInstance
  have t₂ : IsScalarTower D K K' := .of_algebraMap_eq fun x ↦ (IsScalarTower.algebraMap_apply D D' K' x).trans (IsFractionRing.lift_algebraMap hinj x).symm
  -- the extension `K'` of `K` is finite and separable
  have h₁ : Algebra.FormallyUnramified D' K' := .of_isLocalization (nonZeroDivisors D')
  have h₂ : Algebra.FormallyUnramified D K' := .comp D D' K'
  have h₃ : Algebra.FormallyUnramified K K' := .of_restrictScalars D K K'
  have h₄ : Algebra.EssFiniteType D' K' := .of_isLocalization K' (nonZeroDivisors D')
  have h₅ : Algebra.EssFiniteType D K' := .comp D D' K'
  have h₆ : Algebra.EssFiniteType K K' := .of_comp D K K'
  have h₇ : Module.Finite K K' := Algebra.FormallyUnramified.finite_of_free K K'
  have h₈ : Algebra.IsSeparable K K' := (Algebra.FormallyUnramified.iff_isSeparable K K').1 h₃
  have h₉ : Algebra.Etale K K' := ⟨Algebra.FormallyEtale.of_isSeparable K K', Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  -- the map from `Spec K'` to `V`
  let a : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  have hae : Etale a := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h₉)
  have has : Surjective a := ⟨fun z ↦ ⟨closedPoint K', Subsingleton.elim (α := ↥(Spec (.of K))) _ _⟩⟩
  let q : Spec (.of K') ⟶ V := Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Z'.fromSpecStalk y' ≫ π'
  have hq : q ≫ v = a ≫ κ ≫ U.ι := by
    have h₁ : a ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) = Spec.map (CommRingCat.ofHom (algebraMap D' K')) ≫ Spec.map (m.stalkMap y') := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext ?_)
      exact (IsScalarTower.algebraMap_eq D K K').symm.trans (IsScalarTower.algebraMap_eq D D' K')
    have h₂ : Spec.map (m.stalkMap y') ≫ Z.fromSpecStalk (m y') = Z'.fromSpecStalk y' ≫ m := Scheme.SpecMap_stalkMap_fromSpecStalk _
    rw [hκ, reassoc_of% h₁, reassoc_of% h₂, Category.assoc, Category.assoc, ← hm₁]
  have hr : Set.range q ⊆ Set.range (v ⁻¹ᵁ U).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change v (q w) ∈ U
    have h₁ : (q ≫ v) w = U.ι (κ (a w)) := by
      rw [hq]
      exact (Scheme.Hom.comp_apply a (κ ≫ U.ι) w).trans (Scheme.Hom.comp_apply κ U.ι (a w))
    rw [← Scheme.Hom.comp_apply, h₁]
    exact (κ (a w)).2
  let κ' : Spec (.of K') ⟶ (v ⁻¹ᵁ U : Scheme.{u}) := IsOpenImmersion.lift (v ⁻¹ᵁ U).ι q hr
  have hκ' : κ' ≫ (v ⁻¹ᵁ U).ι = q := IsOpenImmersion.lift_fac _ _ _
  have hA' : IsTameAtPoint D' K' ((etalePullback κ').obj ((etalePullback (v ∣_ U)).obj A)) := hVt Ω s y' hmax K' κ' hκ'
  obtain ⟨L', _, _, _, _, _, hL', ⟨i'⟩⟩ := id hA'
  have hc : κ' ≫ v ∣_ U = a ≫ κ := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, reassoc_of% hκ', hq]
  let e₁ : (etalePullback a).obj ((etalePullback κ).obj A) ≅ (etalePullback κ').obj ((etalePullback (v ∣_ U)).obj A) :=
    (Scheme.etalePullbackComp a κ).app A ≪≫ eqToIso (by rw [hc]) ≪≫ ((Scheme.etalePullbackComp κ' (v ∣_ U)).app A).symm
  -- the sheaf on `Spec K` is locally constant
  obtain ⟨W', ⟨eW'⟩⟩ := hA'.exists_fEt
  have hWf : IsFinite (fEtToEtale W').hom := W'.prop.1
  have hlc : Scheme.IsLocallyConstantFiniteSheaf ((etalePullback κ).obj A) :=
    isLocallyConstantFiniteSheaf_of_etale_surjective a ((Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtToEtale W')).of_iso (eW' ≪≫ e₁.symm))
  -- the algebra of `A` over `K`
  obtain ⟨W, hW, ⟨eW⟩⟩ := exists_etaleYoneda_iso hlc
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso W
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  let i : ((etalePullback κ).obj A).obj ≅ yoneda.obj (etaleSpec K L) := (sheafToPresheaf _ _).mapIso (eW.symm ≪≫ (etaleYoneda _).mapIso j)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ⟨i⟩⟩
  refine IsTameAlgebra.of_baseChange (R' := D') (K' := K') hmm ?_
  -- over `K'`, the two algebras represent the same sheaf
  obtain ⟨j'⟩ := nonempty_etalePullback_etaleSpec_iso (K' := K') i
  exact isTameAlgebra_of_jointlyMono D' (n := 1) (A := fun _ ↦ (etalePullback κ').obj ((etalePullback (v ∣_ U)).obj A)) (θ := fun _ ↦ e₁.hom)
    (fun T f g hfg ↦ (cancel_mono e₁.hom).1 (hfg 0)) (fun _ ↦ ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hL', ⟨i'⟩⟩) j'

section Torsors

variable {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A section of a torsor over an étale `W` identifies the torsor with the group on `W`. -/
noncomputable def torsorRestrictIso {Z : Scheme.{u}} {G : Z.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf Z.smallEtaleTopology (G ⋙ forget GrpCat))
    (P : Torsor Z.smallEtaleTopology G) {W : Scheme.{u}} (w : W ⟶ Z) [Etale w] (r : P.obj.obj (op (Scheme.Etale.mk w))) :
    (Scheme.etaleRestrict w).obj (groupSheaf hG) ≅ (Scheme.etaleRestrict w).obj P.toSheaf :=
  let c (T : W.Etale) : (Scheme.Etale.map w).obj T ⟶ Scheme.Etale.mk w := MorphismProperty.Over.homMk T.hom rfl
  let rT (T : W.Etale) : P.obj.obj (op ((Scheme.Etale.map w).obj T)) := P.obj.map (c T).op r
  Torsor.sheafIsoOfEquiv (fun T ↦ Equiv.ofBijective (fun g : G.obj (op ((Scheme.Etale.map w).obj T)) ↦ P.smul _ g (rT T))
    ⟨fun _ _ h ↦ P.smul_left_injective (rT T) h, fun x ↦ ⟨P.diff (rT T) x, P.diff_smul _ _⟩⟩) fun T T' f g ↦ by
      have hc : (Scheme.Etale.map w).map f ≫ c T = c T' := MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f)
      have hr : rT T' = P.obj.map ((Scheme.Etale.map w).map f).op (rT T) := by
        change P.obj.map (c T').op r = P.obj.map _ (P.obj.map (c T).op r)
        rw [← hc, op_comp, Functor.map_comp_apply]
      change P.smul _ (G.map ((Scheme.Etale.map w).map f).op g) (rT T') = P.obj.map ((Scheme.Etale.map w).map f).op (P.smul _ g (rT T))
      rw [P.map_smul, hr]

/-- **XIII 2.1.6**, the main point: let `F` be a tamely ramified sheaf of groups on `U`. An `F`-torsor on `U` which is trivial locally on `X` is tamely ramified. -/
theorem isTamelyRamifiedSheaf_torsor_of_isTrivialAlong (hY : IsNormalCrossingsSupport p Y)
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) (hFt : IsTamelyRamifiedSheaf p Y U (groupSheaf hF))
    {R : Torsor (U : Scheme.{u}).smallEtaleTopology F} (hR : IsTrivialAlong U.ι R) : IsTamelyRamifiedSheaf p Y U R.toSheaf := by
  refine IsTamelyRamifiedSheaf.of_etale_local_of_any hY fun x _ ↦ ?_
  obtain ⟨W, w, hw, ⟨r⟩⟩ := hR x
  have hWe : Etale W.hom := W.prop
  let v : W.left ⟶ X := W.hom
  refine ⟨W.left, v, hWe, ⟨w, hw⟩, ?_⟩
  -- the section over `v⁻¹(U)`
  let V : Scheme.{u} := v ⁻¹ᵁ U
  let c : V ⟶ U := v ∣_ U
  have hce : Etale c := inferInstance
  let m : Scheme.Etale.mk c ⟶ (Scheme.Etale.pullback U.ι).obj W := MorphismProperty.Over.homMk (pullback.lift (v ⁻¹ᵁ U).ι c (morphismRestrict_ι v U).symm)
    (pullback.lift_snd _ _ _)
  let e := torsorRestrictIso hF R c (R.obj.map m.op r)
  let e' : (etalePullback c).obj (groupSheaf hF) ≅ (etalePullback c).obj R.toSheaf :=
    (Scheme.etalePullbackIsoRestrict c).app _ ≪≫ e ≪≫ ((Scheme.etalePullbackIsoRestrict c).app _).symm
  have hVU : c ≫ U.ι = (v ⁻¹ᵁ U).ι ≫ v ≫ 𝟙 X := by rw [Category.comp_id]; exact morphismRestrict_ι v U
  have h₁ := ((isTameOn_ι_iff hY).2 hFt).of_isPullback_of_etale hY (p₁ := p) (t := 𝟙 S) (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) p p (𝟙 S)) v
    (i' := (v ⁻¹ᵁ U).ι) c hVU
  exact ((isTameOn_ι_iff (hY.comp_etale v)).1 h₁).of_iso e'

/-- **XIII 2.1.6**: the image of `H¹(X, i_* F)` in `H¹(U, F)` lies in `H¹_tame(U, F)`. -/
theorem mem_H1Tame_of_isTrivialAlong (hY : IsNormalCrossingsSupport p Y) (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (hFt : IsTamelyRamifiedSheaf p Y U (groupSheaf hF)) {R : Torsor (U : Scheme.{u}).smallEtaleTopology F} (hR : IsTrivialAlong U.ι R) : R.class ∈ H1Tame p Y U F :=
  ⟨R, rfl, isTamelyRamifiedSheaf_torsor_of_isTrivialAlong hY hF hFt hR⟩

end Torsors

section Leray

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

variable {f} in
/-- A torsor which is trivial locally on `Y` stays so under isomorphisms. -/
lemma IsTrivialAlong.of_iso {R R' : Torsor X.smallEtaleTopology F} (h : IsTrivialAlong f R) (i : R ≅ R') : IsTrivialAlong f R' := fun y ↦ by
  obtain ⟨W, w, hw, ⟨r⟩⟩ := h y
  exact ⟨W, w, hw, ⟨i.hom.hom.app _ r⟩⟩

variable {f} in
lemma isTrivialAlong_of_isLocallyTrivialAlong {R : Torsor X.smallEtaleTopology F} (h : R.IsLocallyTrivialAlong Y.smallEtaleTopology (Scheme.Etale.pullback f)) :
    IsTrivialAlong f R := fun y ↦ by
  obtain ⟨W, a, w, hr, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (h (Scheme.Etale.top Y)) y
  refine ⟨W, w, ?_, hr⟩
  have h₁ : a.left = W.hom := (Category.comp_id a.left).symm.trans (MorphismProperty.Over.w a)
  exact congr($h₁.symm w).trans hw

/-- A map between the restrictions of two torsors to the final object gives a map of torsors. -/
noncomputable def torsorHomOfOverTop {P Q : Torsor X.smallEtaleTopology F} (φ : P.over (Scheme.Etale.top X) ⟶ Q.over (Scheme.Etale.top X)) : P ⟶ Q where
  hom :=
    { app W := φ.hom.app (op (Over.mk ((Scheme.Etale.isTerminalTop X).from W.unop)))
      naturality W W' f := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact Torsor.over_hom_app_naturality φ (Over.homMk f.unop ((Scheme.Etale.isTerminalTop X).hom_ext _ _) :
          Over.mk ((Scheme.Etale.isTerminalTop X).from W'.unop) ⟶ Over.mk ((Scheme.Etale.isTerminalTop X).from W.unop)) x }
  map_smul W g x := φ.map_smul (op (Over.mk ((Scheme.Etale.isTerminalTop X).from W.unop))) g x

/-- The classes in `H¹(X, F)` which are trivial locally on `Y`. -/
def locallyTrivialClasses (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) : Set (H1 X.smallEtaleTopology F) :=
  {c | ∃ R : Torsor X.smallEtaleTopology F, R.class = c ∧ IsTrivialAlong f R}

variable {f} in
/-- The direct image of a torsor which is trivial locally on `Y`. -/
noncomputable def pushTorsor {R : Torsor X.smallEtaleTopology F} (hR : IsTrivialAlong f R) : Torsor Y.smallEtaleTopology (pushforwardGroup f F) :=
  R.pushforward (Scheme.Etale.pullback f) (Iso.refl (pushforwardGroup f F)) hR.isLocallyTrivialAlong

variable {f} in
/-- Two torsors which are trivial locally on `Y` are isomorphic if and only if their direct images are. -/
theorem nonempty_pushTorsor_iso_iff {R R' : Torsor X.smallEtaleTopology F} (hR : IsTrivialAlong f R) (hR' : IsTrivialAlong f R') :
    Nonempty (pushTorsor hR ≅ pushTorsor hR') ↔ Nonempty (R ≅ R') := by
  constructor
  · rintro ⟨e⟩
    let σ := Torsor.homShrink _ _ (Scheme.Etale.top Y) (Torsor.overIso e (Scheme.Etale.top Y)).hom
    obtain ⟨τ, -⟩ := (Torsor.bijective_homPushforwardHom_app (Scheme.Etale.pullback f) (Iso.refl (pushforwardGroup f F)) R R'
      hR.isLocallyTrivialAlong hR'.isLocallyTrivialAlong (Scheme.Etale.top Y)).2 σ
    let τ' := (Torsor.homSheaf R R').obj.map (Scheme.Etale.pullbackTopIso f).inv.op τ
    exact ⟨asIso (torsorHomOfOverTop (Torsor.homSheafEquiv R R' (Scheme.Etale.top X) τ'))⟩
  · rintro ⟨e⟩
    exact ⟨asIso
      { hom := Functor.whiskerLeft (Scheme.Etale.pullback f).op e.hom.hom
        map_smul := fun U g x ↦ e.hom.map_smul _ g x }⟩

/-- **SGA 4 XII 3.2**, in terms of classes: `H¹(Y, f_* F)` is the set of classes in `H¹(X, F)` which are trivial locally on `Y`, that is the kernel of
`H¹(X, F) ⟶ H⁰(Y, R¹f_* F)`. -/
noncomputable def h1PushforwardEquiv (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) :
    locallyTrivialClasses f F ≃ H1 Y.smallEtaleTopology (pushforwardGroup f F) :=
  Equiv.ofBijective (fun c ↦ (pushTorsor c.2.choose_spec.2).class) ⟨fun c c' h ↦ by
    have h₁ := (nonempty_pushTorsor_iso_iff c.2.choose_spec.2 c'.2.choose_spec.2).1 ((Torsor.class_eq_class_iff _ _).1 h)
    refine Subtype.ext ?_
    rw [← c.2.choose_spec.1, ← c'.2.choose_spec.1]
    exact (Torsor.class_eq_class_iff _ _).2 h₁, fun c ↦ by
    obtain ⟨Q, rfl⟩ := H1.mk_surjective c
    obtain ⟨W, hW, hQ⟩ := Scheme.exists_etale_trivialization Q
    obtain ⟨R, hR, ⟨i⟩⟩ := Torsor.exists_pushforward_iso (Scheme.Etale.pullback f) (Iso.refl (pushforwardGroup f F)) hF Q hW (fun y ↦ (hQ y).some)
      (Scheme.coversTop_etalePullback hW f)
    have hR' := isTrivialAlong_of_isLocallyTrivialAlong hR
    refine ⟨⟨R.class, R, rfl, hR'⟩, (Torsor.class_eq_class_iff _ _).2 ?_⟩
    have h₁ : ∃ R₁ : Torsor X.smallEtaleTopology F, R₁.class = R.class ∧ IsTrivialAlong f R₁ := ⟨R, rfl, hR'⟩
    obtain ⟨j⟩ := (nonempty_pushTorsor_iso_iff h₁.choose_spec.2 hR').2 ((Torsor.class_eq_class_iff _ _).1 h₁.choose_spec.1)
    exact ⟨j ≪≫ i⟩⟩

/-- The class which belongs to a torsor `R` is the class of its direct image. -/
theorem h1PushforwardEquiv_class (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {R : Torsor X.smallEtaleTopology F} (hR : IsTrivialAlong f R) :
    h1PushforwardEquiv f hF ⟨R.class, R, rfl, hR⟩ = (pushTorsor hR).class := by
  have h₁ : ∃ R₁ : Torsor X.smallEtaleTopology F, R₁.class = R.class ∧ IsTrivialAlong f R₁ := ⟨R, rfl, hR⟩
  exact (Torsor.class_eq_class_iff _ _).2 ((nonempty_pushTorsor_iso_iff h₁.choose_spec.2 hR).2 ((Torsor.class_eq_class_iff _ _).1 h₁.choose_spec.1))

end Leray

variable {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- **XIII 2.1.6**, the first exact sequence: for a tamely ramified sheaf of groups `F` on `U`, the set `H¹(X, i_* F)` is the set of the classes in `H¹_tame(U, F)` which are trivial
locally on `X`, that is the kernel of `H¹_tame(U, F) ⟶ H⁰(X, R¹_tame i_* F)`. (The second sequence of SGA comes from this one, for `X ×_T T'` with `T'` étale over `T`.) -/
noncomputable def h1TameEquiv (hY : IsNormalCrossingsSupport p Y) (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (hFt : IsTamelyRamifiedSheaf p Y U (groupSheaf hF)) :
    {c : H1Tame p Y U F // c.1 ∈ locallyTrivialClasses U.ι F} ≃ H1 X.smallEtaleTopology (pushforwardGroup U.ι F) :=
  (Equiv.subtypeSubtypeEquivSubtype (p := fun c ↦ c ∈ H1Tame p Y U F) (q := fun c ↦ c ∈ locallyTrivialClasses U.ι F) (by
    rintro _ ⟨R, rfl, hR⟩
    exact mem_H1Tame_of_isTrivialAlong hY hF hFt hR)).trans (h1PushforwardEquiv U.ι hF)

end SGA.SGA1.ExposeXIII
