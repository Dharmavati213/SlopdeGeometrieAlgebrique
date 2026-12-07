/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.RadicialSection
import SGA.SGA1.ExposeX.SpecializationProper
import SGA.SGA1.ExposeX.RestrictionFullyFaithful
import SGA.SGA1.ExposeX.TameLiftingReduction
import SGA.SGA1.ExposeXIII.TameKummerConverse
import SGA.Foundations.HenselizationNoetherian

/-!
# SGA 1, Exposé X, 2.3–2.4: the specialization map itself

Let `f : X ⟶ Y` be proper with geometrically connected fibres, `Y` locally noetherian, and `b₀`, `b₁`
geometric points of `Y` such that the point of `b₀` lies in the closure of the point of `b₁`.

Let `A` be the strict localization of `Y` at `b₀`, and `X' = X ×_Y Spec A`. Then:

* the étale coverings of `X'` and of the geometric fibre `X_{b₀}` are the same
  (`isEquivalence_pullback_of_isStrictlyHenselian`), so `π₁(X_{b₀}) ≅ π₁(X')`;
* `b₁` lifts to a geometric point of `Spec A` (`exists_specializationLift`).

So a lift of `b₁`, and a class of paths in `X'`, define a map `π₁(X_{b₁}) → π₁(X_{b₀})`: the
specialization map (`specializationMap`). Another class of paths changes it by an inner automorphism of
`π₁(X_{b₀})` (`exists_specializationMap_eq_conj`). If `f` is separable, it is surjective
(`surjective_specializationMap`). `exists_specializationMap` puts this together.

SGA uses the completion of the local ring of `Y` at `y₀`, in place of `A`. Then the class of paths lives
over a scheme whose fundamental group is bigger, and the map is determined up to inner automorphisms of
this bigger group. This is X.2.3, over a complete local base (`existsUnique_specializationHom`). Over the
strict localization the only choice, besides the class of paths, is the lift of `b₁`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory IsLocalRing

-- The statements of one section have the same hypotheses; some of them do not need all.
set_option linter.unusedSectionVars false

namespace SGA.SGA1.ExposeX

section Equivalence

/-- A scheme which is proper over a connected scheme, with geometrically connected fibres, is
connected. -/
lemma connectedSpace_of_geometricallyConnected {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [GeometricallyConnected f] [ConnectedSpace Y] : ConnectedSpace X :=
  ExposeIX.connectedSpace_of_universally_isQuotientMap f
    (ExposeIX.universally_isQuotientMap_of_universallyClosed f)

/-- Base change of étale coverings along a faithfully flat, quasi-compact, radicial and universally
closed morphism is an equivalence (IX.4.10). -/
theorem isEquivalence_fetPullback_of_flat {T S : Scheme.{u}} (g : T ⟶ S) [Flat g] [QuasiCompact g]
    [Surjective g] [UniversallyInjective g] [UniversallyClosed g] :
    (FEt.pullback g).IsEquivalence :=
  have : (FEt.pullback g).EssSurj := ExposeIX.essSurj_fetPullback_of_flat g
  have : (FEt.pullback g).Faithful := ExposeIX.faithful_pullback_of_surjective g
  have : (FEt.pullback g).Full :=
    ExposeIX.full_overPullback_of_exists g _ fun _ _ p q _ hq φ' hφ ↦
      have : Etale q := hq.2
      (ExposeIX.existsUnique_hom_of_universallyInjective g p q φ' hφ).exists
  { }

/-- X.1.8 over a separably closed field: if `X` is proper and geometrically connected over a
separably closed field `k`, and `K` is an algebraically closed extension of `k`, the étale coverings
of `X` and of `X ⊗_k K` are the same. -/
theorem isEquivalence_pullback_of_isSepClosed (k K : Type u) [Field k] [IsSepClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    [GeometricallyConnected s] :
    (FEt.pullback (pullback.fst s
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))).IsEquivalence := by
  let kb := AlgebraicClosure k
  let ψ : kb →ₐ[k] K := IsAlgClosed.lift
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower k kb K := .of_algebraMap_eq' ψ.comp_algebraMap.symm
  let σ := Spec.map (CommRingCat.ofHom (algebraMap k kb))
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap kb K))
  have hσ : ρ ≫ σ = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  -- the radicial extension `kb` of `k`
  have hpb := IsPullback.of_hasPullback s σ
  have : IsPurelyInseparable k kb := inferInstance
  have : UniversallyInjective σ := ExposeIX.universallyInjective_specMap_of_isPurelyInseparable k kb
  have : Flat σ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsIntegralHom σ :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : Surjective σ := ⟨fun x ↦ ⟨Classical.arbitrary (Spec (.of kb)), Subsingleton.elim _ _⟩⟩
  have : UniversallyInjective (pullback.fst s σ) := MorphismProperty.of_isPullback hpb.flip ‹_›
  have : Flat (pullback.fst s σ) := MorphismProperty.of_isPullback hpb.flip ‹_›
  have : IsIntegralHom (pullback.fst s σ) := MorphismProperty.of_isPullback hpb.flip ‹_›
  have : Surjective (pullback.fst s σ) := MorphismProperty.of_isPullback hpb.flip ‹_›
  have h₁ : (FEt.pullback (pullback.fst s σ)).IsEquivalence := isEquivalence_fetPullback_of_flat _
  -- the extension `K` of `kb`
  have : ConnectedSpace ↥(pullback s σ) :=
    GeometricallyConnected.geometrically_connectedSpace (f := s) σ _ _ hpb
  have h₂ := baseChangeAlgClosedStatement kb K (pullback.snd s σ)
  let e : pullback (pullback.snd s σ) ρ ≅
      pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    pullbackLeftPullbackSndIso s σ ρ ≪≫ pullback.congrHom rfl hσ
  have he : e.inv ≫ pullback.fst (pullback.snd s σ) ρ ≫ pullback.fst s σ = pullback.fst s _ := by
    rw [Iso.inv_comp_eq]
    simp only [e, Iso.trans_hom, Category.assoc]
    rw [pullback.congrHom_hom]
    have h := pullbackLeftPullbackSndIso_hom_fst s σ ρ
    refine h.symm.trans ?_
    congr 1
    exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
  rw [← he]
  have : (FEt.pullback (pullback.fst (pullback.snd s σ) ρ ≫ pullback.fst s σ)).IsEquivalence :=
    ExposeV.FEt.isEquivalence_pullback_comp _ _
  exact ExposeV.FEt.isEquivalence_pullback_comp _ _

/-- X.2.1 over a strictly henselian local ring `A`, for the geometric closed fibre: if `F : X ⟶ Spec A`
is proper with geometrically connected fibres and `t : Spec Ω ⟶ Spec A` is a geometric point over the
closed point, `Ω` algebraically closed, the étale coverings of `X` and of `X_t` are the same. -/
theorem isEquivalence_pullback_of_isStrictlyHenselian {A : CommRingCat.{u}} [IsStrictlyHenselian A]
    {X X₀ : Scheme.{u}} {F : X ⟶ Spec A} [IsProper F] [GeometricallyConnected F] {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] {τ : A ⟶ .of Ω} [IsLocalHom τ.hom] {m : X₀ ⟶ X}
    {p : X₀ ⟶ Spec (.of Ω)} (h : IsPullback m p F (Spec.map τ)) :
    (FEt.pullback m).IsEquivalence := by
  let k := ResidueField A
  let r : Spec (.of k) ⟶ Spec A := Spec.map (CommRingCat.ofHom (residue A))
  let τ' : k →+* Ω := IsLocalRing.ResidueField.lift τ.hom
  let := τ'.toAlgebra
  let ρ : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  have hτ : ρ ≫ r = Spec.map τ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
  have h₁ : (FEt.pullback (pullback.fst F r)).IsEquivalence :=
    ExposeIX.isEquivalence_pullback_closedFibre_of_henselianLocalRing A X F
  have h₂ := isEquivalence_pullback_of_isSepClosed k Ω (pullback.snd F r)
  rw [← hτ] at h
  let l : X₀ ⟶ pullback F r := pullback.lift m (p ≫ ρ) (by rw [h.w, Category.assoc])
  have hl₁ : l ≫ pullback.fst F r = m := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd F r = p ≫ ρ := pullback.lift_snd _ _ _
  have hl : IsPullback l p (pullback.snd F r) ρ :=
    IsPullback.of_right (h₁₂ := pullback.fst F r) (h₂₂ := r) (v₁₃ := F) (by rwa [hl₁]) hl₂
      (IsPullback.of_hasPullback F r)
  let e : X₀ ≅ pullback (pullback.snd F r) ρ := hl.isoPullback
  have he : e.hom ≫ pullback.fst (pullback.snd F r) ρ = l := hl.isoPullback_hom_fst
  have h₃ : (FEt.pullback l).IsEquivalence := by
    rw [← he]
    exact ExposeV.FEt.isEquivalence_pullback_comp _ _
  rw [← hl₁]
  exact ExposeV.FEt.isEquivalence_pullback_comp _ _

end Equivalence

section StrictlyHenselian

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X X₀ X₁ : Scheme.{u}} {F : X ⟶ Spec A}
  [IsProper F] [GeometricallyConnected F] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {τ : A ⟶ .of Ω}
  [IsLocalHom τ.hom] {m₀ : X₀ ⟶ X} {p₀ : X₀ ⟶ Spec (.of Ω)} (h₀ : IsPullback m₀ p₀ F (Spec.map τ))
  (m₁ : X₁ ⟶ X) {K₀ K₁ : Type u} [Field K₀] [IsSepClosed K₀] [Field K₁] [IsSepClosed K₁]
  (a₀ : Spec (.of K₀) ⟶ X₀) (a₁ : Spec (.of K₁) ⟶ X₁)
  (φ : ExposeV.FEt.fiber K₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber K₀ (a₀ ≫ m₀))

include h₀ in
omit [IsSepClosed K₀] in
/-- `π₁(X_t) ≅ π₁(X)` over a strictly henselian local ring. -/
theorem bijective_map_of_isStrictlyHenselian :
    Function.Bijective (ExposeV.etaleFundamentalGroup.map K₀ m₀ a₀) :=
  have := isEquivalence_pullback_of_isStrictlyHenselian h₀
  ExposeV.autMap_bijective _ _

/-- The specialization map over a strictly henselian local ring: from the fundamental group of any
`X`-scheme `X₁` (for instance a geometric fibre) to that of the geometric closed fibre. It depends on
a class of paths `φ` in `X`. -/
noncomputable def henselianSpecializationMap :
    ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀ :=
  ((MulEquiv.ofBijective _ (bijective_map_of_isStrictlyHenselian h₀ a₀)).symm.toMonoidHom.comp
    φ.conjAut.toMonoidHom).comp (ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁)

omit [IsSepClosed K₀] [IsSepClosed K₁] in
/-- The property which determines the specialization map. -/
theorem map_henselianSpecializationMap (σ : ExposeV.etaleFundamentalGroup K₁ a₁) :
    ExposeV.etaleFundamentalGroup.map K₀ m₀ a₀ (henselianSpecializationMap h₀ m₁ a₀ a₁ φ σ) =
      φ.conjAut (ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁ σ) :=
  (MulEquiv.ofBijective _ (bijective_map_of_isStrictlyHenselian h₀ a₀)).apply_symm_apply _

omit [IsSepClosed K₀] [IsSepClosed K₁] in
theorem eq_henselianSpecializationMap
    (s : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀)
    (hs : ∀ σ, ExposeV.etaleFundamentalGroup.map K₀ m₀ a₀ (s σ) =
      φ.conjAut (ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁ σ)) :
    s = henselianSpecializationMap h₀ m₁ a₀ a₁ φ :=
  MonoidHom.ext fun σ ↦ (bijective_map_of_isStrictlyHenselian h₀ a₀).1 <|
    (hs σ).trans (map_henselianSpecializationMap h₀ m₁ a₀ a₁ φ σ).symm

omit [IsSepClosed K₀] [IsSepClosed K₁] in
theorem continuous_henselianSpecializationMap :
    Continuous (henselianSpecializationMap h₀ m₁ a₀ a₁ φ) := by
  have hi : Topology.IsEmbedding (ExposeV.etaleFundamentalGroup.map K₀ m₀ a₀) :=
    ((ExposeV.etaleFundamentalGroup.continuous_map _ _ _).isClosedEmbedding
      (bijective_map_of_isStrictlyHenselian h₀ a₀).1).isEmbedding
  rw [hi.continuous_iff]
  have : (ExposeV.etaleFundamentalGroup.map K₀ m₀ a₀ ∘ henselianSpecializationMap h₀ m₁ a₀ a₁ φ) =
      φ.conjAut ∘ ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁ :=
    funext (map_henselianSpecializationMap h₀ m₁ a₀ a₁ φ)
  rw [this]
  exact (ExposeV.continuous_conjAut φ).comp (ExposeV.etaleFundamentalGroup.continuous_map _ _ _)

omit [IsSepClosed K₀] [IsSepClosed K₁] in
/-- Another class of paths changes the specialization map by an inner automorphism. -/
theorem exists_henselianSpecializationMap_eq_conj
    (ψ : ExposeV.FEt.fiber K₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber K₀ (a₀ ≫ m₀)) :
    ∃ c : ExposeV.etaleFundamentalGroup K₀ a₀, ∀ σ,
      henselianSpecializationMap h₀ m₁ a₀ a₁ ψ σ =
        c * henselianSpecializationMap h₀ m₁ a₀ a₁ φ σ * c⁻¹ := by
  have hb := bijective_map_of_isStrictlyHenselian h₀ a₀
  let δ : ExposeV.etaleFundamentalGroup K₀ (a₀ ≫ m₀) := φ.symm ≪≫ ψ
  have hδ (τ : ExposeV.etaleFundamentalGroup K₁ (a₁ ≫ m₁)) :
      ψ.conjAut τ = δ * φ.conjAut τ * δ⁻¹ := by
    refine Iso.ext ?_
    change ψ.inv ≫ τ.hom ≫ ψ.hom =
      (φ.symm ≪≫ ψ).inv ≫ (φ.inv ≫ τ.hom ≫ φ.hom) ≫ (φ.symm ≪≫ ψ).hom
    simp
  obtain ⟨c, hc⟩ := hb.2 δ
  refine ⟨c, fun σ ↦ hb.1 ?_⟩
  rw [map_mul, map_mul, map_inv, map_henselianSpecializationMap, map_henselianSpecializationMap, hc,
    hδ]

/-- If `F` is separable and `A` is noetherian, the specialization map from any geometric fibre is
surjective. -/
theorem surjective_henselianSpecializationMap [IsNoetherianRing A] [IsSeparable F] {Ω₁ : Type u}
    [Field Ω₁] [IsAlgClosed Ω₁] {β : Spec (.of Ω₁) ⟶ Spec A} {p₁ : X₁ ⟶ Spec (.of Ω₁)}
    (h₁ : IsPullback m₁ p₁ F β) : Function.Surjective (henselianSpecializationMap h₀ m₁ a₀ a₁ φ) := by
  have : ConnectedSpace ↥(Spec A) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have hF := ExposeXIII.isIso_app_of_geometricallyConnected F
  have hs : Function.Surjective (ExposeV.etaleFundamentalGroup.map K₁ m₁ a₁) := by
    obtain ⟨inst, hβ⟩ := exists_eq_geometricPointOf Ω₁ β
    generalize β (closedPoint Ω₁) = y at inst hβ
    subst hβ
    let e : X₁ ≅ pullback F (geometricPointOf y Ω₁) := h₁.isoPullback
    have he : e.hom ≫ pullback.fst F (geometricPointOf y Ω₁) = m₁ := h₁.isoPullback_hom_fst
    let j := pullback.fst F (geometricPointOf y Ω₁)
    have : ConnectedSpace ↥(pullback F (geometricPointOf y Ω₁)) :=
      GeometricallyConnected.geometrically_connectedSpace (f := F) (geometricPointOf y Ω₁) _ _
        (IsPullback.of_hasPullback F _)
    have : ConnectedSpace X₁ := GeometricallyConnected.geometrically_connectedSpace (f := F)
      (geometricPointOf y Ω₁) _ _ h₁
    have : ConnectedSpace X := connectedSpace_of_geometricallyConnected F
    -- `π₁(X_b) → π₁(X)` is surjective, because `π₁(Spec A)` is trivial
    have hj : Function.Surjective (ExposeV.etaleFundamentalGroup.map K₁ j (a₁ ≫ e.hom)) := by
      intro g
      refine ker_map_le_range_map_geometricPointOf F hF y Ω₁ K₁ (a₁ ≫ e.hom)
        (MonoidHom.mem_ker.mpr ?_)
      have h₁ := (isStrictlyHenselian_iff A).1 ‹_›
      have := h₁.1
      have := h₁.2
      exact ExposeV.aut_eq_one_of_forall_iso_sigma_terminal _
        (ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing A) _
    have hjc : PreservesIsConnected (FEt.pullback j) := by
      have : FiberFunctor (FEt.pullback j ⋙ ExposeV.FEt.fiber K₁ (a₁ ≫ e.hom)) :=
        ExposeV.fiberFunctor_of_iso (ExposeV.FEt.pullbackFiberIso K₁ j (a₁ ≫ e.hom)).symm
      refine ExposeIX.preservesIsConnected_of_surjective _ (ExposeV.FEt.fiber K₁ (a₁ ≫ e.hom)) ?_
      have hj' : Function.Surjective (ExposeV.autMap (FEt.pullback j)
        (ExposeV.FEt.pullbackFiberIso K₁ j (a₁ ≫ e.hom))) := hj
      rw [ExposeIX.autMap_eq_conjAut_comp, MonoidHom.coe_comp] at hj'
      exact hj'.of_comp_left (MulEquiv.injective _)
    have hec : PreservesIsConnected (FEt.pullback e.hom) := preservesIsConnected_pullback_of_full _
    let ρ : FEt.pullback (e.hom ≫ j) ≅ FEt.pullback j ⋙ FEt.pullback e.hom :=
      MorphismProperty.Over.pullbackComp e.hom j
    have hm : PreservesIsConnected (FEt.pullback m₁) := by
      rw [← he]
      refine ⟨fun {Z} _ ↦ ?_⟩
      have h₂ : PreGaloisCategory.IsConnected ((FEt.pullback j).obj Z) := PreservesIsConnected.preserves
      have h₃ : PreGaloisCategory.IsConnected ((FEt.pullback e.hom).obj ((FEt.pullback j).obj Z)) :=
        PreservesIsConnected.preserves
      exact @ExposeV.isConnected_of_iso _ _ _ _ (ρ.app Z).symm h₃
    exact ExposeV.autMap_surjective _ _ fun _ _ ↦ PreservesIsConnected.preserves
  intro x
  obtain ⟨y, hy⟩ := (φ.conjAut.surjective.comp hs)
    (ExposeV.etaleFundamentalGroup.map K₀ m₀ a₀ x)
  refine ⟨y, (bijective_map_of_isStrictlyHenselian h₀ a₀).1 ?_⟩
  rw [map_henselianSpecializationMap]
  exact hy

end StrictlyHenselian

section Base

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω₀ Ω₁ : Type u} [Field Ω₀] [IsAlgClosed Ω₀]
  [Field Ω₁] [IsAlgClosed Ω₁] (b₀ : Spec (.of Ω₀) ⟶ Y) (b₁ : Spec (.of Ω₁) ⟶ Y)

/-- The base change of `X` to the strict localization of `Y` at `b₀`. -/
noncomputable abbrev strictLocalizationScheme : Scheme.{u} := pullback f b₀.fromSpecStrictLocalization

/-- The projection of `X ×_Y Spec A` to `Spec A`, where `A` is the strict localization. -/
noncomputable abbrev strictLocalizationMap : strictLocalizationScheme f b₀ ⟶ Spec b₀.strictLocalization :=
  pullback.snd f b₀.fromSpecStrictLocalization

variable {b₁} in
/-- For a lift `β` of `b₁` to the strict localization of `Y` at `b₀`: the map from the geometric
fibre `X_{b₁}` to `X ×_Y Spec A`. -/
noncomputable def fibreToStrictLocalization (β : Spec (.of Ω₁) ⟶ Spec b₀.strictLocalization)
    (hβ : β ≫ b₀.fromSpecStrictLocalization = b₁) : pullback f b₁ ⟶ strictLocalizationScheme f b₀ :=
  pullback.lift (pullback.fst f b₁) (pullback.snd f b₁ ≫ β)
    (by rw [Category.assoc, hβ, pullback.condition])

variable {b₁} in
omit [IsAlgClosed Ω₀] [IsAlgClosed Ω₁] in
lemma isPullback_fibreToStrictLocalization (β : Spec (.of Ω₁) ⟶ Spec b₀.strictLocalization)
    (hβ : β ≫ b₀.fromSpecStrictLocalization = b₁) :
    IsPullback (fibreToStrictLocalization f b₀ β hβ) (pullback.snd f b₁) (strictLocalizationMap f b₀) β := by
  have h₁ : fibreToStrictLocalization f b₀ β hβ ≫ pullback.fst f b₀.fromSpecStrictLocalization =
      pullback.fst f b₁ := pullback.lift_fst _ _ _
  have h₂ : fibreToStrictLocalization f b₀ β hβ ≫ pullback.snd f b₀.fromSpecStrictLocalization =
      pullback.snd f b₁ ≫ β := pullback.lift_snd _ _ _
  refine IsPullback.of_right (h₁₂ := pullback.fst f b₀.fromSpecStrictLocalization)
    (h₂₂ := b₀.fromSpecStrictLocalization) (v₁₃ := f) ?_ h₂ (IsPullback.of_hasPullback f _)
  rw [h₁, hβ]
  exact IsPullback.of_hasPullback f b₁

variable {b₁} in
/-- X.2.4: if the point of `b₀` is in the closure of the point of `b₁`, then `b₁` lifts to the strict
localization of `Y` at `b₀`. -/
theorem exists_specializationLift (h : b₁ (closedPoint Ω₁) ⤳ b₀ (closedPoint Ω₀)) :
    ∃ β : Spec (.of Ω₁) ⟶ Spec b₀.strictLocalization, β ≫ b₀.fromSpecStrictLocalization = b₁ := by
  let w := b₀.fromSpecStrictLocalization
  have hw : w (closedPoint b₀.strictLocalization) = b₀ (closedPoint Ω₀) :=
    b₀.fromSpecStrictLocalization_closedPoint.trans (b₀.apply_eq_imagePoint _).symm
  have h' : b₁ (closedPoint Ω₁) ⤳ w (closedPoint b₀.strictLocalization) := hw ▸ h
  obtain ⟨p, -, hp⟩ := Flat.generalizingMap w h'
  obtain ⟨q, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := b₁) p (closedPoint Ω₁) hp
  let κ := ExposeV.geometricPointAt (pullback w b₁) q
  obtain ⟨z, hz⟩ := ExposeXIII.exists_factor_point_of_weaklyEtale w (κ ≫ pullback.fst w b₁)
    (κ ≫ pullback.snd w b₁) b₁ (by rw [Category.assoc, Category.assoc, pullback.condition])
  refine ⟨z, ?_⟩
  -- the map between the spectra of the two fields is an epimorphism
  have hs : Surjective (κ ≫ pullback.snd w b₁) :=
    ⟨fun y ↦ ⟨closedPoint _, Subsingleton.elim (α := ↥(Spec (.of Ω₁))) _ _⟩⟩
  have hf : Flat (κ ≫ pullback.snd w b₁) := inferInstance
  have hepi : Epi (κ ≫ pullback.snd w b₁) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (κ ≫ pullback.snd w b₁), ← Category.assoc, ← hz, Category.assoc, Category.assoc,
    pullback.condition]

variable {f b₀ b₁} [IsProper f] [GeometricallyConnected f]
  {β : Spec (.of Ω₁) ⟶ Spec b₀.strictLocalization} (hβ : β ≫ b₀.fromSpecStrictLocalization = b₁)
  {K₀ K₁ : Type u} [Field K₀] [IsSepClosed K₀] [Field K₁] [IsSepClosed K₁]
  (a₀ : Spec (.of K₀) ⟶ pullback f b₀) (a₁ : Spec (.of K₁) ⟶ pullback f b₁)

/-- The classes of paths from `a₁` to `a₀` in `X ×_Y Spec A`. -/
abbrev SpecializationPath : Type _ :=
  ExposeV.FEt.fiber K₁ (a₁ ≫ fibreToStrictLocalization f b₀ β hβ) ≅
    ExposeV.FEt.fiber K₀ (a₀ ≫ fibreToStrictLocalization f b₀ b₀.toSpecStrictLocalization
      b₀.toSpecStrictLocalization_fromSpecStrictLocalization)

/-- **X.2.4**: the specialization map `π₁(X_{b₁}, a₁) → π₁(X_{b₀}, a₀)`, for `f : X ⟶ Y` proper with
geometrically connected fibres. It depends on a lift `β` of `b₁` to the strict localization of `Y` at
`b₀` and on a class of paths `φ`. -/
noncomputable def specializationMap (φ : SpecializationPath hβ a₀ a₁) :
    ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀ :=
  henselianSpecializationMap (isPullback_fibreToStrictLocalization f b₀ b₀.toSpecStrictLocalization
    b₀.toSpecStrictLocalization_fromSpecStrictLocalization) (fibreToStrictLocalization f b₀ β hβ)
    a₀ a₁ φ

/-- X.2.4: the specialization map is the only map `sp` such that `π₁(X_{b₁}) → π₁(X ×_Y Spec A)` is
`sp` followed by `π₁(X_{b₀}) → π₁(X ×_Y Spec A)`, up to the class of paths. -/
theorem map_specializationMap (φ : SpecializationPath hβ a₀ a₁)
    (σ : ExposeV.etaleFundamentalGroup K₁ a₁) :
    ExposeV.etaleFundamentalGroup.map K₀ (fibreToStrictLocalization f b₀ b₀.toSpecStrictLocalization
        b₀.toSpecStrictLocalization_fromSpecStrictLocalization) a₀ (specializationMap hβ a₀ a₁ φ σ) =
      φ.conjAut (ExposeV.etaleFundamentalGroup.map K₁ (fibreToStrictLocalization f b₀ β hβ) a₁ σ) :=
  map_henselianSpecializationMap _ _ a₀ a₁ φ σ

/-- X.2.4: the specialization map is continuous. -/
theorem continuous_specializationMap (φ : SpecializationPath hβ a₀ a₁) :
    Continuous (specializationMap hβ a₀ a₁ φ) :=
  continuous_henselianSpecializationMap _ _ a₀ a₁ φ

/-- **X.2.4**: the specialization map is "defined up to inner automorphism": another class of paths
changes it by an inner automorphism of `π₁(X_{b₀}, a₀)`. -/
theorem exists_specializationMap_eq_conj (φ ψ : SpecializationPath hβ a₀ a₁) :
    ∃ c : ExposeV.etaleFundamentalGroup K₀ a₀, ∀ σ,
      specializationMap hβ a₀ a₁ ψ σ = c * specializationMap hβ a₀ a₁ φ σ * c⁻¹ :=
  exists_henselianSpecializationMap_eq_conj _ _ a₀ a₁ φ ψ

/-- X.2.4: there is a class of paths. -/
theorem nonempty_specializationPath : Nonempty (SpecializationPath hβ a₀ a₁) := by
  have : ConnectedSpace ↥(Spec b₀.strictLocalization) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum b₀.strictLocalization))
  have : ConnectedSpace (strictLocalizationScheme f b₀) :=
    connectedSpace_of_geometricallyConnected (strictLocalizationMap f b₀)
  exact ExposeV.nonempty_iso_of_fiberFunctor _ _

/-- **X.2.4**: if `f` is separable and `Y` is locally noetherian, the specialization map is
surjective. -/
theorem surjective_specializationMap [IsLocallyNoetherian Y] [IsSeparable f]
    (φ : SpecializationPath hβ a₀ a₁) : Function.Surjective (specializationMap hβ a₀ a₁ φ) := by
  let _ := b₀.residueFieldAlgebra
  let _ := b₀.stalkAlgebra
  have := b₀.isScalarTower_stalkAlgebra
  have := isLocalHom_algebraMap_of_isScalarTower (R := Y.presheaf.stalk b₀.imagePoint) (K := Ω₀)
  have : IsNoetherianRing b₀.strictLocalization :=
    inferInstanceAs (IsNoetherianRing (StrictHenselization (Y.presheaf.stalk b₀.imagePoint) Ω₀))
  exact surjective_henselianSpecializationMap _ _ a₀ a₁ φ
    (isPullback_fibreToStrictLocalization f b₀ β hβ)

/-- **X.2.4**, everything together. Let `f : X ⟶ Y` be proper with geometrically connected fibres, `Y`
locally noetherian, and `b₀`, `b₁` geometric points of `Y` with algebraically closed values such that
the point of `b₀` is in the closure of the point of `b₁`. Let `a₀`, `a₁` be geometric points of the
fibres. Then `b₁` lifts to the strict localization of `Y` at `b₀`, there are classes of paths, and each
of them defines a continuous map `π₁(X_{b₁}, a₁) → π₁(X_{b₀}, a₀)`. Two classes of paths (for the same
lift) give conjugate maps. If `f` is separable, these maps are surjective. -/
theorem exists_specializationMap [IsLocallyNoetherian Y]
    (h : b₁ (closedPoint Ω₁) ⤳ b₀ (closedPoint Ω₀)) :
    ∃ (β : Spec (.of Ω₁) ⟶ Spec b₀.strictLocalization)
      (hβ : β ≫ b₀.fromSpecStrictLocalization = b₁) (φ : SpecializationPath hβ a₀ a₁),
      Continuous (specializationMap hβ a₀ a₁ φ) ∧
      (∀ ψ : SpecializationPath hβ a₀ a₁, ∃ c : ExposeV.etaleFundamentalGroup K₀ a₀, ∀ σ,
        specializationMap hβ a₀ a₁ ψ σ = c * specializationMap hβ a₀ a₁ φ σ * c⁻¹) ∧
      (IsSeparable f → Function.Surjective (specializationMap hβ a₀ a₁ φ)) := by
  obtain ⟨β, hβ⟩ := exists_specializationLift b₀ h
  obtain ⟨φ⟩ := nonempty_specializationPath hβ a₀ a₁
  exact ⟨β, hβ, φ, continuous_specializationMap hβ a₀ a₁ φ,
    exists_specializationMap_eq_conj hβ a₀ a₁ φ, fun _ ↦ surjective_specializationMap hβ a₀ a₁ φ⟩

end Base

section CompleteLocal

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]
  [GeometricallyConnected f] (Ω₀ : Type u) [Field Ω₀] [IsAlgClosed Ω₀]
  [Algebra (AlgebraicClosure ((Spec (.of R)).residueField (closedPt R))) Ω₀]
  (y₁ : Spec (.of R)) (Ω₁ : Type u) [Field Ω₁] [IsAlgClosed Ω₁]
  [Algebra (AlgebraicClosure ((Spec (.of R)).residueField y₁)) Ω₁]
  (K₀ K₁ : Type u) [Field K₀] [IsSepClosed K₀] [Field K₁] [IsSepClosed K₁]
  (a₀ : Spec (.of K₀) ⟶ pullback f (closedGeometricPoint R Ω₀))
  (a₁ : Spec (.of K₁) ⟶ pullback f (geometricPointOf y₁ Ω₁))

set_option backward.isDefEq.respectTransparency false in
/-- The specialization homomorphism defined between X.2.2 and X.2.3, over a complete noetherian local
ring: for a class of paths `φ` in `X` there is exactly one map `π₁(X̄₁, a₁) → π₁(X̄₀, a₀)` compatible
with the maps to `π₁(X)`. It is continuous, and surjective if `f` is separable (**X.2.3**). -/
theorem existsUnique_specializationHom
    (φ : ExposeV.FEt.fiber K₁ (a₁ ≫ pullback.fst f (geometricPointOf y₁ Ω₁)) ≅
      ExposeV.FEt.fiber K₀ (a₀ ≫ pullback.fst f (closedGeometricPoint R Ω₀))) :
    ∃ sp : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀,
      (∀ σ, ExposeV.etaleFundamentalGroup.map K₀ (pullback.fst f (closedGeometricPoint R Ω₀)) a₀
        (sp σ) = φ.conjAut
          (ExposeV.etaleFundamentalGroup.map K₁ (pullback.fst f (geometricPointOf y₁ Ω₁)) a₁ σ)) ∧
      (∀ sp' : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀,
        (∀ σ, ExposeV.etaleFundamentalGroup.map K₀ (pullback.fst f (closedGeometricPoint R Ω₀)) a₀
          (sp' σ) = φ.conjAut
            (ExposeV.etaleFundamentalGroup.map K₁ (pullback.fst f (geometricPointOf y₁ Ω₁)) a₁ σ)) →
        sp' = sp) ∧
      Continuous sp ∧ (IsSeparable f → Function.Surjective sp) := by
  have hlift : ExposeIX.LiftsFiniteEtale (f.fiberι (closedPoint R)) :=
    ExposeIX.liftsFiniteEtale_fiberι_closedPoint_of_statement R f
      ExposeIX.etaleCoveringsOfClosedFibreStatement
  let ψ := (ExposeV.FEt.pullbackFiberIso K₁ f
      (a₁ ≫ pullback.fst f (geometricPointOf y₁ Ω₁))).symm ≪≫
    Functor.isoWhiskerLeft (FEt.pullback f) φ ≪≫
      ExposeV.FEt.pullbackFiberIso K₀ f (a₀ ≫ pullback.fst f (closedGeometricPoint R Ω₀))
  have hD : SpecializationDiagram
      (ExposeV.etaleFundamentalGroup.map K₀ (pullback.fst f (closedGeometricPoint R Ω₀)) a₀)
      (ExposeV.etaleFundamentalGroup.map K₀ f (a₀ ≫ pullback.fst f (closedGeometricPoint R Ω₀)))
      (ExposeV.etaleFundamentalGroup.map K₁ (pullback.fst f (geometricPointOf y₁ Ω₁)) a₁)
      (ExposeV.etaleFundamentalGroup.map K₁ f (a₁ ≫ pullback.fst f (geometricPointOf y₁ Ω₁)))
      φ.conjAut.toMonoidHom ψ.conjAut.toMonoidHom :=
    { injective_i₀ := injective_map_closedFibre_of_completeLocal R f Ω₀ hlift K₀ a₀
      range_i₀ := range_map_eq_ker_map_closedFibre_of_completeLocal R f Ω₀ K₀ a₀
      comm := by
        ext σ : 1
        apply Iso.ext
        refine NatTrans.ext (funext fun W ↦ ?_)
        simp [ψ, ExposeV.etaleFundamentalGroup.map, ExposeV.autMap_hom_app, Iso.conjAut_apply]
      comp_eq_one := ExposeV.etaleFundamentalGroup.map_comp_map_eq_one K₁ _ f
        (pullback.snd _ _) _ pullback.condition a₁
        (ExposeV.etaleFundamentalGroup.eq_one_of_isSepClosed K₁ Ω₁ _) }
  refine ⟨hD.specializationHom, hD.i₀_specializationHom, fun sp' h ↦
    hD.eq_specializationHom sp' (MonoidHom.ext h), ?_, fun _ ↦ ?_⟩
  · exact hD.continuous_specializationHom
      ((ExposeV.etaleFundamentalGroup.continuous_map _ _ _).isClosedEmbedding
        hD.injective_i₀).isEmbedding
      (ExposeV.etaleFundamentalGroup.continuous_map _ _ _) (ExposeV.continuous_conjAut φ)
  · exact hD.specializationHom_surjective φ.conjAut.surjective ψ.conjAut.injective
      (ker_map_le_range_map_geometricPointOf f (ExposeXIII.isIso_app_of_geometricallyConnected f)
        y₁ Ω₁ K₁ a₁)

end CompleteLocal

end SGA.SGA1.ExposeX
