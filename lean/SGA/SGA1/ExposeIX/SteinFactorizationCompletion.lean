/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.LocalProperDescentNecessity
import SGA.SGA1.ExposeIX.ProperDescentLocal
import SGA.Foundations.Limits.GeometricFiberCardIso

/-!
# SGA 1, IX.6.6: tools for the reduction to a complete local base

SGA proves IX.6.6 by the base change `Spec 𝒪̂_{S,s} ⟶ S`, observing that the hypotheses and the
conclusion are invariant under it. This file collects the general facts used for that reduction
in `SGA.SGA1.ExposeIX.SteinFactorizationLocalIsoProof`:

* `isIso_residueFieldMap_fromSpecCompletedStalk`: the residue field of `𝒪̂_{S,s}` is `κ(s)`;
* `fiberBaseChange`, `isIso_fiberBaseChange`: for a cartesian square `P = A ×_S Ŝ` and a point
  `ŝ ∈ Ŝ` with `κ(g ŝ) ≅ κ(ŝ)`, the fibre of `P` at `ŝ` is the fibre of `A` at `g ŝ`; hence the
  points of `P` over `ŝ` correspond to those of `A` over `g ŝ`
  (`eq_of_isPullback_of_isIso_residueFieldMap`, `exists_eq_of_isPullback_of_isIso_residueFieldMap`);
* `isGeometricallyTrivial_of_isPullback`: geometric triviality is stable under base change;
* `isPullback_steinComparison`: the comparison morphism `X' ⟶ S' ×_S X` of IX.6.6 commutes with
  base change along any `T ⟶ S'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty IsLocalRing

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section ResidueField

variable {S : Scheme.{u}}

/-- The reduction `𝒪̂_{S,s} ⟶ κ(s)`. -/
noncomputable def completedStalkResidue (s : S) :
    CommRingCat.of (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)) ⟶
      S.residueField s :=
  CommRingCat.ofHom
    ((Ideal.quotEquivOfEq (pow_one (maximalIdeal (S.presheaf.stalk s)))).toRingHom.comp
      (AdicCompletion.evalₐ (maximalIdeal (S.presheaf.stalk s)) 1).toRingHom)

lemma algebraMap_comp_completedStalkResidue (s : S) :
    CommRingCat.ofHom (algebraMap (S.presheaf.stalk s)
      (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s))) ≫
        completedStalkResidue s = S.residue s := by
  ext x
  change (Ideal.quotEquivOfEq (pow_one (maximalIdeal (S.presheaf.stalk s))))
    (AdicCompletion.evalₐ (maximalIdeal (S.presheaf.stalk s)) 1
      (AdicCompletion.of _ (S.presheaf.stalk s) x)) = IsLocalRing.residue _ x
  rw [AdicCompletion.evalₐ_of, Ideal.quotEquivOfEq_mk]
  rfl

lemma surjective_completedStalkResidue (s : S) :
    Function.Surjective (completedStalkResidue s) := by
  intro r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨algebraMap _ _ x, congrArg (fun g ↦ g.hom x) (algebraMap_comp_completedStalkResidue s)⟩

lemma specMap_completedStalkResidue_comp (s : S) :
    Spec.map (completedStalkResidue s) ≫ fromSpecCompletedStalk S s =
      S.fromSpecResidueField s := by
  rw [fromSpecCompletedStalk, ← Category.assoc, ← Spec.map_comp,
    algebraMap_comp_completedStalkResidue]
  rfl

lemma specMap_completedStalkResidue_apply [IsLocallyNoetherian S] (s : S) :
    Spec.map (completedStalkResidue s) (closedPoint (S.residueField s)) =
      closedPoint (AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)) := by
  obtain ⟨pt, hpt⟩ : ∃ pt : Spec (S.residueField s), pt = closedPoint (S.residueField s) :=
    ⟨_, rfl⟩
  rw [← hpt]
  apply PrimeSpectrum.ext
  change Ideal.comap (completedStalkResidue s).hom pt.asIdeal = _
  have h₀ : pt.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ _ pt.isPrime
  rw [h₀, ← RingHom.ker_eq_comap_bot]
  exact IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective _ (surjective_completedStalkResidue s))

set_option backward.isDefEq.respectTransparency false in
/-- The residue field of `𝒪̂_{S,s}` is `κ(s)`: the residue field map of `Spec 𝒪̂_{S,s} ⟶ S` at
the closed point is an isomorphism. -/
lemma isIso_residueFieldMap_fromSpecCompletedStalk [IsLocallyNoetherian S] (s : S) :
    IsIso ((fromSpecCompletedStalk S s).residueFieldMap
      (closedPoint (AdicCompletion (maximalIdeal (S.presheaf.stalk s))
        (S.presheaf.stalk s)))) := by
  set R := AdicCompletion (maximalIdeal (S.presheaf.stalk s)) (S.presheaf.stalk s)
  set g := fromSpecCompletedStalk S s
  have hpt : g (closedPoint R) = s := fromSpecCompletedStalk_closedPoint s
  obtain ⟨y, φ, hφ⟩ := Scheme.eq_specMap_comp_fromSpecResidueField (Ω := S.residueField s)
    (Spec.map (completedStalkResidue s))
  have hy : y = closedPoint R := by
    have h₁ := Scheme.specMap_comp_fromSpecResidueField_apply y φ
    rw [← hφ] at h₁
    exact h₁.symm.trans (specMap_completedStalkResidue_apply s)
  subst hy
  have key : Spec.map ((S.residueFieldCongr hpt).inv ≫ g.residueFieldMap (closedPoint R) ≫ φ) ≫
      S.fromSpecResidueField s = Spec.map (𝟙 _) ≫ S.fromSpecResidueField s := by
    rw [Spec.map_id, Category.id_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
      Category.assoc, fromSpecResidueField_congr_inv,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, ← hφ,
      specMap_completedStalkResidue_comp]
  have h₁ := Scheme.specMap_comp_fromSpecResidueField_injective s key
  have hsurj : Function.Surjective φ := fun z ↦
    ⟨((S.residueFieldCongr hpt).inv ≫ g.residueFieldMap (closedPoint R)) z,
      congrArg (fun k ↦ k.hom z) ((Category.assoc _ _ _).trans h₁)⟩
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨φ.hom.injective, hsurj⟩
  have h₂ : (S.residueFieldCongr hpt).inv ≫ g.residueFieldMap (closedPoint R) = inv φ :=
    IsIso.eq_inv_of_inv_hom_id ((Category.assoc _ _ _).trans h₁)
  have h₃ : g.residueFieldMap (closedPoint R) = (S.residueFieldCongr hpt).hom ≫ inv φ := by
    rw [← h₂, Iso.hom_inv_id_assoc]
  rw [h₃]
  infer_instance

end ResidueField

section Fibre

variable {P A Ŝ S : Scheme.{u}} {r : P ⟶ A} {â : P ⟶ Ŝ} {a : A ⟶ S} {g : Ŝ ⟶ S}

/-- For a cartesian square `P = A ×_S Ŝ`, the morphism from the fibre of `P` at `ŝ` to the fibre of
`A` at `g ŝ`. -/
noncomputable def fiberBaseChange (h : IsPullback r â a g) (ŝ : Ŝ) :
    â.fiber ŝ ⟶ a.fiber (g ŝ) :=
  pullback.map _ _ _ _ r (Spec.map (g.residueFieldMap ŝ)) g h.w.symm (by simp)

@[reassoc (attr := simp)]
lemma fiberBaseChange_fiberι (h : IsPullback r â a g) (ŝ : Ŝ) :
    fiberBaseChange h ŝ ≫ a.fiberι (g ŝ) = â.fiberι ŝ ≫ r :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberBaseChange_fiberToSpecResidueField (h : IsPullback r â a g) (ŝ : Ŝ) :
    fiberBaseChange h ŝ ≫ a.fiberToSpecResidueField (g ŝ) =
      â.fiberToSpecResidueField ŝ ≫ Spec.map (g.residueFieldMap ŝ) :=
  pullback.lift_snd _ _ _

/-- The fibre of a base change `P = A ×_S Ŝ` at `ŝ` is the fibre of `A` at `g ŝ`, when
`κ(g ŝ) ⟶ κ(ŝ)` is an isomorphism. -/
lemma isIso_fiberBaseChange (h : IsPullback r â a g) (ŝ : Ŝ) [IsIso (g.residueFieldMap ŝ)] :
    IsIso (fiberBaseChange h ŝ) :=
  MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u})
    (isPullback_fiberToSpecResidueField_of_isPullback h ŝ).flip
    (inferInstanceAs (IsIso (Spec.map (g.residueFieldMap ŝ))))

/-- Two points of `P = A ×_S Ŝ` over `ŝ` with the same image in `A` agree, when
`κ(g ŝ) ⟶ κ(ŝ)` is an isomorphism. -/
lemma eq_of_isPullback_of_isIso_residueFieldMap (h : IsPullback r â a g) (ŝ : Ŝ)
    [IsIso (g.residueFieldMap ŝ)] {x₁ x₂ : P} (h₁ : â x₁ = ŝ) (h₂ : â x₂ = ŝ)
    (he : r x₁ = r x₂) : x₁ = x₂ := by
  have := isIso_fiberBaseChange h ŝ
  obtain ⟨z₁, rfl⟩ : x₁ ∈ Set.range (â.fiberι ŝ) := by rw [Scheme.Hom.range_fiberι]; exact h₁
  obtain ⟨z₂, rfl⟩ : x₂ ∈ Set.range (â.fiberι ŝ) := by rw [Scheme.Hom.range_fiberι]; exact h₂
  have hz : fiberBaseChange h ŝ z₁ = fiberBaseChange h ŝ z₂ := by
    apply (a.fiberι (g ŝ)).isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, fiberBaseChange_fiberι,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, he]
  rw [(Scheme.homeoOfIso (asIso (fiberBaseChange h ŝ))).injective hz]

/-- Every point of `A` over `g ŝ` comes from a point of `P = A ×_S Ŝ` over `ŝ`. -/
lemma exists_eq_of_isPullback_of_isIso_residueFieldMap (h : IsPullback r â a g) (ŝ : Ŝ)
    [IsIso (g.residueFieldMap ŝ)] (y : A) (hy : a y = g ŝ) : ∃ x : P, â x = ŝ ∧ r x = y := by
  have := isIso_fiberBaseChange h ŝ
  obtain ⟨z, rfl⟩ : y ∈ Set.range (a.fiberι (g ŝ)) := by rw [Scheme.Hom.range_fiberι]; exact hy
  obtain ⟨w, rfl⟩ := (Scheme.homeoOfIso (asIso (fiberBaseChange h ŝ))).surjective z
  refine ⟨â.fiberι ŝ w, ?_, ?_⟩
  · have := (â.range_fiberι ŝ).le (Set.mem_range_self w)
    exact this
  · change _ = (fiberBaseChange h ŝ ≫ a.fiberι (g ŝ)) w
    rw [fiberBaseChange_fiberι, Scheme.Hom.comp_apply]

end Fibre

section GeometricallyTrivial

variable {A Â K K₁ : Scheme.{u}}

/-- Geometric triviality is stable under base change: if `Y` is a geometrically trivial covering
of `A` relative to `k : A ⟶ K`, `φ : Â ⟶ A` lies over `ε : K₁ ⟶ K`, and `Ŷ = Y ×_A Â`, then `Ŷ`
is geometrically trivial relative to `k₁ : Â ⟶ K₁`. -/
lemma isGeometricallyTrivial_of_isPullback {k : A ⟶ K} {k₁ : Â ⟶ K₁} {φ : Â ⟶ A} {ε : K₁ ⟶ K}
    (hφ : φ ≫ k = k₁ ≫ ε) {Y : MorphismProperty.Over FEt ⊤ A} (hY : IsGeometricallyTrivial k Y)
    {Ŷ : MorphismProperty.Over FEt ⊤ Â} {ψ : Ŷ.left ⟶ Y.left}
    (H : IsPullback ψ Ŷ.hom Y.hom φ) : IsGeometricallyTrivial k₁ Ŷ := by
  obtain ⟨L, ⟨eL⟩⟩ := hY
  let e : (pb φ).obj Y ≅ Ŷ := MorphismProperty.Over.isoMk H.isoPullback.symm
    (IsPullback.isoPullback_inv_snd H)
  exact ⟨(pb ε).obj L, ⟨((fetPullbackCompCongr k φ ε k₁ hφ).app L).symm ≪≫ (pb φ).mapIso eL ≪≫ e⟩⟩

end GeometricallyTrivial

section Pullbacks

/-- A cartesian square remains cartesian after restricting its lower right corner to an open `V`
through which the right map factors. -/
lemma exists_isPullback_morphismRestrict {A P X' Z : Scheme.{u}} {γ : A ⟶ P} {a : A ⟶ X'}
    {m : P ⟶ Z} {c : X' ⟶ Z} (H : IsPullback γ a m c) (V : Z.Opens) (m' : P ⟶ V)
    (hm' : m' ≫ V.ι = m) :
    ∃ a' : A ⟶ c ⁻¹ᵁ V, a' ≫ (c ⁻¹ᵁ V).ι = a ∧ IsPullback γ a' m' (c ∣_ V) := by
  have hr : Set.range a ⊆ (c ⁻¹ᵁ V : Set X') := by
    rintro _ ⟨x, rfl⟩
    have h₁ : m (γ x) ∈ Set.range V.ι := by
      rw [← hm']
      exact ⟨m' (γ x), rfl⟩
    rw [Scheme.Opens.range_ι] at h₁
    change c (a x) ∈ V
    rwa [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]
  let a' := IsOpenImmersion.lift (c ⁻¹ᵁ V).ι a (by rwa [Scheme.Opens.range_ι])
  have ha' : a' ≫ (c ⁻¹ᵁ V).ι = a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨a', ha', IsPullback.of_bot ?_ ?_ (isPullback_morphismRestrict c V)⟩
  · rw [ha', hm']
    exact H
  · rw [← cancel_mono V.ι, Category.assoc, hm', Category.assoc, morphismRestrict_ι,
      reassoc_of% ha', H.w]

variable {X S S' : Scheme.{u}}

/-- For `P = T ×_S X` with `T ⟶ S' ⟶ S`, the square `P ⟶ S' ×_S X` over `T ⟶ S'` is
cartesian. -/
lemma isPullback_pullbackLift (π : S' ⟶ S) (f : X ⟶ S) {T P : Scheme.{u}} (t : T ⟶ S')
    (u₁ : P ⟶ T) (u₂ : P ⟶ X) (hP : IsPullback u₁ u₂ (t ≫ π) f) :
    IsPullback (pullback.lift (u₁ ≫ t) u₂ (by rw [Category.assoc, hP.w])) u₁
      (pullback.fst π f) t := by
  refine IsPullback.of_right (h₁₂ := pullback.snd π f) (h₂₂ := π) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback π f).flip
  rw [pullback.lift_snd]
  exact hP.flip

end Pullbacks

section SteinComparison

variable {X X' S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X) [QuasiCompact (p ≫ f)]
  [QuasiSeparated (p ≫ f)]

/-- The comparison morphism `c : X' ⟶ S' ×_S X` of IX.6.6 commutes with base change along any
`t : T ⟶ S'`: if `A = X' ×_{S'} T` and `P = T ×_S X`, then the induced `γ : A ⟶ P` is the base
change of `c` along `P ⟶ S' ×_S X`. -/
lemma isPullback_steinComparison {T A P : Scheme.{u}} (t : T ⟶ (p ≫ f).normalization)
    (k : A ⟶ T) (a : A ⟶ X') (hA : IsPullback k a t (p ≫ f).toNormalization) (u₁ : P ⟶ T)
    (u₂ : P ⟶ X) (hP : IsPullback u₁ u₂ (t ≫ (p ≫ f).fromNormalization) f) (γ : A ⟶ P)
    (hγ₁ : γ ≫ u₁ = k) (hγ₂ : γ ≫ u₂ = a ≫ p) :
    IsPullback γ a (pullback.lift (u₁ ≫ t) u₂ (by rw [Category.assoc, hP.w]))
      (steinComparison f p) := by
  set m := pullback.lift (u₁ ≫ t) u₂ (by rw [Category.assoc, hP.w])
  have hm₁ : m ≫ pullback.fst (p ≫ f).fromNormalization f = u₁ ≫ t := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd (p ≫ f).fromNormalization f = u₂ := pullback.lift_snd _ _ _
  have hD := isPullback_pullbackLift (p ≫ f).fromNormalization f t u₁ u₂ hP
  have hc : γ ≫ m = a ≫ steinComparison f p := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, reassoc_of% hγ₁, Category.assoc, steinComparison_fst, hA.w]
    · rw [Category.assoc, hm₂, hγ₂, Category.assoc, steinComparison_snd]
  refine IsPullback.of_right (h₁₂ := u₁) (h₂₂ := pullback.fst (p ≫ f).fromNormalization f) ?_ hc
    hD.flip
  rw [hγ₁, steinComparison_fst]
  exact hA

/-- `steinComparisonOver f p U` is the base change of `c : X' ⟶ S' ×_S X` along
`U ×_S X ⟶ S' ×_S X`. -/
lemma isPullback_steinComparisonOver (U : (p ≫ f).normalization.Opens) :
    IsPullback (steinComparisonOver f p U) ((p ≫ f).toNormalization ⁻¹ᵁ U).ι
      (pullback.lift (pullback.fst (U.ι ≫ (p ≫ f).fromNormalization) f ≫ U.ι)
        (pullback.snd (U.ι ≫ (p ≫ f).fromNormalization) f)
        (by rw [Category.assoc, pullback.condition]))
      (steinComparison f p) :=
  isPullback_steinComparison f p U.ι _ _ (isPullback_morphismRestrict _ U) _ _
    (IsPullback.of_hasPullback _ _) _ (steinComparisonOver_fst f p U)
    (steinComparisonOver_snd f p U)

set_option backward.isDefEq.respectTransparency false in
/-- If `X' ⟶ S' ×_S X` is an isomorphism over `U₁`, it is an isomorphism over every `U ≤ U₁`. -/
lemma isIso_steinComparisonOver_of_le {U U₁ : (p ≫ f).normalization.Opens} (hU : U ≤ U₁)
    [IsIso (steinComparisonOver f p U₁)] : IsIso (steinComparisonOver f p U) := by
  let jA : ((p ≫ f).toNormalization ⁻¹ᵁ U).toScheme ⟶ (p ≫ f).toNormalization ⁻¹ᵁ U₁ :=
    X'.homOfLE fun x hx ↦ hU hx
  let jP : pullback (U.ι ≫ (p ≫ f).fromNormalization) f ⟶
      pullback (U₁.ι ≫ (p ≫ f).fromNormalization) f :=
    pullback.map _ _ _ _ ((p ≫ f).normalization.homOfLE hU) (𝟙 X) (𝟙 S)
      (by rw [Category.comp_id, Scheme.homOfLE_ι_assoc]) (by simp)
  have H := isPullback_steinComparisonOver f p U
  have H₁ := isPullback_steinComparisonOver f p U₁
  have hjA : jA ≫ ((p ≫ f).toNormalization ⁻¹ᵁ U₁).ι = ((p ≫ f).toNormalization ⁻¹ᵁ U).ι :=
    Scheme.homOfLE_ι _ _
  have hjP : jP ≫ pullback.lift (pullback.fst (U₁.ι ≫ (p ≫ f).fromNormalization) f ≫ U₁.ι)
      (pullback.snd (U₁.ι ≫ (p ≫ f).fromNormalization) f)
      (by rw [Category.assoc, pullback.condition]) =
      pullback.lift (pullback.fst (U.ι ≫ (p ≫ f).fromNormalization) f ≫ U.ι)
        (pullback.snd (U.ι ≫ (p ≫ f).fromNormalization) f)
        (by rw [Category.assoc, pullback.condition]) := by
    apply pullback.hom_ext
    · simp [jP, Scheme.homOfLE_ι]
    · simp [jP]
  have hsq : steinComparisonOver f p U ≫ jP = jA ≫ steinComparisonOver f p U₁ := by
    apply pullback.hom_ext
    · rw [← cancel_mono U₁.ι]
      simp only [jP, jA, Category.assoc, pullback.lift_fst]
      rw [Scheme.homOfLE_ι, steinComparisonOver_fst_assoc, steinComparisonOver_fst_assoc,
        morphismRestrict_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    · simp only [jP, jA, Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [steinComparisonOver_snd, steinComparisonOver_snd, Scheme.homOfLE_ι_assoc]
  have H' : IsPullback (steinComparisonOver f p U) jA jP (steinComparisonOver f p U₁) := by
    refine IsPullback.of_bot ?_ hsq H₁
    rw [hjA, hjP]
    exact H
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u}) H'.flip
    (inferInstanceAs (IsIso (steinComparisonOver f p U₁)))

end SteinComparison

section Etale

variable {X' Y : Scheme.{u}}

/-- If `V'` is covered by opens `V` with `V ⟶ Y` étale, then `V' ⟶ Y` is étale. -/
lemma etale_ι_comp_of_le_iSup (p : X' ⟶ Y) (V' : X'.Opens)
    (hV' : V' ≤ ⨆ V : {V : X'.Opens // Etale (V.ι ≫ p)}, V.1) : Etale (V'.ι ≫ p) := by
  have htop : ⨆ V : {V : X'.Opens // Etale (V.ι ≫ p)}, V'.ι ⁻¹ᵁ V.1 = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, eq_top_iff]
    intro x _
    exact hV' x.2
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) _ htop).mpr fun V ↦ ?_
  have : Etale (V.1.ι ≫ p) := V.2
  have hle : Set.range ((V'.ι ⁻¹ᵁ V.1).ι ≫ V'.ι) ⊆ Set.range V.1.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact x.2
  rw [← Category.assoc, ← IsOpenImmersion.lift_fac V.1.ι _ hle, Category.assoc]
  infer_instance

end Etale

end SGA.SGA1.ExposeIX
