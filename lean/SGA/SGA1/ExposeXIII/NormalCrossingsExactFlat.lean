/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.GeometricallyReducedFibreModel
import SGA.SGA1.ExposeXIII.NormalCrossingsExactAnyBase
import SGA.SGA1.ExposeXIII.NormalCrossingsFlatModel
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence

/-!
# SGA 1, Exposé XIII, 4.4, third part, for a flat `Z`, over any base

Let `p : Z ⟶ S` be proper, flat, of finite presentation, with geometrically reduced and connected fibres, `S` connected, and `X` the complement of a divisor of `Z` with
normal crossings relative to `S`. The base `S` does not have to be noetherian, and `Z` does not have to be smooth.

* `isProLExact_restrict_of_isProper_of_flat`: 4.4, third part, as SGA states it. The sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact.

The proof is that of `isProLExact_restrict_of_isProper_of_smooth`, with a flat noetherian model instead of a smooth one:

* `exists_normalCrossings_flatNoetherianModel` (file `NormalCrossingsFlatModel`): the situation comes from a finite stage, where `Z` is still flat (Stacks 04AI);
* `exists_geometricallyReduced_restrict` (file `Foundations.Limits.GeometricallyReducedFibreModel`): the stage has geometrically reduced fibres over an open set which contains
  the image of the limit (Stacks 0C0E);
* the model is then locally `0`-acyclic (`isLocallyZeroAcyclic_of_flat`), which is what smoothness was used for.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etalePullback etalePushforward etaleYoneda IsLocallyConstantFiniteSheaf etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Constant

variable {X S : Scheme.{u}} {f : X ⟶ S} {C : Type u} [Group C]

/-- The direct image of a quotient of a torsor is locally constant, for a flat quasi-compact morphism of finite presentation with geometrically reduced fibres over a locally
noetherian base. (`IsR1Quotient.isLocallyConstantFiniteSheaf_pushforward` asks for a smooth morphism.) -/
lemma IsR1Quotient.isLocallyConstantFiniteSheaf_pushforward_of_flat [Finite C] [IsLocallyNoetherian S] [Flat f] [LocallyOfFinitePresentation f] [GeometricallyReduced f]
    [QuasiCompact f] {H : Subgroup C} (hC : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hH : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X H)) {U : S.Etale} {P : R1Torsor f (locConstGroup X C) U}
    {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (overBase f U)).obj A) := by
  have hU : Etale U.hom := U.prop
  let eU : U.left ⟶ S := U.hom
  have heU : Etale eU := hU
  have hUn : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian eU
  have hfl : Flat (overBase f U) := MorphismProperty.of_isPullback (isPullback_over f U) ‹Flat f›
  have hlf : LocallyOfFinitePresentation (overBase f U) := MorphismProperty.of_isPullback (isPullback_over f U) ‹LocallyOfFinitePresentation f›
  have hgr : GeometricallyReduced (overBase f U) := MorphismProperty.of_isPullback (P := @GeometricallyReduced) (isPullback_over f U) ‹GeometricallyReduced f›
  have hq : QuasiCompact (overBase f U) := MorphismProperty.of_isPullback (isPullback_over f U) ‹QuasiCompact f›
  have hcp := hA.isCohomologicallyProperLEZero hC hH
  have hF := hA.isLocallyConstantFiniteSheaf
  have hg : (overBase f U).IsLocallyZeroAcyclic := isLocallyZeroAcyclic_of_flat _
  refine isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg)
    fun Ω _ _ ξ ↦ ?_
  have hsq : IsPullback (pullback.fst (overBase f U) ξ) (pullback.snd (overBase f U) ξ) (overBase f U) ξ := .of_hasPullback _ ξ
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app A) := hcp.isIso_etaleBaseChangeMap hsq
  let B := (etalePullback (pullback.fst (overBase f U) ξ)).obj A
  have hln : IsLocallyNoetherian (pullback (overBase f U) ξ) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (overBase f U) ξ)
  have hcs : CompactSpace ↥(pullback (overBase f U) ξ) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (overBase f U) ξ)
  have hN : IsNoetherian (pullback (overBase f U) ξ) := { }
  have hns : TopologicalSpace.NoetherianSpace ↥(pullback (overBase f U) ξ) := inferInstance
  have h₁ : Finite (B.obj.obj (op (Scheme.Etale.top (pullback (overBase f U) ξ)))) := finite_sections_of_noetherianSpace (hF.etalePullback _)
  have h₂ : Finite (B.obj.obj (op ((Scheme.Etale.pullback (pullback.snd (overBase f U) ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((B.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd (overBase f U) ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₂ _ (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app A)) (op (Scheme.Etale.top _))).1

end Constant

section Models

variable {X S : Scheme.{u}} (f : X ⟶ S) (C : Type u) [Group C] (H : Subgroup C)

/-- The morphism `f` comes, locally on `S` for the étale topology, from a flat quasi-compact morphism of finite presentation with geometrically reduced fibres over a locally
noetherian base, for which the constant groups `C` and `H` are cohomologically proper in dimension `≤ 1`. (`HasNoetherianModels` asks for a smooth model.) -/
def HasFlatNoetherianModels : Prop :=
  ∀ s : S, ∃ (V T X₀ XV : Scheme.{u}) (j : V ⟶ S) (_ : Etale j) (q : XV ⟶ X) (fV : XV ⟶ V) (g : V ⟶ T) (c : XV ⟶ X₀) (f₀ : X₀ ⟶ T),
    s ∈ Set.range j ∧ IsPullback q fV f j ∧ IsPullback c fV f₀ g ∧ IsLocallyNoetherian T ∧ Flat f₀ ∧ LocallyOfFinitePresentation f₀ ∧ GeometricallyReduced f₀ ∧
      QuasiCompact f₀ ∧ IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ C) ∧ IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ H)

variable {f C H}

/-- As `isEtaleLocallyConstructible_pushforward_of_isQuotient`, with flat models instead of smooth ones: let `f : X ⟶ S` come, locally on `S`, from a flat morphism of finite
presentation with geometrically reduced fibres over a noetherian base. Let `P` be a torsor under the finite constant group `C` on `X ×_S U`, with `U` étale over `S`, and `A = P/H`.
Then the direct image of `A` on `U` is constructible locally for the étale topology. -/
theorem isEtaleLocallyConstructible_pushforward_of_isQuotient_of_flat [Finite C] (hC : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hH : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X H)) (hmodel : HasFlatNoetherianModels f C H) {U : S.Etale}
    {P : R1Torsor f (locConstGroup X C) U} {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) :
    IsEtaleLocallyConstructible ((etalePushforward (overBase f U)).obj A) := by
  intro u
  have hU : Etale U.hom := U.prop
  obtain ⟨V, T, X₀, XV, j, _, q, fV, g, c, f₀, ⟨y, hy⟩, hq, hc, _, _, _, _, _, hC₀, hH₀⟩ := hmodel (U.hom u)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := j) u y hy.symm
  let UV : V.Etale := (Scheme.Etale.pullback j).obj U
  let k₀ : UV.left ⟶ U.left := pullback.fst U.hom j
  have hk₀ : k₀ ≫ U.hom = UV.hom ≫ j := pullback.condition
  obtain ⟨PV, hPV⟩ := exists_isR1Inverse (isSheaf_locConstGroup X C) (isSheaf_locConstGroup XV C) (isInverseImage_lcMap C q) (isGroupMap_lcMap C q) (w := hq.w) (k := k₀)
    (hk := hk₀) P
  obtain ⟨V₁, a, W, k, hk, P₁, Q, ⟨v, hv⟩, hQ, hP₁⟩ := exists_isR1Inverse_local hc (isSheaf_locConstGroup X₀ C) (isSheaf_locConstGroup XV C) (isInverseImage_lcMap C c)
    (isGroupMap_lcMap C c) hC₀ UV PV z
  have hk₁ : (a.left ≫ k₀) ≫ U.hom = V₁.hom ≫ j := by
    have h₁ : a.left ≫ UV.hom = V₁.hom := MorphismProperty.Over.w a
    rw [Category.assoc, hk₀, reassoc_of% h₁]
  have hP : IsR1Inverse hq.w (a.left ≫ k₀) hk₁ (lcMap C q) P Q := hPV.restrict hQ rfl
  obtain ⟨A₁, π₁, hA₁⟩ : ∃ (A₁ : Sheaf (overEtale f₀ W).smallEtaleTopology (Type u)) (π₁ : P₁.obj ⟶ A₁.obj), IsR1Quotient f₀ H P₁ A₁ π₁ :=
    Torsor.exists_isQuotient P₁ (fun W ↦ locConstSubgroupHom_injective X₀ H _) (isSheaf_restrictGroup (isSheaf_locConstGroup X₀ H) (overProj f₀ W))
  obtain ⟨ρ, hρ⟩ := exists_isR1Quotient_etalePullback H hP hA
  obtain ⟨ρ₁, hρ₁⟩ := exists_isR1Quotient_etalePullback H hP₁ hA₁
  obtain ⟨i⟩ := nonempty_iso_of_isQuotient hρ hρ₁
  have hsq := isPullback_overChange hq (a.left ≫ k₀) hk₁
  have hsq₁ := isPullback_overChange hc k hk
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app A) := (hA.isCohomologicallyProperLEZero hC hH).isIso_etaleBaseChangeMap hsq
  have hiso₁ : IsIso ((etaleBaseChangeMap hsq₁.w).app A₁) := (hA₁.isCohomologicallyProperLEZero hC₀ hH₀).isIso_etaleBaseChangeMap hsq₁
  have ha : Etale a.left := Scheme.etale_etaleHom_left a
  have hk₀e : Etale k₀ := MorphismProperty.pullback_fst _ _ inferInstance
  refine ⟨V₁.left, a.left ≫ k₀, inferInstance, ⟨v, by rw [Scheme.Hom.comp_apply, hv]; exact hz⟩, ?_⟩
  have h₁ := (hA₁.isLocallyConstantFiniteSheaf_pushforward_of_flat hC₀ hH₀).etalePullback k
  exact (h₁.of_iso (asIso ((etaleBaseChangeMap hsq₁.w).app A₁) ≪≫ (etalePushforward (overBase fV V₁)).mapIso i.symm ≪≫
    (asIso ((etaleBaseChangeMap hsq.w).app A)).symm)).isConstructibleSheaf

end Models

section Affine

/-- The complement of a divisor with normal crossings in a proper flat scheme with geometrically reduced fibres comes from a noetherian base, together with a constant group whose
order is invertible, if the base is affine. The model is flat, of finite presentation, with geometrically reduced fibres. -/
lemma exists_flatNoetherianModel_locConstGroup {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn (Spec (.of A))) C)
    (H : Subgroup C) :
    ∃ (T X₀ : Scheme.{u}) (g : Spec (.of A) ⟶ T) (c : (U : Scheme.{u}) ⟶ X₀) (f₀ : X₀ ⟶ T), IsPullback c (U.ι ≫ f) f₀ g ∧ IsLocallyNoetherian T ∧ Flat f₀ ∧
      LocallyOfFinitePresentation f₀ ∧ GeometricallyReduced f₀ ∧ QuasiCompact f₀ ∧
      IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ C) ∧ IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ H) := by
  have hfin : Finite C := hC.1
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hUc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 (QuasiCompact.compactSpace_of_compactSpace U.ι)
  let N := Nat.card C
  have hN : IsUnit ((N : ℕ) : A) := isUnit_natCast_of_isLGroup hC
  let R := Localization.Away (N : ℤ)
  have hRn : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers (N : ℤ)) R inferInstance
  have hN' : IsUnit (Int.castRingHom A (N : ℤ)) := by simpa using hN
  let _ : Algebra R A := (IsLocalization.Away.lift (N : ℤ) hN').toAlgebra
  obtain ⟨B, X₀, f₀, U₀, e, hf₁, hf₂, hU₀, hY₀, hsq, hUe⟩ := exists_normalCrossings_flatNoetherianModel R A f hUc hY
  have hNR : IsUnit ((N : ℕ) : R) := by
    have h₁ := IsLocalization.Away.algebraMap_isUnit (S := R) (N : ℤ)
    simpa using h₁
  have hNB : IsUnit ((N : ℕ) : B.1) := by
    have h₁ := hNR.map (algebraMap R B.1)
    rwa [map_natCast] at h₁
  have hCB : IsLGroup (primesInvertibleOn (Spec (.of B.1))) C := isLGroup_of_isUnit hNB
  have hX₀n : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hlfp : LocallyOfFinitePresentation f₀ := inferInstance
  -- shrink the base to the points with geometrically reduced fibres
  obtain ⟨O, g', e', he', hsq', hgr⟩ := exists_geometricallyReduced_restrict hsq
  have t : IsPullback (f₀ ⁻¹ᵁ O).ι (f₀ ∣_ O) f₀ O.ι := (isPullback_morphismRestrict f₀ O).flip
  have hp₁ : IsProper (f₀ ∣_ O) := MorphismProperty.of_isPullback t hf₁
  have hp₂ : Flat (f₀ ∣_ O) := MorphismProperty.of_isPullback t hf₂
  have hp₃ : LocallyOfFinitePresentation (f₀ ∣_ O) := MorphismProperty.of_isPullback t hlfp
  let U₁ : (f₀ ⁻¹ᵁ O : Scheme.{u}).Opens := (f₀ ⁻¹ᵁ O).ι ⁻¹ᵁ U₀
  have hY₁ : IsNormalCrossingsSupport (f₀ ∣_ O) (U₁ : Set (f₀ ⁻¹ᵁ O : Scheme.{u}))ᶜ := hY₀.of_isPullback t
  have hU' : e' ⁻¹ᵁ U₁ = U := by
    rw [← hUe]
    ext x
    change (f₀ ⁻¹ᵁ O).ι (e' x) ∈ U₀ ↔ e x ∈ U₀
    rw [← Scheme.Hom.comp_apply, he']
  subst hU'
  have hq₁ : QuasiCompact U₁.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY₁
  have hCO : IsLGroup (primesInvertibleOn (O : Scheme.{u})) C := ⟨hCB.1, fun ℓ hℓ hd ↦ primesInvertibleOn_subset O.ι (hCB.2 ℓ hℓ hd)⟩
  have hHO : IsLGroup (primesInvertibleOn (O : Scheme.{u})) H := hCO.of_injective H.subtype H.subtype_injective
  have hOn : IsLocallyNoetherian (O : Scheme.{u}) := inferInstance
  exact ⟨_, _, _, e' ∣_ U₁, U₁.ι ≫ f₀ ∣_ O, (isPullback_morphismRestrict e' U₁).paste_vert hsq', hOn, inferInstance, inferInstance, geometricallyReduced_ι_comp,
    inferInstance, isCohomologicallyProperLEOneGroup_locConstGroup (p := f₀ ∣_ O) hY₁ (compl_compl _).symm C hCO,
    isCohomologicallyProperLEOneGroup_locConstGroup (p := f₀ ∣_ O) hY₁ (compl_compl _).symm H hHO⟩

end Affine

section Main

variable {Z S : Scheme.{u}} (p : Z ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [GeometricallyReduced p] {X : Z.Opens}
  (hY : IsNormalCrossingsSupport p (X : Set Z)ᶜ)

include hY in
/-- The complement of a divisor with normal crossings in a proper flat scheme with geometrically reduced fibres comes, locally on the base, from a noetherian base, with a flat
model. -/
theorem hasFlatNoetherianModels_of_isNormalCrossingsSupport (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) (H : Subgroup C) :
    HasFlatNoetherianModels (X.ι ≫ p) C H := by
  intro s
  have hfin : Finite C := hC.1
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let q : pullback p j ⟶ Z := pullback.fst p j
  let p' : pullback p j ⟶ Spec (.of Γ(S, V)) := pullback.snd p j
  have hsq : IsPullback q p' p j := .of_hasPullback p j
  have hY' : IsNormalCrossingsSupport p' ((q ⁻¹ᵁ X : (pullback p j).Opens) : Set ↥(pullback p j))ᶜ := hY.of_isPullback hsq
  have hsq' : IsPullback (q ∣_ X) ((q ⁻¹ᵁ X).ι ≫ p') (X.ι ≫ p) j := (isPullback_morphismRestrict q X).paste_vert hsq
  have hC' : IsLGroup (primesInvertibleOn (Spec (.of Γ(S, V)))) C := ⟨hC.1, fun ℓ hℓ hd ↦ primesInvertibleOn_subset j (hC.2 ℓ hℓ hd)⟩
  have hp₁ : IsProper p' := MorphismProperty.of_isPullback hsq ‹IsProper p›
  have hp₂ : Flat p' := MorphismProperty.of_isPullback hsq ‹Flat p›
  have hp₃ : LocallyOfFinitePresentation p' := MorphismProperty.of_isPullback hsq ‹LocallyOfFinitePresentation p›
  have hp₄ : GeometricallyReduced p' := MorphismProperty.of_isPullback (P := @GeometricallyReduced) hsq ‹GeometricallyReduced p›
  obtain ⟨T, X₀, g, c, f₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := exists_flatNoetherianModel_locConstGroup p' hY' C hC' H
  refine ⟨_, T, X₀, _, j, inferInstance, q ∣_ X, _, g, c, f₀, ?_, hsq', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

include hY in
/-- The direct images of the quotients of the Galois coverings whose groups are `L`-groups are constructible locally on the base, for a flat `p`. -/
lemma isEtaleLocallyConstructible_pushforward_of_isLGaloisQuotient_of_flat (S' : FEt S) (E : FEt (pullback S'.hom (X.ι ≫ p)))
    (hc : ConnectedSpace ↥(pullback S'.hom (X.ι ≫ p))) (hE : IsLGaloisQuotient (primesInvertibleOn S) E) :
    IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom (X.ι ≫ p))).obj ((etaleYoneda _).obj (fEtObj E))) := by
  have hq : QuasiCompact X.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hL (D : Type u) [Group D] (hD : IsLGroup (primesInvertibleOn S) D) := isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY (compl_compl (X : Set Z)).symm D hD
  obtain ⟨hEc, Q, hQ, r, hC⟩ := hE.exists_isGalois
  have hfin : Finite (Aut Q) := hC.1
  have hH : IsLGroup (primesInvertibleOn S) (autOver r) := hC.of_injective (autOver r).subtype (Subgroup.subtype_injective _)
  exact isEtaleLocallyConstructible_pushforward_of_isQuotient_of_flat (f := X.ι ≫ p) (C := Aut Q) (H := autOver r) (hL _ hC) (hL _ hH)
    (hasFlatNoetherianModels_of_isNormalCrossingsSupport p hY (Aut Q) hC _) (U := fEtObj S') (P := galoisTorsor Q) (π := galoisQuotientMap r)
    (isQuotient_galoisQuotientMap r hEc)

variable [GeometricallyConnected p] [ConnectedSpace S] {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

include hY in
/-- **XIII 4.4, third part**, over any connected base, as SGA states it: let `p : Z ⟶ S` be proper, flat, of finite presentation, with geometrically reduced (that is,
separable) and connected geometric fibres, `S` connected, and `X` the complement of a divisor of `Z` with normal crossings relative to `S`. Let `L` be the set of the primes which
are invertible on `S`. Then the sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (The geometric points have values in separably closed fields; SGA's are
algebraically closed. `Z` does not have to be smooth along `X`.) -/
theorem isProLExact_restrict_of_isProper_of_flat (a : Spec (.of Ω) ⟶ pullback (X.ι ≫ p) s) :
    IsProLExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (X.ι ≫ p) s) a) (FundamentalGroup.map (X.ι ≫ p) (a ≫ pullback.fst (X.ι ≫ p) s)) := by
  have hq : QuasiCompact X.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hX : (X : Set Z) = ((X : Set Z)ᶜ)ᶜ := (compl_compl _).symm
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hred : GeometricallyReduced (X.ι ≫ p) := geometricallyReduced_ι_comp
  have hcs : ConnectedSpace ↥(pullback (X.ι ≫ p) s) := GeometricallyConnected.geometrically_connectedSpace (f := X.ι ≫ p) s _ _ (IsPullback.of_hasPullback _ _)
  exact isProLExact_of_locConstGroup_of_isLocallyZeroAcyclic (isLocallyZeroAcyclic_of_flat _)
    (isZeroAcyclic_of_isNormalCrossingsSupport hY hX) (fun C _ hC ↦ isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY hX C hC)
    (fun S' E hc hE ↦ isEtaleLocallyConstructible_pushforward_of_isLGaloisQuotient_of_flat p hY S' E hc hE) s a

end Main

end SGA.SGA1.ExposeXIII
