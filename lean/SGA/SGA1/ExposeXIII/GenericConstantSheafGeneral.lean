/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.GenericConstantSheafAffine

/-!
# SGA 1, Exposé XIII, 3.1 1) a): generic base change for constant sheaves of sets

Let `S` be an irreducible scheme, `X` and `Y` of finite presentation over `S`, and `f : X ⟶ Y` an `S`-morphism.

* `isGenericallyConstLEZero`: there is a nonempty open subset `W` of `S` such that, over every scheme over `W`, all finite constant sheaves on `X` are cohomologically proper
  for `f` in dimension `≤ 0`.
* `exists_isCohomologicallyProperLEZero_constantSheaf`: XIII 3.1 1) a), without "`f_* F` is constructible".

The steps are those of SGA: reduction to a noetherian base, and to affine schemes. In two places the proof is different. The scheme `X` need not be normal over `S`. And the
descent of the base works along all integral surjective morphisms; SGA uses only étale and radicial ones.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Formal

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y}

/-- A nonempty open subset of an irreducible scheme contains the generic point. -/
lemma genericPoint_mem_of_nonempty [IrreducibleSpace S] {W : S.Opens} (hW : (W : Set S).Nonempty) : genericPoint S ∈ W :=
  ((genericPoint_spec S).mem_open_set_iff W.isOpen).2 (by simpa using hW)

/-- The property is local on `X`, in this sense: it is enough to check it for an étale covering `X₁` of `X`, and for a scheme which covers `X₁ ×_X X₁`. -/
theorem IsGenericallyConstLEZero.of_cover [IrreducibleSpace S] {X₁ X₃ : Scheme.{u}} (p : X₁ ⟶ X) [Etale p] [Surjective p] (r : X₃ ⟶ pullback p p) [Surjective r]
    (H₁ : IsGenericallyConstLEZero s (p ≫ f)) (H₃ : IsGenericallyConstLEZero s (r ≫ pullback.fst p p ≫ p ≫ f)) : IsGenericallyConstLEZero s f := by
  obtain ⟨W₁, hW₁, H₁⟩ := H₁
  obtain ⟨W₃, hW₃, H₃⟩ := H₃
  refine ⟨W₁ ⊓ W₃, ⟨genericPoint S, genericPoint_mem_of_nonempty hW₁, genericPoint_mem_of_nonempty hW₃⟩, fun S' Y' X' t s' g h f' ht hY hX E _ ↦ ?_⟩
  have hp := IsPullback.of_hasPullback p h
  let p' := pullback.snd p h
  let h₁ := pullback.fst p h
  have hX₁ : IsPullback h₁ (p' ≫ f') (p ≫ f) g := (hp.flip.paste_horiz hX.flip).flip
  have k₁ := (isPullback_map_self hp.flip).flip
  have hX₂ := (k₁.flip.paste_horiz hX₁.flip).flip
  let q := pullback.map p' p' p p h₁ h₁ h hp.flip.w hp.flip.w
  have hr := IsPullback.of_hasPullback r q
  have hX₃ := (hr.flip.paste_horiz hX₂.flip).flip
  have hrs : Surjective (pullback.snd r q) := inferInstance
  refine ConstLEZero.of_cover p' (isUniversalQuotient_of_etale p') (H₁ t s' g _ _ (ht.trans Set.inter_subset_left) hY hX₁ E) ?_
  exact ConstLENegOne.of_cover (pullback.snd r q) (H₃ t s' g _ _ (ht.trans Set.inter_subset_right) hY hX₃ E).leNegOne

/-- The property is local on `Y`. -/
theorem IsGenericallyConstLEZero.of_target_cover {Y₁ : Scheme.{u}} (e : Y₁ ⟶ Y) [Etale e] [Surjective e] (H : IsGenericallyConstLEZero (e ≫ s) (pullback.snd f e)) :
    IsGenericallyConstLEZero s f := by
  obtain ⟨W, hW, H⟩ := H
  refine ⟨W, hW, fun S' Y' X' t s' g h f' ht hY hX E _ ↦ ?_⟩
  have he := IsPullback.of_hasPullback e g
  have hes : Surjective (pullback.snd e g) := inferInstance
  refine ConstLEZero.of_etale_cover (ι := Unit) (fun _ ↦ pullback.snd e g) (fun y ↦ ?_) fun _ ↦ ?_
  · obtain ⟨z, hz⟩ := hes.surj y
    exact ⟨(), z, hz⟩
  · have hY₁ : IsPullback (pullback.fst e g) (pullback.snd e g ≫ s') (e ≫ s) t := he.paste_vert hY
    have hX' : IsPullback (pullback.fst f' (pullback.snd e g) ≫ h) (pullback.snd f' (pullback.snd e g)) f (pullback.snd e g ≫ g) :=
      (IsPullback.of_hasPullback f' (pullback.snd e g)).paste_horiz hX
    rw [← he.w] at hX'
    let l : pullback f' (pullback.snd e g) ⟶ pullback f e :=
      pullback.lift (pullback.fst f' (pullback.snd e g) ≫ h) (pullback.snd f' (pullback.snd e g) ≫ pullback.fst e g) (by rw [hX'.w, Category.assoc])
    have hl : IsPullback l (pullback.snd f' (pullback.snd e g)) (pullback.snd f e) (pullback.fst e g) := by
      refine IsPullback.of_right (h₁₂ := pullback.fst f e) (h₂₂ := e) (v₁₃ := f) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f e)
      rw [pullback.lift_fst]
      exact hX'
    exact H t _ _ _ _ ht hY₁ hl E

variable {S₀ X₀ Y₀ : Scheme.{u}} {s₀ : Y₀ ⟶ S₀} {f₀ : X₀ ⟶ Y₀}

/-- Over an open subscheme of the base. -/
theorem IsGenericallyConstLEZero.of_isOpenImmersion (j : S₀ ⟶ S) [IsOpenImmersion j] {gY : Y₀ ⟶ Y} {gX : X₀ ⟶ X} (hY₀ : IsPullback gY s₀ s j)
    (hX₀ : IsPullback gX f₀ f gY) (H : IsGenericallyConstLEZero s₀ f₀) : IsGenericallyConstLEZero s f := by
  obtain ⟨W, ⟨w, hw⟩, H⟩ := H
  refine ⟨j ''ᵁ W, ⟨j w, w, hw, rfl⟩, fun S' Y' X' t s' g h f' ht hY hX E _ ↦ ?_⟩
  let t₀ : S' ⟶ S₀ := IsOpenImmersion.lift j t (ht.trans (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩))
  have ht₀ : t₀ ≫ j = t := IsOpenImmersion.lift_fac _ _ _
  have ht₀W : Set.range t₀ ⊆ (W : Set S₀) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, hw, hwy⟩ := ht ⟨y, rfl⟩
    have h₂ : j (t₀ y) = j w := by
      rw [← Scheme.Hom.comp_apply, ht₀]
      exact hwy.symm
    rw [j.isOpenEmbedding.injective h₂]
    exact hw
  let g₀ : Y' ⟶ Y₀ := hY₀.lift g (s' ≫ t₀) (by rw [hY.w, Category.assoc, ht₀])
  have hg₀ : g₀ ≫ gY = g := hY₀.lift_fst _ _ _
  have hY₁ : IsPullback g₀ s' s₀ t₀ := by
    refine IsPullback.of_right (h₁₂ := gY) (h₂₂ := j) (v₁₃ := s) ?_ (hY₀.lift_snd _ _ _) hY₀
    rw [hg₀, ht₀]
    exact hY
  let h₀ : X' ⟶ X₀ := hX₀.lift h (f' ≫ g₀) (by rw [hX.w, Category.assoc, hg₀])
  have hX₁ : IsPullback h₀ f' f₀ g₀ := by
    refine IsPullback.of_right (h₁₂ := gX) (h₂₂ := gY) (v₁₃ := f) ?_ (hX₀.lift_snd _ _ _) hX₀
    rw [hX₀.lift_fst, hg₀]
    exact hX
  exact H t₀ s' g₀ h₀ f' ht₀W hY₁ hX₁ E

/-- After a dominant change of base. -/
theorem IsGenericallyConstLEZero.of_dominant (c : S ⟶ S₀) [IsDominant c] {gY : Y ⟶ Y₀} {gX : X ⟶ X₀} (hY₀ : IsPullback gY s s₀ c)
    (hX₀ : IsPullback gX f f₀ gY) (H : IsGenericallyConstLEZero s₀ f₀) : IsGenericallyConstLEZero s f := by
  obtain ⟨W, hW, H⟩ := H
  have hd : DenseRange c := c.denseRange
  obtain ⟨x, hx⟩ := hd.exists_mem_open W.isOpen hW
  refine ⟨c ⁻¹ᵁ W, ⟨x, hx⟩, fun S' Y' X' t s' g h f' ht hY hX E _ ↦ ?_⟩
  refine H (t ≫ c) s' (g ≫ gY) (h ≫ gX) f' ?_ (hY.paste_horiz hY₀) (hX.paste_horiz hX₀) E
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact ht ⟨y, rfl⟩

/-- The property descends along an integral surjective change of base. -/
theorem IsGenericallyConstLEZero.of_integral_base (σ : S₀ ⟶ S) [IsIntegralHom σ] [Surjective σ] [IrreducibleSpace S₀] {gY : Y₀ ⟶ Y} {gX : X₀ ⟶ X}
    (hY₀ : IsPullback gY s₀ s σ) (hX₀ : IsPullback gX f₀ f gY) (H : IsGenericallyConstLEZero s₀ f₀) : IsGenericallyConstLEZero s f := by
  obtain ⟨W₀, hW₀, H⟩ := H
  obtain ⟨W, hW, hWW⟩ := exists_opens_preimage_le σ W₀ hW₀
  refine ⟨W, hW, fun S' Y' X' t s' g h f' ht hY hX E _ ↦ ?_⟩
  have hσ := IsPullback.of_hasPullback t σ
  let σ' := pullback.fst t σ
  let t₁ : pullback t σ ⟶ S₀ := pullback.snd t σ
  have hσ'₁ : IsIntegralHom σ' := inferInstance
  have hσ'₂ : Surjective σ' := inferInstance
  have ht₁ : Set.range t₁ ⊆ (W₀ : Set S₀) := by
    rintro _ ⟨y, rfl⟩
    refine hWW ?_
    change σ (t₁ y) ∈ W
    rw [← Scheme.Hom.comp_apply, ← hσ.w, Scheme.Hom.comp_apply]
    exact ht ⟨_, rfl⟩
  have hY₂ := IsPullback.of_hasPullback s' σ'
  have hX₂ := IsPullback.of_hasPullback f' (pullback.fst s' σ')
  refine ConstLEZero.of_integral_base (σ := σ') hY₂ hX₂ ?_
  let g₁ : pullback s' σ' ⟶ Y₀ := hY₀.lift (pullback.fst s' σ' ≫ g) (pullback.snd s' σ' ≫ t₁) (by
    rw [Category.assoc, hY.w, hY₂.w_assoc, Category.assoc, hσ.w])
  have hg₁ : g₁ ≫ gY = pullback.fst s' σ' ≫ g := hY₀.lift_fst _ _ _
  have hY₁ : IsPullback g₁ (pullback.snd s' σ') s₀ t₁ := by
    refine IsPullback.of_right (h₁₂ := gY) (h₂₂ := σ) (v₁₃ := s) ?_ (hY₀.lift_snd _ _ _) hY₀
    rw [hg₁, ← hσ.w]
    exact hY₂.paste_horiz hY
  let h₁ : pullback f' (pullback.fst s' σ') ⟶ X₀ := hX₀.lift (pullback.fst f' _ ≫ h) (pullback.snd f' _ ≫ g₁) (by
    rw [Category.assoc, hX.w, hX₂.w_assoc, Category.assoc, hg₁])
  have hX₁ : IsPullback h₁ (pullback.snd f' (pullback.fst s' σ')) f₀ g₁ := by
    refine IsPullback.of_right (h₁₂ := gX) (h₂₂ := gY) (v₁₃ := f) ?_ (hX₀.lift_snd _ _ _) hX₀
    rw [hX₀.lift_fst, hg₁]
    exact hX₂.paste_horiz hX
  exact H t₁ _ g₁ h₁ _ ht₁ hY₁ hX₁ E

end Formal

section Noetherian

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {X Y : Scheme.{u}} (qY : Y ⟶ Spec (.of A)) [LocallyOfFiniteType qY] [QuasiCompact qY]
  (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]

omit [QuasiCompact qY] in
/-- The case where `Y` is affine. -/
lemma isGenericallyConstLEZero_of_isAffine_target [IsAffine Y] : IsGenericallyConstLEZero qY f := by
  have hYn : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian qY
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨X₁, p, hp, hpe, hX₁⟩ := X.exists_hom_isAffine_of_isZariskiLocalAtSource @Etale
  have hpq : QuasiCompact p := inferInstance
  have hc : CompactSpace ↥(pullback p p) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst p p)
  obtain ⟨X₃, r, hr, hre, hX₃⟩ := (pullback p p).exists_hom_isAffine_of_isZariskiLocalAtSource @Etale
  have hirr : IrreducibleSpace (Spec (.of A)) := by
    have : IsDomain (CommRingCat.of A) := inferInstanceAs (IsDomain A)
    infer_instance
  exact IsGenericallyConstLEZero.of_cover p r (isGenericallyConstLEZero_of_isAffine qY (p ≫ f)) (isGenericallyConstLEZero_of_isAffine qY _)

/-- **XIII 3.1 1) a), without "`f_* F` is constructible", over a noetherian domain.** -/
theorem isGenericallyConstLEZero_of_isDomain : IsGenericallyConstLEZero qY f := by
  have hYn : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian qY
  have hYc : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace qY
  obtain ⟨Y₁, e, he, hee, hY₁⟩ := Y.exists_hom_isAffine_of_isZariskiLocalAtSource @Etale
  have heq : QuasiCompact e := inferInstance
  exact IsGenericallyConstLEZero.of_target_cover e (isGenericallyConstLEZero_of_isAffine_target (e ≫ qY) (pullback.snd f e))

end Noetherian

section General

variable {S X Y : Scheme.{u}} [IrreducibleSpace S] (pY : Y ⟶ S) [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y)
  [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f]

/-- The case of an affine base. -/
lemma isGenericallyConstLEZero_of_affine_base {A : CommRingCat.{u}} [IrreducibleSpace (Spec A)] {X Y : Scheme.{u}} (pY : Y ⟶ Spec A) [LocallyOfFinitePresentation pY]
    [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y) [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] : IsGenericallyConstLEZero pY f := by
  -- a noetherian model
  let E := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let c := Algebra.FGSubalgebra.specCone ℤ A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  let pY' : Y ⟶ c.pt := pY
  have hpY₁ : LocallyOfFinitePresentation pY' := ‹LocallyOfFinitePresentation pY›
  have hpY₂ : QuasiCompact pY' := ‹QuasiCompact pY›
  have hpY₃ : QuasiSeparated pY' := ‹QuasiSeparated pY›
  obtain ⟨j, Yj, qj, eY, _, _, _, hYj⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc pY'
  have := Scheme.compactSpace_baseChangeDiagram (E := E) qj
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) qj
  let D := Scheme.baseChangeDiagramOver E qj
  let C := Scheme.baseChangeConeOver hYj
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc hYj
  let f' : X ⟶ C.pt := f
  have hf₁ : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  have hf₂ : QuasiCompact f' := ‹QuasiCompact f›
  have hf₃ : QuasiSeparated f' := ‹QuasiSeparated f›
  obtain ⟨o, Xo, fo, eX, _, _, _, hXo⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hC f'
  let pD : D.obj o ⟶ E.obj o.left := pullback.snd qj (E.map o.hom)
  have hD : IsPullback (C.π.app o) pY' pD (c.π.app o.left) := Scheme.isPullback_baseChangeCone hYj o
  have hpD₁ : LocallyOfFinitePresentation pD := MorphismProperty.pullback_snd _ _ ‹_›
  have hpD₂ : QuasiCompact pD := MorphismProperty.pullback_snd _ _ ‹_›
  let A₀ : Subalgebra ℤ A := o.left.unop.1
  have hA₀ : A₀.FG := o.left.unop.2
  have hft : Algebra.FiniteType ℤ A₀ := (Subalgebra.fg_iff_finiteType _).1 hA₀
  have hA₀n : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℤ A₀
  let S₀ : Scheme.{u} := Spec (.of A₀)
  let c₀ : Spec A ⟶ S₀ := Spec.map (CommRingCat.ofHom A₀.val.toRingHom)
  have hc₀ : IsDominant c₀ := by
    refine ⟨?_⟩
    have h₁ : Function.Injective A₀.val.toRingHom := Subtype.val_injective
    have h₂ : DenseRange (PrimeSpectrum.comap A₀.val.toRingHom) :=
      (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
        rw [(RingHom.injective_iff_ker_eq_bot _).1 h₁]
        exact bot_le)
    exact h₂
  have hS₀ : IrreducibleSpace S₀ := by
    have h₁ : IsIrreducible (Set.univ : Set S₀) := by
      have h₂ : IsIrreducible (Set.range c₀) := by
        rw [← Set.image_univ]
        exact (irreducibleSpace_def _ |>.1 inferInstance).image _ c₀.continuous.continuousOn
      have h₃ := h₂.closure
      rwa [hc₀.denseRange.closure_range] at h₃
    exact (irreducibleSpace_def _).2 h₁
  -- the reduced base
  let I := nilradical A₀
  have hI : I.IsPrime := (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical).1 hS₀
  let A₁ := A₀ ⧸ I
  have hA₁ : IsDomain A₁ := Ideal.Quotient.isDomain I
  let σ : Spec (.of A₁) ⟶ S₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hσ₁ : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hσ₂ : Surjective σ := by
    refine ⟨fun P ↦ ?_⟩
    have h₁ : P ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact fun a ha ↦ nilradical_le_prime P.asIdeal ha
    exact h₁
  have hirr : IrreducibleSpace (Spec (.of A₁)) := by
    have : IsDomain (CommRingCat.of A₁) := inferInstanceAs (IsDomain A₁)
    infer_instance
  have hY₁ := IsPullback.of_hasPullback pD σ
  have hX₁ := IsPullback.of_hasPullback fo (pullback.fst pD σ)
  have key : IsGenericallyConstLEZero (pullback.snd pD σ) (pullback.snd fo (pullback.fst pD σ)) := isGenericallyConstLEZero_of_isDomain _ _
  have key₀ : IsGenericallyConstLEZero pD fo := IsGenericallyConstLEZero.of_integral_base σ hY₁ hX₁ key
  exact IsGenericallyConstLEZero.of_dominant c₀ hD hXo key₀

/-- **XIII 3.1 1) a), without "`f_* F` is constructible"**: let `S` be irreducible, `X` and `Y` of finite presentation over `S`, and `f : X ⟶ Y` an `S`-morphism. Over every
scheme over a certain nonempty open subset of `S`, all finite constant sheaves on `X` are cohomologically proper for `f` in dimension `≤ 0`. -/
theorem isGenericallyConstLEZero : IsGenericallyConstLEZero pY f := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint S)) isOpen_univ
  let j : Spec Γ(S, U) ⟶ S := hU.fromSpec
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hirr : IrreducibleSpace (Spec Γ(S, U)) := by
    have hne : Nonempty (Spec Γ(S, U)) := by
      have h₁ : genericPoint S ∈ Set.range j := by
        have h₂ : Set.range j = (U : Set S) := hU.range_fromSpec
        rw [h₂]
        exact hηU
      exact ⟨h₁.choose⟩
    exact j.isOpenEmbedding.irreducibleSpace
  have hY := IsPullback.of_hasPullback pY j
  have hX := IsPullback.of_hasPullback f (pullback.fst pY j)
  exact IsGenericallyConstLEZero.of_isOpenImmersion j hY hX (isGenericallyConstLEZero_of_affine_base (pullback.snd pY j) (pullback.snd f (pullback.fst pY j)))

/-- XIII 3.1 1) a), without "`f_* F` is constructible", in the form of the repository's statement `GenericCohomologicalPropernessStatement`. -/
theorem exists_isCohomologicallyProperLEZero_constantSheaf (pX : X ⟶ S) (hf : f ≫ pY = pX) :
    ∃ S' : S.Opens, (S' : Set S).Nonempty ∧ ∀ (E : Type u) [Finite E],
      IsCohomologicallyProperLEZero (pullback.snd pY S'.ι) (pullback.map pX S'.ι pY S'.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))
        ((constantSheaf (pullback pX S'.ι).smallEtaleTopology (Type u)).obj E) := by
  obtain ⟨W, hW, H⟩ := isGenericallyConstLEZero pY f
  refine ⟨W, hW, fun E _ ↦ constLEZero_iff_constantSheaf.1 ?_⟩
  have hX : IsPullback (pullback.fst pX W.ι) (pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp)) f (pullback.fst pY W.ι) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd pY W.ι) (v₂₂ := pY) (h₃₁ := W.ι) ?_ (by simp) (IsPullback.of_hasPullback pY W.ι)
    have h₁ : pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp) ≫ pullback.snd pY W.ι = pullback.snd pX W.ι := by simp
    rw [h₁, hf]
    exact IsPullback.of_hasPullback pX W.ι
  exact H W.ι _ _ _ _ (by rw [Scheme.Opens.range_ι]) (IsPullback.of_hasPullback pY W.ι) hX E

end General

end SGA.SGA1.ExposeXIII
