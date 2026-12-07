/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.IntegralAwaySubalgebra
import SGA.Foundations.Limits.ProperSmoothModel
import SGA.Foundations.Limits.SpreadingOutNoetherian
import SGA.SGA1.ExposeXIII.GenericZeroAcyclicity
import SGA.SGA1.ExposeXIII.ResolutionCover

/-!
# SGA 1, Exposé XIII, 3.3: generic local `1`-asphericity

Let `S` be an irreducible scheme and `f : X ⟶ S` a morphism of finite presentation. Suppose that the schemes of finite type over an algebraic closure of the residue
field of the generic point, of dimension at most the dimension of the generic fibre, can be desingularized.

* `exists_isUniversallyLocallyOneAspherical`: there is a nonempty open subset of `S` over which `f` is universally locally `1`-aspherical, for the primes which are
  invertible on `S`.
* `genericLocalAsphericityStatement`: the statement of XIII 3.3.

## The proof

1. Over an algebraic closure `K` of the residue field, there is a proper surjective `Y ⟶ X` with `Y` smooth (`exists_isProper_surjective_smooth`).
2. It is defined over a finitely generated subalgebra of `K`, which is integral over an open part of `S`.
3. Over an open part, `X`, `Y ×_X Y` and `Y ×_X Y ×_X Y` are locally `0`-acyclic (`exists_isUniversallyLocallyZeroAcyclic`).
4. So `X` is locally `1`-aspherical (`isUniversallyLocallyOneAspherical_of_isProper_of_surjective`).
5. This passes from the integral extension to `S` (`isUniversallyLocallyAcyclicFor_of_isIntegralHom_base`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Points

/-- If a geometric point of `T` is algebraic as a point of `T'`, it is algebraic. -/
lemma isAlgebraicPoint_of_comp {T T' : Scheme.{u}} {K : Type u} [Field K] (τ : Spec (.of K) ⟶ T) (i : T ⟶ T') (h : (τ ≫ i).IsAlgebraicPoint) : τ.IsAlgebraicPoint := by
  have key (x : T') (e : T'.residueField x ⟶ .of K) (he : Spec.map e ≫ T'.fromSpecResidueField x = τ ≫ i) : e.hom.IsIntegral := by
    have hx : x = (τ ≫ i).imagePoint := by
      rw [← (τ ≫ i).apply_eq_imagePoint (closedPoint K), ← he, Scheme.Hom.comp_apply]
      exact (Scheme.fromSpecResidueField_apply _ _).symm
    subst hx
    have h₁ : e = (τ ≫ i).residueFieldEmbedding := by
      apply Spec.map_injective
      rw [← cancel_mono (T'.fromSpecResidueField (τ ≫ i).imagePoint), he, (τ ≫ i).fromSpecResidueField_eq]
    rw [h₁]
    exact h
  have h₁ := key (i τ.imagePoint) (i.residueFieldMap τ.imagePoint ≫ τ.residueFieldEmbedding) (by
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, τ.fromSpecResidueField_eq])
  exact RingHom.IsIntegral.tower_top _ _ h₁

/-- A larger set of primes gives a stronger condition. -/
lemma isOneAspherical_mono {L L' : Set ℕ} (hL : L ⊆ L') : IsOneAspherical.{u} L' ≤ IsOneAspherical L := by
  intro Z h
  refine ⟨h.1, fun Ω _ _ z ↦ ?_⟩
  have h₁ := h.2 Ω z
  refine ⟨fun x y ↦ ?_⟩
  have key (g : FundamentalGroup z) : g ∈ proLKernel L (FundamentalGroup z) := by
    have h₂ : g ∈ proLKernel L' (FundamentalGroup z) :=
      (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim (α := ProLQuotient L' (FundamentalGroup z)) _ _)
    rw [mem_proLKernel] at h₂ ⊢
    exact fun N hN hNo hNL ↦ h₂ N hN hNo ⟨hNL.1, fun p hp hpd ↦ hL (hNL.2 p hp hpd)⟩
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  exact ((QuotientGroup.eq_one_iff x).2 (key x)).trans ((QuotientGroup.eq_one_iff y).2 (key y)).symm

/-- A prime which is invertible on `S` is invertible on every `S`-scheme. -/
lemma primesInvertibleOn_subset {S T : Scheme.{u}} (g : T ⟶ S) : primesInvertibleOn S ⊆ primesInvertibleOn T := by
  intro ℓ hℓ
  refine ⟨hℓ.1, fun t ht ↦ hℓ.2 (g t) ?_⟩
  have h₁ := (ringChar.spec (T.residueField t) ℓ).2 (by rw [ht])
  have h₂ : ((ℓ : ℕ) : S.residueField (g t)) = 0 := by
    refine (g.residueFieldMap t).hom.injective ?_
    rw [map_natCast, map_zero]
    exact h₁
  have h₃ : ringChar (S.residueField (g t)) ∣ ℓ := (ringChar.spec _ ℓ).1 h₂
  rcases (Nat.dvd_prime hℓ.1).1 h₃ with h₄ | h₄
  · have h₅ : ((1 : ℕ) : S.residueField (g t)) = 0 := by
      rw [← h₄]
      exact ringChar.Nat.cast_ringChar
    rw [Nat.cast_one] at h₅
    exact absurd h₅ one_ne_zero
  · exact h₄

end Points

section Le

variable {P : ObjectProperty Scheme.{u}} {X S : Scheme.{u}} {f : X ⟶ S}

/-- Universal local acyclicity over a smaller open subset, for any base change. -/
lemma isUniversallyLocallyAcyclicFor_of_isPullback_le {V W : S.Opens} (hVW : W ≤ V) (h : (pullback.snd f V.ι).IsUniversallyLocallyAcyclicFor P)
    {XW : Scheme.{u}} {c : XW ⟶ X} {fW : XW ⟶ (W : Scheme.{u})} (hsq : IsPullback c fW f W.ι) : fW.IsUniversallyLocallyAcyclicFor P := by
  let e := S.homOfLE hVW
  have he : e ≫ V.ι = W.ι := S.homOfLE_ι hVW
  have hV : IsPullback (pullback.fst f V.ι) (pullback.snd f V.ι) f V.ι := IsPullback.of_hasPullback _ _
  let l : XW ⟶ pullback f V.ι := hV.lift c (fW ≫ e) (by rw [Category.assoc, he, hsq.w])
  have hl₁ : l ≫ pullback.fst f V.ι = c := hV.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd f V.ι = fW ≫ e := hV.lift_snd _ _ _
  have hl : IsPullback l fW (pullback.snd f V.ι) e := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f V.ι) (h₂₂ := V.ι) (v₁₃ := f) ?_ hl₂ hV
    rw [hl₁, he]
    exact hsq
  exact h.of_isPullback hl

end Le

section Cover

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- **XIII 3.3, the last steps**: let `h : S₁ ⟶ U₀` be integral and surjective, `j : U₀ ⟶ S` an open immersion and `S₁` irreducible. Suppose that there is a proper
surjective `Y ⟶ X ×_S S₁` of finite presentation, with `Y` smooth over `S₁`. Then `f` is universally locally `1`-aspherical over a nonempty open subset of `S`. -/
theorem exists_isUniversallyLocallyOneAspherical_of_cover [LocallyOfFiniteType f] [QuasiCompact f] {S₁ U₀ X₁ Y₁ : Scheme.{u}} [IrreducibleSpace S₁] (h : S₁ ⟶ U₀)
    [IsIntegralHom h] [Surjective h] (j : U₀ ⟶ S) [IsOpenImmersion j] {g₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ S₁} (hX₁ : IsPullback g₁ f₁ f (h ≫ j)) (p : Y₁ ⟶ X₁) [IsProper p]
    [Surjective p] [LocallyOfFinitePresentation p] (hs : Smooth (p ≫ f₁)) :
    ∃ V : S.Opens, (V : Set S).Nonempty ∧ IsUniversallyLocallyOneAspherical (primesInvertibleOn S) (pullback.snd f V.ι) := by
  have hft₁ : LocallyOfFiniteType f₁ := MorphismProperty.of_isPullback hX₁ ‹_›
  have hqc₁ : QuasiCompact f₁ := MorphismProperty.of_isPullback hX₁ ‹_›
  -- an open subset over which the schemes are locally `0`-acyclic
  let F₂ := (pullback.fst p p ≫ p) ≫ f₁
  let F₃ := (pullback.fst (pullback.fst p p ≫ p) p ≫ pullback.fst p p ≫ p) ≫ f₁
  have hF₂₁ : LocallyOfFiniteType F₂ := inferInstanceAs (LocallyOfFiniteType ((pullback.fst p p ≫ p) ≫ f₁))
  have hF₂₂ : QuasiCompact F₂ := inferInstanceAs (QuasiCompact ((pullback.fst p p ≫ p) ≫ f₁))
  have hF₃₁ : LocallyOfFiniteType F₃ := inferInstanceAs (LocallyOfFiniteType ((pullback.fst (pullback.fst p p ≫ p) p ≫ pullback.fst p p ≫ p) ≫ f₁))
  have hF₃₂ : QuasiCompact F₃ := inferInstanceAs (QuasiCompact ((pullback.fst (pullback.fst p p ≫ p) p ≫ pullback.fst p p ≫ p) ≫ f₁))
  obtain ⟨V₁, hV₁, k₁⟩ := exists_isUniversallyLocallyZeroAcyclic f₁
  obtain ⟨V₂, hV₂, k₂⟩ := exists_isUniversallyLocallyZeroAcyclic F₂
  obtain ⟨V₃, hV₃, k₃⟩ := exists_isUniversallyLocallyZeroAcyclic F₃
  have hV : ((V₁ ⊓ V₂ ⊓ V₃ : S₁.Opens) : Set S₁).Nonempty := by
    have e₁ : genericPoint S₁ ∈ V₁ := ((genericPoint_spec S₁).mem_open_set_iff V₁.isOpen).2 (by simpa using hV₁)
    have e₂ : genericPoint S₁ ∈ V₂ := ((genericPoint_spec S₁).mem_open_set_iff V₂.isOpen).2 (by simpa using hV₂)
    have e₃ : genericPoint S₁ ∈ V₃ := ((genericPoint_spec S₁).mem_open_set_iff V₃.isOpen).2 (by simpa using hV₃)
    exact ⟨genericPoint S₁, ⟨e₁, e₂⟩, e₃⟩
  obtain ⟨W, hW, hWV⟩ := exists_opens_preimage_le h (V₁ ⊓ V₂ ⊓ V₃) hV
  have hW₁ : h ⁻¹ᵁ W ≤ V₁ := hWV.trans (inf_le_left.trans inf_le_left)
  have hW₂ : h ⁻¹ᵁ W ≤ V₂ := hWV.trans (inf_le_left.trans inf_le_right)
  have hW₃ : h ⁻¹ᵁ W ≤ V₃ := hWV.trans inf_le_right
  -- the base change to the inverse image of `W`
  let ι := (h ⁻¹ᵁ W).ι
  let X₂ := pullback f₁ ι
  let f₂ : X₂ ⟶ (h ⁻¹ᵁ W : Scheme.{u}) := pullback.snd f₁ ι
  have hX₂ : IsPullback (pullback.fst f₁ ι) f₂ f₁ ι := IsPullback.of_hasPullback _ _
  let p₂ : pullback p (pullback.fst f₁ ι) ⟶ X₂ := pullback.snd p (pullback.fst f₁ ι)
  have ha : IsPullback (pullback.fst p (pullback.fst f₁ ι)) p₂ p (pullback.fst f₁ ι) := IsPullback.of_hasPullback _ _
  obtain ⟨c₂, hc₂⟩ := isPullback_fst_comp ha ha
  obtain ⟨c₃, hc₃⟩ := isPullback_fst_comp ha hc₂
  have m₁ : f₂.IsUniversallyLocallyZeroAcyclic := isUniversallyLocallyAcyclicFor_of_isPullback_le hW₁ k₁ hX₂
  have m₂ : ((pullback.fst p₂ p₂ ≫ p₂) ≫ f₂).IsUniversallyLocallyZeroAcyclic := isUniversallyLocallyAcyclicFor_of_isPullback_le hW₂ k₂ (hc₂.paste_vert hX₂)
  have m₃ : ((pullback.fst (pullback.fst p₂ p₂ ≫ p₂) p₂ ≫ pullback.fst p₂ p₂ ≫ p₂) ≫ f₂).IsUniversallyLocallyZeroAcyclic :=
    isUniversallyLocallyAcyclicFor_of_isPullback_le hW₃ k₃ (hc₃.paste_vert hX₂)
  have hs₂ : Smooth (p₂ ≫ f₂) := MorphismProperty.of_isPullback (ha.paste_vert hX₂) hs
  have m₀ : IsUniversallyLocallyOneAspherical (primesInvertibleOn S) (p₂ ≫ f₂) :=
    (localAsphericitySmoothStatement (p₂ ≫ f₂)).of_le (isOneAspherical_mono (primesInvertibleOn_subset (ι ≫ h ≫ j)))
  have m : IsUniversallyLocallyOneAspherical (primesInvertibleOn S) f₂ := isUniversallyLocallyOneAspherical_of_isProper_of_surjective p₂ m₁ m₀ m₂ m₃
  -- from the integral extension to `W`, and to `S`
  let hW' : (h ⁻¹ᵁ W : Scheme.{u}) ⟶ W := h ∣_ W
  have hi : IsIntegralHom hW' := inferInstance
  have hsu : Surjective hW' := MorphismProperty.of_isPullback (isPullback_morphismRestrict h W).flip ‹_›
  let jW : (W : Scheme.{u}) ⟶ S := W.ι ≫ j
  have hjW : IsPullback (pullback.fst f jW) (pullback.snd f jW) f jW := IsPullback.of_hasPullback _ _
  have hbig : IsPullback (pullback.fst f₁ ι ≫ g₁) f₂ f (hW' ≫ jW) := by
    have e₁ : hW' ≫ jW = ι ≫ h ≫ j := by
      simp only [hW', jW, ι]
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    rw [e₁]
    exact hX₂.paste_horiz hX₁
  let l : X₂ ⟶ pullback f jW := hjW.lift (pullback.fst f₁ ι ≫ g₁) (f₂ ≫ hW') (hbig.w.trans (Category.assoc _ _ _).symm)
  have hl₁ : l ≫ pullback.fst f jW = pullback.fst f₁ ι ≫ g₁ := hjW.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd f jW = f₂ ≫ hW' := hjW.lift_snd _ _ _
  have hl : IsPullback l f₂ (pullback.snd f jW) hW' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f jW) (h₂₂ := jW) (v₁₃ := f) ?_ hl₂ hjW
    rw [hl₁]
    exact hbig
  have n : IsUniversallyLocallyOneAspherical (primesInvertibleOn S) (pullback.snd f jW) :=
    isUniversallyLocallyAcyclicFor_of_isIntegralHom_base (isRadicialInvariant_isOneAspherical _) hl m
  refine ⟨jW.opensRange, ?_, isUniversallyLocallyAcyclicFor_opensRange hjW n⟩
  obtain ⟨w, hw⟩ := hW
  exact ⟨jW ⟨w, hw⟩, ⟨w, hw⟩, rfl⟩

end Cover

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Let `A` be a ring with irreducible spectrum, and `κ : A → K` a map to a field, given by the generic point. The kernel of `κ` consists of nilpotent elements. -/
lemma isNilpotent_of_map_eq_zero {A : CommRingCat.{u}} [IrreducibleSpace (Spec A)] {K : Type u} [Field K] (κ : A ⟶ .of K)
    (hκ : Spec.map κ (closedPoint K) = genericPoint (Spec A)) (a : A) (ha : κ.hom a = 0) : IsNilpotent a := by
  have h₁ : PrimeSpectrum.basicOpen a = ⊥ := by
    by_contra hne
    have h₂ : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact fun h ↦ hne (TopologicalSpace.Opens.ext h)
    have h₃ : genericPoint (Spec A) ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) :=
      ((genericPoint_spec (Spec A)).mem_open_set_iff (PrimeSpectrum.basicOpen a).isOpen).2 (by simpa using h₂)
    rw [← hκ] at h₃
    have h₄ : a ∉ (Spec.map κ (closedPoint K) : PrimeSpectrum A).asIdeal := h₃
    refine h₄ ?_
    change κ.hom a ∈ maximalIdeal K
    rw [ha]
    exact zero_mem _
  exact (PrimeSpectrum.basicOpen_eq_bot_iff a).1 h₁

/-- **XIII 3.3**: let `S` be irreducible and `f : X ⟶ S` of finite presentation. Let `K` be an algebraically closed field which is algebraic over the residue field of the
generic point of `S`. If the integral schemes of finite type over `K` of dimension at most `d` can be desingularized, and the fibre of `X` over `K` has dimension at most
`d`, there is a nonempty open subset of `S` over which `f` is universally locally `1`-aspherical, for the primes which are invertible on `S`. -/
theorem exists_isUniversallyLocallyOneAspherical [IrreducibleSpace S] [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] {K : Type u} [Field K]
    [IsAlgClosed K] (ρ : Spec (.of K) ⟶ S) (hρ : ρ.IsAlgebraicPoint) (hgen : ρ (closedPoint K) = genericPoint S) {d : WithBot ℕ∞} (hd : DesingularizableUpTo K d)
    (hX : topologicalKrullDim ↥(pullback f ρ : Scheme.{u}) ≤ d) :
    ∃ V : S.Opens, (V : Set S).Nonempty ∧ IsUniversallyLocallyOneAspherical (primesInvertibleOn S) (pullback.snd f V.ι) := by
  -- the resolution over `K`
  let XK := pullback f ρ
  let pK : XK ⟶ Spec (.of K) := pullback.snd f ρ
  have hXK : IsPullback (pullback.fst f ρ) pK f ρ := IsPullback.of_hasPullback _ _
  have hpK : LocallyOfFiniteType pK := inferInstance
  have hpK' : QuasiCompact pK := inferInstance
  obtain ⟨Y, u, hu₁, hu₂, hu₃⟩ := exists_isProper_surjective_smooth pK hd hX
  have hXKn : IsLocallyNoetherian XK := LocallyOfFiniteType.isLocallyNoetherian pK
  have hu₄ : LocallyOfFinitePresentation u := inferInstance
  -- an affine open subset of `S`
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint S)) isOpen_univ
  let A : CommRingCat.{u} := Γ(S, U)
  let j : Spec A ⟶ S := hU.fromSpec
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hjr : Set.range j = (U : Set S) := hU.range_fromSpec
  have hirr : IrreducibleSpace (Spec A) := by
    have hne : Nonempty (Spec A) := by
      have h₁ : genericPoint S ∈ Set.range j := by rw [hjr]; exact hηU
      exact ⟨h₁.choose⟩
    exact j.isOpenEmbedding.irreducibleSpace
  let ρA : Spec (.of K) ⟶ Spec A := IsOpenImmersion.lift j ρ (by
    rintro _ ⟨z, rfl⟩
    rw [hjr, Subsingleton.elim z (closedPoint K), hgen]
    exact hηU)
  have hρA : ρA ≫ j = ρ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨κ, hκ⟩ := Spec.map_surjective ρA
  have hκa : (Spec.map κ).IsAlgebraicPoint := isAlgebraicPoint_of_comp _ j (by rw [hκ, hρA]; exact hρ)
  have hκg : Spec.map κ (closedPoint K) = genericPoint (Spec A) := by
    refine j.injective ?_
    rw [← Scheme.Hom.comp_apply, hκ, hρA, hgen]
    exact (genericPoint_eq_of_isOpenImmersion j).symm
  let _ : Algebra A K := κ.hom.toAlgebra
  have hκ' : CommRingCat.ofHom (algebraMap A K) = κ := rfl
  have halg : ∀ z : K, ∃ q : Polynomial A, q.map (algebraMap A K) ≠ 0 ∧ Polynomial.aeval z q = 0 := exists_polynomial_of_isAlgebraicPoint κ hκa
  -- the resolution is defined over a finitely generated subalgebra of `K`
  let E := Algebra.FGSubalgebra.schemeDiagram A K
  let c := Algebra.FGSubalgebra.specCone A K
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone A K
  let j₀ : (Algebra.FGSubalgebra A K)ᵒᵖ := op ⟨⊥, Subalgebra.fg_bot⟩
  let s (i : (Algebra.FGSubalgebra A K)ᵒᵖ) : E.obj i ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A i.unop.1))
  have hcs (i) : c.π.app i ≫ s i = ρA := by
    rw [← hκ]
    exact (Spec.map_comp _ _).symm
  have hEs {i i' : (Algebra.FGSubalgebra A K)ᵒᵖ} (g : i ⟶ i') : E.map g ≫ s i' = s i := (Spec.map_comp _ _).symm
  let X₀ := pullback f (s j₀ ≫ j)
  let q₀ : X₀ ⟶ E.obj j₀ := pullback.snd f (s j₀ ≫ j)
  have hX₀ : IsPullback (pullback.fst f (s j₀ ≫ j)) q₀ f (s j₀ ≫ j) := IsPullback.of_hasPullback _ _
  have hρ₀ : c.π.app j₀ ≫ s j₀ ≫ j = ρ := by rw [reassoc_of% hcs j₀, hρA]
  let pK' : XK ⟶ c.pt := pK
  let e₀ : XK ⟶ X₀ := hX₀.lift (pullback.fst f ρ) (pK' ≫ c.π.app j₀) (by
    rw [Category.assoc, hρ₀]
    exact hXK.w)
  have he₀ : e₀ ≫ pullback.fst f (s j₀ ≫ j) = pullback.fst f ρ := hX₀.lift_fst _ _ _
  have he₀' : e₀ ≫ q₀ = pK' ≫ c.π.app j₀ := hX₀.lift_snd _ _ _
  have hK₀ : IsPullback e₀ pK' q₀ (c.π.app j₀) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f (s j₀ ≫ j)) (h₂₂ := s j₀ ≫ j) (v₁₃ := f) ?_ he₀' hX₀
    rw [he₀, hρ₀]
    exact hXK
  obtain ⟨k, g, Yk, uk, hk₁, hk₂, hk₃, hk₄⟩ := Scheme.exists_proper_smooth_model hc q₀ hK₀ u hu₃
  -- which becomes integral over an open part of `S`
  obtain ⟨a, D', ha, hD, -, φ, hφ, hφi⟩ := Subalgebra.exists_isIntegral_away halg k.unop.1 k.unop.2
  let S₁ : Scheme.{u} := Spec (.of D')
  let U₀ : Scheme.{u} := Spec (.of (Localization.Away a))
  let h : S₁ ⟶ U₀ := Spec.map (CommRingCat.ofHom φ)
  let i₀ : U₀ ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  have hi₀ : IsOpenImmersion i₀ := AlgebraicGeometry.IsOpenImmersion.of_isLocalization a
  have hhi : IsIntegralHom h := IsIntegralHom.SpecMap_iff.2 hφi
  have hS₁ : IrreducibleSpace S₁ := by
    have hdom : IsDomain (CommRingCat.of D') := inferInstanceAs (IsDomain D')
    infer_instance
  have hhs : Surjective h := by
    refine ⟨fun P ↦ ?_⟩
    let _ : Algebra (Localization.Away a) D' := φ.toAlgebra
    have hint : Algebra.IsIntegral (Localization.Away a) D' := ⟨hφi⟩
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := Localization.Away a) (S := D') (P := P.asIdeal) (I := ⊥) (by
      intro z hz
      have hz0 : φ z = 0 := hz
      obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj (Submonoid.powers a) z
      have h₁ : κ.hom b = 0 := by
        have h₂ : φ (algebraMap A (Localization.Away a) b) = 0 := by rw [← hbt, map_mul, hz0, zero_mul]
        have h₃ : algebraMap A D' b = 0 := by rw [← hφ, RingHom.comp_apply, h₂]
        exact congrArg D'.val h₃
      have h₂ : IsNilpotent (algebraMap A (Localization.Away a) b) := (isNilpotent_of_map_eq_zero κ hκg b h₁).map _
      rw [← hbt] at h₂
      obtain ⟨n, hn⟩ := h₂
      have h₃ : z * algebraMap A (Localization.Away a) t ∈ P.asIdeal := P.2.mem_of_pow_mem n (by rw [hn]; exact zero_mem _)
      refine (P.2.mem_or_mem h₃).resolve_right fun hmem ↦ P.2.ne_top ?_
      exact Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.map_units _ t))
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩
  let s₁ : S₁ ⟶ E.obj k := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hD).toRingHom)
  have hs₁ : s₁ ≫ s k = h ≫ i₀ := by
    refine ((Spec.map_comp _ _).symm.trans ?_).trans (Spec.map_comp _ _)
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b ↦ congr($hφ b).symm))
  -- the schemes over it
  let Xk := pullback q₀ (E.map g)
  have hXk : IsPullback (pullback.fst q₀ (E.map g) ≫ pullback.fst f (s j₀ ≫ j)) (pullback.snd q₀ (E.map g)) f (s k ≫ j) := by
    have h₁ := (IsPullback.of_hasPullback q₀ (E.map g)).paste_horiz hX₀
    rwa [reassoc_of% hEs g] at h₁
  let m := pullback.snd q₀ (E.map g)
  let X₁ := pullback m s₁
  have hX₁ : IsPullback (pullback.fst m s₁) (pullback.snd m s₁) m s₁ := IsPullback.of_hasPullback _ _
  have hX₁' := hX₁.paste_horiz hXk
  have hs₁j : s₁ ≫ s k ≫ j = h ≫ i₀ ≫ j := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hs₁).trans (Category.assoc _ _ _))
  rw [hs₁j] at hX₁'
  let p₁ : pullback uk (pullback.fst m s₁) ⟶ X₁ := pullback.snd uk (pullback.fst m s₁)
  have hp₁ : IsProper p₁ := MorphismProperty.pullback_snd _ _ hk₁
  have hp₂ : Surjective p₁ := MorphismProperty.pullback_snd _ _ hk₂
  have hp₃ : LocallyOfFinitePresentation p₁ := MorphismProperty.pullback_snd _ _ hk₃
  have hp₄ : Smooth (p₁ ≫ pullback.snd m s₁) := MorphismProperty.of_isPullback ((IsPullback.of_hasPullback uk (pullback.fst m s₁)).paste_vert hX₁) hk₄
  exact exists_isUniversallyLocallyOneAspherical_of_cover h (i₀ ≫ j) hX₁' p₁ hp₄

end Main

end SGA.SGA1.ExposeXIII
