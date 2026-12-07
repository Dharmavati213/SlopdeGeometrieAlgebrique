/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveTameLiftTransfer

/-!
# SGA 1, XIII.2.12 for `π₁^{p'}`, over an algebraically closed field of any characteristic

Let `X` be a proper smooth connected curve of genus `g` over an algebraically closed field `k` of characteristic `p`, let `a₁, …, aₙ` be distinct closed points of `X`, and
`U = X ∖ {a₁, …, aₙ}`.

* `tameCurvePrimeToPConclusion_of_isAlgClosed`: `π₁^{p'}(U)` is the pro-`p'` group with generators `xᵢ, yᵢ` (`i < g`) and `σⱼ` (`j < n`) and the only relation
  `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and `σⱼ` generates an inertia group at `aⱼ`.

Proof, as in SGA. The curve lifts to the Witt vectors (III.7.4), and the points lift to sections. The generic fibre has characteristic `0`, where XIII.2.12 is known
(`tameCurvePrimeToPConclusion_charZero`). Then go from the generic fibre to the closed fibre (`tameCurvePrimeToPConclusion_of_geometricFibre`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing

namespace SGA.SGA1.ExposeXIII

open ExposeV

section Points

variable {A : Type u} [CommRing A] [IsLocalRing A] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of A)} {K : Type u} [Field K] {φ : A →+* K} {e : X' ⟶ X}
  {f' : X' ⟶ Spec (.of K)} (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom φ)))

include sq in
omit [IsLocalRing A] in
/-- The points of a fibre which lie on a section: there is only one, the point given by the section. -/
lemma preimage_range_section {s : Spec (.of A) ⟶ X} (hs : s ≫ f = 𝟙 _) {x' : Spec (.of K) ⟶ X'} (hx' : x' ≫ f' = 𝟙 _)
    (hxe : x' ≫ e = Spec.map (CommRingCat.ofHom φ) ≫ s) : e ⁻¹' Set.range s = {x' (closedPoint K)} := by
  have h₁ : IsPullback (Spec.map (CommRingCat.ofHom φ)) x' s e := by
    refine IsPullback.of_bot (h₃₁ := Spec.map (CommRingCat.ofHom φ)) (v₂₁ := f') (v₂₂ := f) ?_ hxe.symm sq
    rw [hx', hs]
    exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  ext y
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := e) z y hz
    have h₂ : x' (h₁.isoPullback.inv w) = y := by
      have h₃ : (h₁.isoPullback.inv ≫ x') w = pullback.snd s e w := by rw [h₁.isoPullback_inv_snd]
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h₃.trans hw)
    rw [← h₂]
    exact congrArg x' (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  · rintro rfl
    have h₂ : (x' ≫ e) (closedPoint K) = (Spec.map (CommRingCat.ofHom φ) ≫ s) (closedPoint K) := by rw [hxe]
    exact ⟨_, ((Scheme.Hom.comp_apply _ s _).symm.trans h₂.symm).trans (Scheme.Hom.comp_apply x' e _)⟩

variable {n : ℕ} {s : Fin n → (Spec (.of A) ⟶ X)} (hs : ∀ j, s j ≫ f = 𝟙 _) {x' : Fin n → (Spec (.of K) ⟶ X')} (hx' : ∀ j, x' j ≫ f' = 𝟙 _)
  (hxe : ∀ j, x' j ≫ e = Spec.map (CommRingCat.ofHom φ) ≫ s j)

include sq hs hx' hxe in
omit [IsLocalRing A] in
/-- The complement of sections, on a fibre, is the complement of the points given by the sections. -/
lemma preimage_compl_sections {U : X.Opens} (hU : (U : Set X) = (⋃ j, Set.range (s j))ᶜ) :
    ((e ⁻¹ᵁ U : X'.Opens) : Set X') = (Set.range fun j ↦ x' j (closedPoint K))ᶜ := by
  ext y
  have h₁ : y ∈ ((e ⁻¹ᵁ U : X'.Opens) : Set X') ↔ e y ∈ (U : Set X) := Iff.rfl
  rw [h₁, hU, Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not, Set.mem_iUnion, Set.mem_range]
  refine exists_congr fun j ↦ ?_
  have h₂ : y ∈ e ⁻¹' Set.range (s j) ↔ y ∈ ({x' j (closedPoint K)} : Set X') := by rw [preimage_range_section sq (hs j) (hx' j) (hxe j)]
  exact h₂.trans ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

include hs hxe in
/-- Sections with different closed points give different points on each fibre. -/
lemma injective_fibre_points [IsSeparated f] (hinj : Function.Injective fun j ↦ s j (closedPoint A)) : Function.Injective fun j ↦ x' j (closedPoint K) := by
  intro i j hij
  by_contra hne
  let z : Spec (.of A) := Spec.map (CommRingCat.ofHom φ) (closedPoint K)
  have h₁ (i) : e (x' i (closedPoint K)) = s i z := by
    have h₂ : (x' i ≫ e) (closedPoint K) = (Spec.map (CommRingCat.ofHom φ) ≫ s i) (closedPoint K) := by rw [hxe i]
    exact ((Scheme.Hom.comp_apply (x' i) e _).symm.trans h₂).trans (Scheme.Hom.comp_apply _ (s i) _)
  have h₃ : s j z ∈ Set.range (s i) := ⟨z, by rw [← h₁, ← h₁]; exact congrArg e hij⟩
  have h₄ : IsClosed (s j ⁻¹' Set.range (s i)) := (isClosed_range_section f hs i).preimage (s j).continuous
  have h₅ : closedPoint A ∈ s j ⁻¹' Set.range (s i) := (IsLocalRing.specializes_closedPoint (R := A) z).mem_closed h₄ h₃
  exact section_closedPoint_notMem_range f hs hinj hne h₅

end Points

section Genus

/-- **The genus is constant in a smooth proper family of curves**: let `A` be a complete noetherian local domain of characteristic `0` with algebraically closed residue field, and
`f : X ⟶ Spec A` a smooth proper relative curve whose closed fibre is connected. The closed fibre and the geometric generic fibre have the same genus. Universe `0`. -/
theorem genus_closedFibre_eq_genus_genericFibre (A : Type) [CommRing A] [IsDomain A] [CharZero A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)] {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f] [IsProper f]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (residue A))))] :
    AlgebraicGeometry.genus (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A (AlgebraicClosure (FractionRing A)))))) =
      AlgebraicGeometry.genus (pullback.snd f (Spec.map (CommRingCat.ofHom (residue A)))) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : ExposeX.IsSeparable f := ⟨⟩
  have : HenselianLocalRing A := ExposeIX.henselianLocalRing_of_isAdicComplete A
  have : IsStrictlyHenselian (CommRingCat.of A) := { toHenselianLocalRing := ‹HenselianLocalRing A›, isSepClosed_residueField := inferInstance }
  set b₀ : Spec (.of (ResidueField A)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (residue A))
  have : ConnectedSpace X := ExposeX.connectedSpace_of_connectedSpace_closedFibre f
  have : GeometricallyConnected f := ExposeX.geometricallyConnected_of_isStrictlyHenselian f
  let Ω₁ := AlgebraicClosure (FractionRing A)
  have : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap (FractionRing A) Ω₁).injective
  set b₁ : Spec (.of Ω₁) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A Ω₁))
  have hsp : b₁ (closedPoint Ω₁) ⤳ b₀ (closedPoint (ResidueField A)) := by
    have hb₀ : b₀ (closedPoint (ResidueField A)) = closedPoint A := IsLocalRing.comap_closedPoint (residue A)
    rw [hb₀]
    exact IsLocalRing.specializes_closedPoint (R := A) _
  have : ConnectedSpace ↥(pullback f b₁) := GeometricallyConnected.geometrically_connectedSpace b₁ _ _ (IsPullback.of_hasPullback f b₁)
  have h₁ : SmoothOfRelativeDimension 1 (pullback.snd f b₁) := ExposeX.smoothOfRelativeDimension_baseChange 1 (IsPullback.of_hasPullback f b₁) ‹_›
  have h₀ : SmoothOfRelativeDimension 1 (pullback.snd f b₀) := ExposeX.smoothOfRelativeDimension_baseChange 1 (IsPullback.of_hasPullback f b₀) ‹_›
  have : Nonempty ↥(pullback f b₀) := ConnectedSpace.toNonempty
  have : Nonempty ↥(pullback f b₁) := ConnectedSpace.toNonempty
  obtain ⟨a₀⟩ := ExposeX.nonempty_hom_of_isAlgClosed (pullback.snd f b₀)
  obtain ⟨a₁⟩ := ExposeX.nonempty_hom_of_isAlgClosed (pullback.snd f b₁)
  obtain ⟨sp, hc, hs, hfac⟩ := ExposeX.tameSpecializationStatement.{0} f (ResidueField A) Ω₁ b₀ b₁ hsp a₀ a₁
  have hchar : ringExpChar (ResidueField A) = 1 ∨ (ringExpChar (ResidueField A)).Prime := by
    obtain ⟨q, hq⟩ := ExpChar.exists (ResidueField A)
    rw [ringExpChar.eq _ q]
    rcases hq with _ | hq
    · exact Or.inl rfl
    · exact Or.inr hq
  obtain ⟨s, t, -, -, h₃⟩ := (ExposeX.hasSurfaceGenerators_of_charZero Ω₁ (pullback.snd f b₁) Ω₁ a₁).of_factorsPrimeTo hchar sp hc hs hfac
  obtain ⟨ℓ, hℓ, hℓp, hℓk⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ ringExpChar (ResidueField A) ∧ (ℓ : ResidueField A) ≠ 0 := by
    obtain ⟨p, hp⟩ := CharP.exists (ResidueField A)
    have hprime := CharP.char_is_prime_or_zero (ResidueField A) p
    obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + ringExpChar (ResidueField A) + 1)
    refine ⟨ℓ, hℓ, by omega, fun h0 ↦ ?_⟩
    have hdvd := (CharP.cast_eq_zero_iff (ResidueField A) p ℓ).1 h0
    rcases (Nat.dvd_prime hℓ).1 hdvd with h1 | h1
    · rcases hprime with hpr | h0'
      · exact hpr.one_lt.ne' h1
      · omega
    · omega
  exact ExposeX.genus_eq_of_isProLSurfaceGroup (pullback.snd f b₀) (L := {ℓ : ℕ | ℓ ≠ ringExpChar (ResidueField A)}) hℓ hℓp hℓk h₃

end Genus

section Lift

/-- **Lift a curve and its points to characteristic `0`.** Let `A` be a complete discrete valuation ring of characteristic `0` with algebraically closed residue field, `X₀` a smooth
proper connected curve over the residue field, and `x₁, …, xₙ` distinct rational points of `X₀`. Then `X₀` is the closed fibre of a proper smooth relative curve over `A`, the points
are the closed points of sections, and XIII.2.12 holds for the geometric generic fibre of the complement `U` of the sections. Universe `0`. -/
theorem exists_lift_curve_with_points (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of (ResidueField A))) [SmoothOfRelativeDimension 1 f₀]
    [IsProper f₀] [ConnectedSpace X₀] {n : ℕ} (x₀ : Fin n → (Spec (.of (ResidueField A)) ⟶ X₀)) (hx₀ : ∀ j, x₀ j ≫ f₀ = 𝟙 _)
    (hinj : Function.Injective fun j ↦ x₀ j (closedPoint (ResidueField A))) {U₀ : X₀.Opens}
    (hU₀ : (U₀ : Set X₀) = (Set.range fun j ↦ x₀ j (closedPoint (ResidueField A)))ᶜ) :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (_ : SmoothOfRelativeDimension 1 f) (_ : IsProper f) (_ : GeometricallyConnected f) (e₀ : X₀ ⟶ X)
      (_ : IsPullback e₀ f₀ f (Spec.map (CommRingCat.ofHom (residue A)))) (s : Fin n → (Spec (.of A) ⟶ X)) (_ : ∀ j, s j ≫ f = 𝟙 _)
      (_ : ∀ j, x₀ j ≫ e₀ = Spec.map (CommRingCat.ofHom (residue A)) ≫ s j) (_ : Function.Injective fun j ↦ s j (closedPoint A)) (U : X.Opens)
      (_ : (U : Set X) = (⋃ j, Set.range (s j))ᶜ) (_ : U₀ = e₀ ⁻¹ᵁ U) (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K) (φ₁ : A →+* K) (X₁ : Scheme.{0})
      (e₁ : X₁ ⟶ X) (f₁ : X₁ ⟶ Spec (.of K)) (_ : IsPullback e₁ f₁ f (Spec.map (CommRingCat.ofHom φ₁))) (x₁ : Fin n → (Spec (.of K) ⟶ X₁))
      (_ : ∀ j, x₁ j ≫ f₁ = 𝟙 _) (_ : ∀ j, x₁ j ≫ e₁ = Spec.map (CommRingCat.ofHom φ₁) ≫ s j) (Ω₁ : Type) (_ : Field Ω₁) (_ : IsSepClosed Ω₁)
      (ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{0})),
      TameCurvePrimeToPConclusion K X₁ (AlgebraicGeometry.genus f₀) n (fun j ↦ x₁ j (closedPoint K)) (e₁ ⁻¹ᵁ U) Ω₁ ξ₁ := by
  -- III.7.4: a smooth proper lift `f : X ⟶ Spec A` with closed fibre `X₀`
  obtain ⟨X, f, hf, hp, ε, hε⟩ := ExposeIII.smoothProperCurveLiftStatement.{0} A X₀ f₀
  have : SmoothOfRelativeDimension 1 f := hf
  have : IsProper f := hp
  have hsm : Smooth f := hf.smooth
  have : ExposeX.IsSeparable f := ⟨⟩
  have : HenselianLocalRing A := ExposeIX.henselianLocalRing_of_isAdicComplete A
  have : IsStrictlyHenselian (CommRingCat.of A) := { toHenselianLocalRing := ‹HenselianLocalRing A›, isSepClosed_residueField := inferInstance }
  let b₀ : Spec (.of (ResidueField A)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (residue A))
  have : ConnectedSpace ↥(pullback f b₀) := ε.inv.surjective.connectedSpace ε.inv.continuous
  have : ConnectedSpace X := ExposeX.connectedSpace_of_connectedSpace_closedFibre f
  have : GeometricallyConnected f := ExposeX.geometricallyConnected_of_isStrictlyHenselian f
  -- the closed fibre
  let e₀ : X₀ ⟶ X := ε.inv ≫ pullback.fst f b₀
  have hεf : ε.inv ≫ pullback.snd f b₀ = f₀ := by rw [Iso.inv_comp_eq, hε]
  have sq₀ : IsPullback e₀ f₀ f b₀ := IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition, reassoc_of% hεf]⟩ ε.symm rfl hεf
  have hloc : IsLocalHom (residue A) := inferInstance
  -- the sections
  choose s hs hse using fun j ↦ ExposeIII.exists_section_of_smooth f (x₀ j ≫ e₀) (by rw [Category.assoc, sq₀.w, reassoc_of% (hx₀ j)])
  have hxe₀ (j) : x₀ j ≫ e₀ = b₀ ≫ s j := (hse j).symm
  have hb₀ : IsClosedImmersion b₀ := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have he₀ : IsClosedImmersion e₀ := MorphismProperty.of_isPullback sq₀.flip hb₀
  have hpt (j) : s j (closedPoint A) = e₀ (x₀ j (closedPoint (ResidueField A))) := by
    have h₁ : (x₀ j ≫ e₀) (closedPoint (ResidueField A)) = (b₀ ≫ s j) (closedPoint (ResidueField A)) := by rw [hxe₀ j]
    have h₂ : b₀ (closedPoint (ResidueField A)) = closedPoint A := IsLocalRing.comap_closedPoint (residue A)
    rw [← h₂]
    exact ((Scheme.Hom.comp_apply b₀ (s j) _).symm.trans h₁.symm).trans (Scheme.Hom.comp_apply (x₀ j) e₀ _)
  have hinjs : Function.Injective fun j ↦ s j (closedPoint A) := fun i j hij ↦ by
    simp only [hpt] at hij
    exact hinj (e₀.isClosedEmbedding.injective hij)
  let U : X.Opens := ⟨(⋃ j, Set.range (s j))ᶜ, (isClosed_iUnion_of_finite fun j ↦ isClosed_range_section f hs j).isOpen_compl⟩
  have hU : (U : Set X) = (⋃ j, Set.range (s j))ᶜ := rfl
  have hU₀' : U₀ = e₀ ⁻¹ᵁ U := SetLike.coe_injective (hU₀.trans (preimage_compl_sections sq₀ hs hx₀ hxe₀ hU).symm)
  -- the geometric generic fibre
  let K := AlgebraicClosure (FractionRing A)
  have : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (FractionRing A) K).injective
  let b₁ : Spec (.of K) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have sq₁ : IsPullback (pullback.fst f b₁) (pullback.snd f b₁) f b₁ := IsPullback.of_hasPullback f b₁
  have : ConnectedSpace ↥(pullback f b₁) := GeometricallyConnected.geometrically_connectedSpace b₁ _ _ sq₁
  have hf₁ : SmoothOfRelativeDimension 1 (pullback.snd f b₁) := ExposeX.smoothOfRelativeDimension_baseChange 1 sq₁ hf
  let x₁ (j) : Spec (.of K) ⟶ pullback f b₁ := pullback.lift (b₁ ≫ s j) (𝟙 _) (by rw [Category.assoc, hs j, Category.comp_id, Category.id_comp])
  have hx₁ (j) : x₁ j ≫ pullback.snd f b₁ = 𝟙 _ := pullback.lift_snd _ _ _
  have hxe₁ (j) : x₁ j ≫ pullback.fst f b₁ = b₁ ≫ s j := pullback.lift_fst _ _ _
  have hne : Nonempty (pullback.fst f b₁ ⁻¹ᵁ U : Scheme.{0}) := by
    have hY : IsNormalCrossingsSupport f (U : Set X)ᶜ := isNormalCrossingsSupport_sections f hs hinjs hU
    have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have hconn : GeometricallyConnected (U.ι ≫ f) := geometricallyConnected_of_isNormalCrossingsSupport hY (compl_compl _).symm
    have h₁ : ConnectedSpace (pullback.fst f b₁ ⁻¹ᵁ U : Scheme.{0}) := GeometricallyConnected.geometrically_connectedSpace (f := U.ι ≫ f) _ _ _
      ((isPullback_morphismRestrict (pullback.fst f b₁) U).paste_vert sq₁)
    exact ConnectedSpace.toNonempty
  obtain ⟨z⟩ := hne
  let ξ₁ := geometricPointAt (pullback.fst f b₁ ⁻¹ᵁ U : Scheme.{0}) z
  have h := tameCurvePrimeToPConclusion_charZero K (pullback f b₁) (pullback.snd f b₁) _ n rfl (fun j ↦ x₁ j (closedPoint K))
    (injective_fibre_points hs hxe₁ hinjs) (fun j ↦ isClosed_of_section (pullback.snd f b₁) (x₁ j) (hx₁ j)) (pullback.fst f b₁ ⁻¹ᵁ U)
    (preimage_compl_sections sq₁ hs hx₁ hxe₁ hU) _ ξ₁
  have hg : (pullback.snd f b₁).genus = AlgebraicGeometry.genus f₀ := by
    rw [Scheme.Hom.genus_eq_stacks, genus_closedFibre_eq_genus_genericFibre A f]
    refine (AlgebraicGeometry.genus_baseChange (ResidueField A) (ResidueField A) ε.inv f₀ (pullback.snd f b₀) ?_).symm
    have h₁ : Spec.map (CommRingCat.ofHom (algebraMap (ResidueField A) (ResidueField A))) = 𝟙 _ := Spec.map_id _
    rw [h₁]
    exact IsPullback.of_horiz_isIso ⟨by rw [hεf, Category.comp_id]⟩
  rw [hg] at h
  exact ⟨X, f, hf, hp, inferInstance, e₀, sq₀, s, hs, hxe₀, hinjs, U, hU, hU₀', K, inferInstance, inferInstance, inferInstance, algebraMap A K, pullback f b₁, pullback.fst f b₁,
    pullback.snd f b₁, sq₁, x₁, hx₁, hxe₁, _, inferInstance, inferInstance, ξ₁, h⟩

/-- XIII.2.12 for `π₁^{p'}`, over the residue field of a complete discrete valuation ring `A` of characteristic `0`, if it is algebraically closed. Universe `0`. -/
theorem tameCurvePrimeToPConclusion_of_isAdicComplete (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of (ResidueField A))) [SmoothOfRelativeDimension 1 f₀]
    [IsProper f₀] [ConnectedSpace X₀] {n : ℕ} (x₀ : Fin n → (Spec (.of (ResidueField A)) ⟶ X₀)) (hx₀ : ∀ j, x₀ j ≫ f₀ = 𝟙 _)
    (hinj : Function.Injective fun j ↦ x₀ j (closedPoint (ResidueField A))) {U₀ : X₀.Opens}
    (hU₀ : (U₀ : Set X₀) = (Set.range fun j ↦ x₀ j (closedPoint (ResidueField A)))ᶜ) (Ω : Type) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U₀ : Scheme.{0})) :
    TameCurvePrimeToPConclusion (ResidueField A) X₀ (AlgebraicGeometry.genus f₀) n (fun j ↦ x₀ j (closedPoint (ResidueField A))) U₀ Ω ξ := by
  obtain ⟨X, f, _, _, _, e₀, sq₀, s, hs, hxe₀, hinjs, U, hU, rfl, K, _, _, _, φ₁, X₁, e₁, f₁, sq₁, x₁, hx₁, hxe₁, Ω₁, _, _, ξ₁, h⟩ :=
    exists_lift_curve_with_points A f₀ x₀ hx₀ hinj hU₀
  have : HenselianLocalRing A := ExposeIX.henselianLocalRing_of_isAdicComplete A
  have hloc : IsLocalHom (residue A) := inferInstance
  exact tameCurvePrimeToPConclusion_of_geometricFibre hs hinjs hU sq₀ hx₀ hxe₀ sq₁ hx₁ hxe₁ h ξ

end Lift

section Main

/-- **XIII.2.12 for `π₁^{p'}`, over an algebraically closed field**: let `X` be a proper smooth connected curve of genus `g` over an algebraically closed field `k` of
characteristic `p ≥ 0`, let `a₁, …, aₙ` be distinct closed points, and `U = X ∖ {a₁, …, aₙ}`. There are `xᵢ, yᵢ` (`i < g`) and `σⱼ` (`j < n`) in `π₁(U, ξ)` which make
`π₁^{p'}(U, ξ)` the pro-`p'` group with the only relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and the image of `σⱼ` generates the image of an inertia group at `aⱼ`.

Difference from SGA: `k` is algebraically closed, not only separably closed; universe `0`. -/
theorem tameCurvePrimeToPConclusion_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [ConnectedSpace X] (g n : ℕ) (hg : f.genus = g) (a : Fin n → X) (ha : Function.Injective a) (hac : ∀ j, IsClosed {a j})
    (U : X.Opens) (hU : (U : Set X) = (Set.range a)ᶜ) (Ω : Type) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    TameCurvePrimeToPConclusion k X g n a U Ω ξ := by
  obtain ⟨p, hpk⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  swap
  · have : CharZero k := CharP.charP_to_charZero k
    exact tameCurvePrimeToPConclusion_charZero k X f g n hg a ha hac U hU Ω ξ
  have : Fact p.Prime := ⟨hp⟩
  have : PerfectRing k p := inferInstance
  let A := WittVector p k
  let ψ : ResidueField A ≃+* k := ExposeX.wittVectorResidueFieldEquiv p k
  have : IsAlgClosed (ResidueField A) := IsAlgClosed.of_ringEquiv k _ ψ.symm
  choose x hxf hxa using fun j ↦ exists_section_of_isClosed f (a j) (hac j)
  obtain rfl : a = fun j ↦ x j (closedPoint k) := funext fun j ↦ (hxa j).symm
  let f₀ : X ⟶ Spec (.of (ResidueField A)) := f ≫ Spec.map ψ.toCommRingCatIso.hom
  have : SmoothOfRelativeDimension 1 f₀ := (inferInstance : SmoothOfRelativeDimension (1 + 0) f₀)
  let x₀ (j) : Spec (.of (ResidueField A)) ⟶ X := Spec.map ψ.toCommRingCatIso.inv ≫ x j
  have hx₀ (j) : x₀ j ≫ f₀ = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% (hxf j), ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  have hpt (j) : x₀ j (closedPoint (ResidueField A)) = x j (closedPoint k) :=
    (Scheme.Hom.comp_apply _ (x j) _).trans (congrArg (x j) (Subsingleton.elim (α := PrimeSpectrum k) _ _))
  have hfun : (fun j ↦ x₀ j (closedPoint (ResidueField A))) = fun j ↦ x j (closedPoint k) := funext hpt
  have h := tameCurvePrimeToPConclusion_of_isAdicComplete A f₀ x₀ hx₀ (hfun ▸ ha) (hfun ▸ hU) Ω ξ
  have hgen : AlgebraicGeometry.genus f₀ = g := by
    let _ : Algebra (ResidueField A) k := ψ.toRingHom.toAlgebra
    rw [← hg, Scheme.Hom.genus_eq_stacks]
    refine (AlgebraicGeometry.genus_baseChange (ResidueField A) k (𝟙 X) f f₀ ?_).symm
    have hiso : IsIso (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField A) k))) := inferInstanceAs (IsIso (Spec.map ψ.toCommRingCatIso.hom))
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]; rfl⟩
  have hchar : ringChar (ResidueField A) = ringChar k := by
    let _ : Algebra (ResidueField A) k := ψ.toRingHom.toAlgebra
    exact Algebra.ringChar_eq (ResidueField A) k
  rw [hgen, hfun] at h
  unfold TameCurvePrimeToPConclusion at h ⊢
  rw [hchar] at h
  exact h

end Main

end SGA.SGA1.ExposeXIII
