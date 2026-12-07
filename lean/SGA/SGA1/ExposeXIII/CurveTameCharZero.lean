/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.GenusStacks
import SGA.Foundations.Limits.SpreadingOutSubfield
import SGA.SGA1.ExposeX.CurvePrimeToP
import SGA.SGA1.ExposeXIII.CurveTameBaseField
import SGA.SGA1.ExposeXIII.CurveTameComplex

/-!
# SGA 1, XIII.2.12 in characteristic 0

Let `X` be a proper smooth connected curve of genus `g` over an algebraically closed field `k` of
characteristic `0`, let `a₁, …, aₙ` be distinct closed points of `X`, and `U = X ∖ {a₁, …, aₙ}`.

* `tameCurveFundamentalGroup_charZero`: the conclusion of XIII.2.12, as SGA states it.
* `tameCurvePrimeToPConclusion_charZero`: in other words, `π₁(U)` is the profinite group with
  generators `xᵢ, yᵢ` (`i < g`) and `σⱼ` (`j < n`) and the only relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and
  `σⱼ` generates an inertia group at `aⱼ`.

Proof, as in SGA. The curve and its points are defined over a countable algebraically closed
subfield `k₀` of `k` (`exists_countable_model_with_points`), and `k₀` embeds in `ℂ`. Neither
extension changes the conclusion (`tameCurvePrimeToPConclusion_iff_of_isPullback`). Over `ℂ`, use
the topology of the curve (`tameCurvePrimeToPConclusion_complex`).
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Cardinal

namespace SGA.SGA1.ExposeXIII

open ExposeXII ExposeV

section Model

/-- A countable subset of an algebraically closed field is contained in a countable algebraically
closed subfield. -/
theorem exists_isAlgClosed_countable_le (K : Type u) [Field K] [IsAlgClosed K] {s : Set K}
    (hs : s.Countable) : ∃ k₀ : Subfield K, s ⊆ k₀ ∧ IsAlgClosed k₀ ∧ Countable k₀ := by
  let F := Subfield.closure s
  let k₀ : Subfield K := (algebraicClosure F K).toSubfield
  have hFk : F ≤ k₀ := fun x hx ↦ (algebraicClosure F K).algebraMap_mem ⟨x, hx⟩
  have hk₀ : IsAlgClosed k₀ := IsAlgClosure.isAlgClosed (R := F) (K := algebraicClosure F K)
  have hF : Countable F := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ le_rfl)
    exact Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype
  have hk₀c : Countable k₀ := by
    rw [← Cardinal.mk_le_aleph0_iff]
    have : #k₀ ≤ #{x : K // IsAlgebraic F x} :=
      Cardinal.mk_le_mk_of_subset fun x hx ↦ mem_algebraicClosure_iff.mp hx
    refine this.trans ((Algebraic.cardinalMk_le_max F K).trans (max_le ?_ le_rfl))
    exact Cardinal.mk_le_aleph0_iff.mpr hF
  exact ⟨k₀, fun x hx ↦ hFk (Subfield.subset_closure hx), hk₀, hk₀c⟩

/-- An algebra of finite type over a countable field is countable. -/
lemma countable_of_finiteType (k B : Type*) [Field k] [Countable k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] : Countable B := by
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k B)
  have : Countable (MvPolynomial (Fin n) k) := inferInstance
  exact hq.countable

/-- A scheme of finite type over an algebraically closed field, with finitely many rational points,
is defined over a countable algebraically closed subfield. -/
theorem exists_countable_model_with_points (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (q : X ⟶ Spec (.of K)) [LocallyOfFiniteType q] [QuasiCompact q] [QuasiSeparated q] {n : ℕ}
    (x : Fin n → (Spec (.of K) ⟶ X)) (hx : ∀ j, x j ≫ q = 𝟙 _) :
    ∃ (k₀ : Subfield K) (X₀ : Scheme.{u}) (q₀ : X₀ ⟶ Spec (.of k₀)) (e : X ⟶ X₀)
      (x₀ : Fin n → (Spec (.of k₀) ⟶ X₀)), IsAlgClosed k₀ ∧ Countable k₀ ∧
        (LocallyOfFiniteType q₀ ∧ QuasiCompact q₀ ∧ QuasiSeparated q₀) ∧
        IsPullback e q q₀ (Spec.map (CommRingCat.ofHom k₀.subtype)) ∧
        ∀ j, x₀ j ≫ q₀ = 𝟙 _ ∧ x j ≫ e = Spec.map (CommRingCat.ofHom k₀.subtype) ≫ x₀ j := by
  obtain ⟨k₁, X₁, q₁, e₁, hk₁, hc₁, hft, hqc, hqs, h₁⟩ :=
    Scheme.exists_isPullback_of_isAlgClosed_countable K q
  let : X₁.Over (Spec (.of k₁)) := .ofHom q₁
  have hq₁ : X₁ ↘ Spec (.of k₁) = q₁ := rfl
  have : LocallyOfFiniteType (X₁ ↘ Spec (.of k₁)) := hft
  -- the coordinates of the points
  have key (j : Fin n) : ∃ (V : X₁.Opens) (hV : IsAffineOpen V) (ψ : Γ(X₁, V) →+* K),
      x j ≫ e₁ = Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec := by
    obtain ⟨_, ⟨V, hV', rfl⟩, hxV, -⟩ := X₁.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((x j ≫ e₁) (IsLocalRing.closedPoint K))) isOpen_univ
    have hV : IsAffineOpen V := hV'
    have hr : Set.range (x j ≫ e₁) ⊆ Set.range hV.fromSpec := by
      rintro _ ⟨w, rfl⟩
      rw [hV.range_fromSpec, Subsingleton.elim w (IsLocalRing.closedPoint K)]
      exact hxV
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift hV.fromSpec _ hr)
    refine ⟨V, hV, ψ.hom, ?_⟩
    change _ = Spec.map ψ ≫ _
    rw [hψ]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  choose V hV ψ hψ using key
  have hcount (j : Fin n) : Countable Γ(X₁, V j) := by
    let := SchemePoints.sectionsAlgebra (K := k₁) (V j)
    have : Algebra.FiniteType k₁ Γ(X₁, V j) := SchemePoints.finiteType_sections (K := k₁) (hV j)
    exact countable_of_finiteType k₁ _
  let s : Set K := (k₁ : Set K) ∪ ⋃ j, Set.range (ψ j)
  have hs : s.Countable := (Set.to_countable _).union (Set.countable_iUnion fun j ↦
    Set.countable_range _)
  obtain ⟨k₀, hsk, hk₀, hc₀⟩ := exists_isAlgClosed_countable_le K hs
  have hle : k₁ ≤ k₀ := fun y hy ↦ hsk (Or.inl hy)
  have hψk (j) (b : Γ(X₁, V j)) : ψ j b ∈ k₀ := hsk (Or.inr (Set.mem_iUnion.mpr ⟨j, b, rfl⟩))
  let ι : k₁ →+* k₀ := Subfield.inclusion hle
  let X₀ := pullback q₁ (Spec.map (CommRingCat.ofHom ι))
  have hι : Spec.map (CommRingCat.ofHom k₁.subtype) =
      Spec.map (CommRingCat.ofHom k₀.subtype) ≫ Spec.map (CommRingCat.ofHom ι) := by
    rw [← Spec.map_comp]
    rfl
  -- the points over the subfield
  let ψ₀ (j) : Γ(X₁, V j) →+* k₀ := (ψ j).codRestrict k₀ (hψk j)
  let y (j) : Spec (.of k₀) ⟶ X₁ := Spec.map (CommRingCat.ofHom (ψ₀ j)) ≫ (hV j).fromSpec
  have hy (j) : Spec.map (CommRingCat.ofHom k₀.subtype) ≫ y j = x j ≫ e₁ := by
    rw [hψ j, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hyq (j) : y j ≫ q₁ = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom ι) := by
    obtain ⟨β, hβ⟩ := Spec.map_surjective (y j ≫ q₁)
    have h1 : Spec.map (β ≫ CommRingCat.ofHom k₀.subtype) =
        Spec.map (CommRingCat.ofHom ι ≫ CommRingCat.ofHom k₀.subtype) := by
      rw [Spec.map_comp, hβ, ← Category.assoc, hy j, Category.assoc, h₁.w, ← Category.assoc, hx j,
        Category.id_comp, Spec.map_comp, hι]
    have h2 := Spec.map_injective h1
    rw [Category.id_comp, ← hβ]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
    exact k₀.subtype.injective congr($h2 c)
  have h₁' := h₁
  rw [hι] at h₁'
  refine ⟨k₀, X₀, pullback.snd q₁ _, pullback.lift e₁ (q ≫ Spec.map (CommRingCat.ofHom k₀.subtype))
    (by rw [h₁'.w, Category.assoc]), fun j ↦ pullback.lift (y j) (𝟙 _) (hyq j), hk₀, hc₀,
    ⟨inferInstance, inferInstance, inferInstance⟩, ?_, fun j ↦ ⟨pullback.lift_snd _ _ _, ?_⟩⟩
  · exact IsPullback.of_right (by
      rw [pullback.lift_fst]
      exact h₁') (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q₁ _)
  · apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      rw [pullback.lift_fst]
      refine ((Category.assoc _ _ _).trans ?_).symm
      rw [pullback.lift_fst, hy j]
    · refine (Category.assoc _ _ _).trans ?_
      rw [pullback.lift_snd]
      refine ((Category.assoc _ _ _).trans ?_).symm
      rw [pullback.lift_snd, Category.comp_id, ← Category.assoc, hx j, Category.id_comp]

end Model

section Curve

/-- A smooth connected scheme over a field is integral and normal. -/
lemma isIntegral_and_isNormalScheme_of_smooth_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] :
    IsIntegral X ∧ ExposeI.IsNormalScheme X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨ExposeX.isIntegral_of_isRegularScheme
    fun x ↦ ExposeII.isRegularLocalRing_stalk_of_smooth_field k f x,
    ExposeX.isNormalScheme_of_isRegularScheme
      fun x ↦ ExposeII.isRegularLocalRing_stalk_of_smooth_field k f x⟩

/-- The closed points of a scheme of finite type over an algebraically closed field are its rational
points. -/
lemma exists_section_of_isClosed {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (a : X) (ha : IsClosed ({a} : Set X)) :
    ∃ x : Spec (.of k) ⟶ X, x ≫ f = 𝟙 _ ∧ x (IsLocalRing.closedPoint k) = a := by
  let : X.Over (Spec (.of k)) := .ofHom f
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType f›
  let x : SchemePoints k X := SchemePoints.equivClosedPoints.symm ⟨a, ha⟩
  refine ⟨x.1, x.2, ?_⟩
  change x.pt = a
  rw [← SchemePoints.coe_equivClosedPoints, Equiv.apply_symm_apply]

/-- The rational points of a scheme of finite type over an algebraically closed field are closed. -/
lemma isClosed_of_section {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    IsClosed ({x (IsLocalRing.closedPoint k)} : Set X) := by
  let : X.Over (Spec (.of k)) := .ofHom f
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := ‹LocallyOfFiniteType f›
  let y : SchemePoints k X := ⟨x, hx⟩
  have h1 : y.pt ∈ closedPoints X := by
    rw [← SchemePoints.range_pt (K := k)]
    exact Set.mem_range_self _
  exact h1

variable {k K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K]
  [Algebra k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {f' : X' ⟶ Spec (.of K)} {e : X' ⟶ X}
  (sq : IsPullback e f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X]
  [SmoothOfRelativeDimension 1 f'] [IsProper f'] [ConnectedSpace X'] {n : ℕ}
  (x : Fin n → (Spec (.of k) ⟶ X)) (hxf : ∀ j, x j ≫ f = 𝟙 _)
  (x' : Fin n → (Spec (.of K) ⟶ X')) (hxf' : ∀ j, x' j ≫ f' = 𝟙 _)
  (hx : ∀ j, x' j ≫ e = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ x j)
  (hinj : Function.Injective fun j ↦ x j (IsLocalRing.closedPoint k)) {U : X.Opens}
  (hU : (U : Set X) = (Set.range fun j ↦ x j (IsLocalRing.closedPoint k))ᶜ)

omit [IsProper f'] in
include sq hxf hxf' hx hinj hU in
/-- **XIII.2.12 in characteristic `0` does not depend on the base field**, for a proper smooth
connected curve over an algebraically closed field `k` and rational points. -/
theorem tameCurvePrimeToPConclusion_iff_of_isPullback_curve {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})) (g : ℕ) :
    ((e ⁻¹ᵁ U : X'.Opens) : Set X') =
        (Set.range fun j ↦ x' j (IsLocalRing.closedPoint K))ᶜ ∧
      (TameCurvePrimeToPConclusion K X' g n (fun j ↦ x' j (IsLocalRing.closedPoint K))
          (e ⁻¹ᵁ U) Ω ξ' ↔
        TameCurvePrimeToPConclusion k X g n (fun j ↦ x j (IsLocalRing.closedPoint k)) U Ω
          (ξ' ≫ e ∣_ U)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth f' := SmoothOfRelativeDimension.smooth 1 f'
  obtain ⟨_, hX⟩ := isIntegral_and_isNormalScheme_of_smooth_field f
  obtain ⟨_, -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f'
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : X.Over (Spec (.of k)) := .ofHom f
  let : X'.Over (Spec (.of K)) := .ofHom f'
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  have : QuasiCompact (X ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact f)
  have : QuasiSeparated (X ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated f)
  let y : Fin n → SchemePoints k X := fun j ↦ ⟨x j, hxf j⟩
  let y' : Fin n → SchemePoints K X' := fun j ↦ ⟨x' j, hxf' j⟩
  have hdvr (j) := isDiscreteValuationRing_stalk_of_smooth f (y j).pt
    (isClosed_of_section f (x j) (hxf j))
  have hdvr' (j) := isDiscreteValuationRing_stalk_of_smooth f' (y' j).pt
    (isClosed_of_section f' (x' j) (hxf' j))
  choose hdom hdvr using hdvr
  choose hdom' hdvr' using hdvr'
  have : QuasiCompact (U.ι ≫ X ↘ Spec (.of k)) := inferInstance
  exact ⟨preimage_eq_compl_range (x := y) (x' := y') sq hx hU,
    tameCurvePrimeToPConclusion_iff_of_isPullback (x := y) (x' := y') sq hX hx hinj hdom hdvr hdom'
      hdvr' hU ξ' g⟩

end Curve

section Main

/-- XIII.2.12 over an algebraically closed field of characteristic `0` with at most continuum many
elements. -/
theorem tameCurvePrimeToPConclusion_of_mk_le_continuum (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (hk : #k ≤ 𝔠) {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X] {n : ℕ}
    (x : Fin n → (Spec (.of k) ⟶ X)) (hxf : ∀ j, x j ≫ f = 𝟙 _)
    (hinj : Function.Injective fun j ↦ x j (IsLocalRing.closedPoint k)) {U : X.Opens}
    (hU : (U : Set X) = (Set.range fun j ↦ x j (IsLocalRing.closedPoint k))ᶜ) (Ω : Type) [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    TameCurvePrimeToPConclusion k X (AlgebraicGeometry.genus f) n
      (fun j ↦ x j (IsLocalRing.closedPoint k)) U Ω ξ := by
  obtain ⟨φ⟩ := Complex.nonempty_ringHom_of_mk_le_continuum k hk
  let _ : Algebra k ℂ := φ.toAlgebra
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k ℂ))
  have : GeometricallyConnected f := geometricallyConnected_of_isAlgClosed f
  have : ConnectedSpace ↥(pullback f ρ) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd f ρ)
  have hsq : IsPullback (pullback.fst f ρ) (pullback.snd f ρ) f ρ := IsPullback.of_hasPullback f ρ
  have : SmoothOfRelativeDimension 1 (pullback.snd f ρ) :=
    ExposeX.smoothOfRelativeDimension_baseChange 1 hsq ‹_›
  let x' (j) : Spec (.of ℂ) ⟶ pullback f ρ := pullback.lift (ρ ≫ x j) (𝟙 _)
    (by rw [Category.assoc, hxf j, Category.comp_id, Category.id_comp])
  have hx' (j) : x' j ≫ pullback.snd f ρ = 𝟙 _ := pullback.lift_snd _ _ _
  have hx (j) : x' j ≫ pullback.fst f ρ = ρ ≫ x j := pullback.lift_fst _ _ _
  -- a geometric point over the base change
  have hρ : Surjective ρ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  have he : Surjective (pullback.fst f ρ) := MorphismProperty.of_isPullback hsq.flip hρ
  obtain ⟨z, hz⟩ := he.surj (ξ (IsLocalRing.closedPoint Ω)).1
  have hzU : z ∈ pullback.fst f ρ ⁻¹ᵁ U := by
    change pullback.fst f ρ z ∈ U
    rw [hz]
    exact (ξ (IsLocalRing.closedPoint Ω)).2
  let ξ' := geometricPointAt (pullback.fst f ρ ⁻¹ᵁ U : Scheme.{0}) ⟨z, hzU⟩
  obtain ⟨hU', h⟩ := tameCurvePrimeToPConclusion_iff_of_isPullback_curve hsq x hxf x' hx' hx hinj hU
    ξ' (AlgebraicGeometry.genus f)
  have hmain := tameCurvePrimeToPConclusion_complex (pullback f ρ) (pullback.snd f ρ)
    (fun j ↦ x' j (IsLocalRing.closedPoint ℂ)) ?_ (fun j ↦ isClosed_of_section _ _ (hx' j)) _ hU' _
    ξ'
  · rw [AlgebraicGeometry.genus_baseChange k ℂ _ _ _ hsq] at hmain
    have h1 := h.mp hmain
    have hne : Nonempty (U : Scheme.{0}) := ⟨ξ (IsLocalRing.closedPoint Ω)⟩
    have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
    obtain ⟨_, -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f
    have : IsIntegral (U : Scheme.{0}) := isIntegral_of_isOpenImmersion U.ι
    have : ConnectedSpace (U : Scheme.{0}) := inferInstance
    obtain ⟨γ⟩ := etalePaths.nonempty _ Ω (ξ' ≫ pullback.fst f ρ ∣_ U) ξ
    exact tameCurvePrimeToPConclusion_of_path (k := k) h1 γ
  · intro i j hij
    refine hinj ?_
    have key (i) : pullback.fst f ρ (x' i (IsLocalRing.closedPoint ℂ)) =
        x i (IsLocalRing.closedPoint k) := by
      have h1 : (x' i ≫ pullback.fst f ρ) (IsLocalRing.closedPoint ℂ) =
          (ρ ≫ x i) (IsLocalRing.closedPoint ℂ) := by
        rw [hx i]
      exact (Scheme.Hom.comp_apply (x' i) (pullback.fst f ρ) _).symm.trans (h1.trans
        ((Scheme.Hom.comp_apply ρ (x i) _).trans (congrArg (x i) (Subsingleton.elim _ _))))
    change x i (IsLocalRing.closedPoint k) = x j (IsLocalRing.closedPoint k)
    rw [← key i, ← key j]
    exact congrArg _ hij

/-- **XIII.2.12 in characteristic `0`**: let `X` be a proper smooth connected curve of genus `g`
over an algebraically closed field `k` of characteristic `0`, let `a₁, …, aₙ` be distinct closed
points, and `U = X ∖ {a₁, …, aₙ}`. There are `xᵢ, yᵢ` (`i < g`) and `σⱼ` (`j < n`) in `π₁(U, ξ)`
which make `π₁(U, ξ)` the profinite group with the only relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, and `σⱼ`
generates an inertia group at `aⱼ`. Universe `0`. -/
theorem tameCurvePrimeToPConclusion_charZero (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace X] (g n : ℕ) (hg : f.genus = g) (a : Fin n → X) (ha : Function.Injective a)
    (hac : ∀ j, IsClosed {a j}) (U : X.Opens) (hU : (U : Set X) = (Set.range a)ᶜ) (Ω : Type)
    [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    TameCurvePrimeToPConclusion k X g n a U Ω ξ := by
  choose x hxf hxa using fun j ↦ exists_section_of_isClosed f (a j) (hac j)
  obtain rfl : a = fun j ↦ x j (IsLocalRing.closedPoint k) := funext fun j ↦ (hxa j).symm
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨k₀, X₀, q₀, e, x₀, hk₀, hc, ⟨hft, -, -⟩, h, hx₀⟩ :=
    exists_countable_model_with_points k f x hxf
  let ρ : Spec (.of k) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ k))
  have h' : IsPullback e f q₀ ρ := h
  -- the model is a proper smooth connected curve
  have : Flat ρ := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  have : Surjective ρ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  have : ExposeIX.UniversallySubmersive ρ := inferInstance
  have : IsProper q₀ := ExposeIX.isProper_of_isPullback h'.flip ‹_›
  have he : Surjective e := MorphismProperty.of_isPullback h'.flip ‹Surjective ρ›
  have : ConnectedSpace X₀ := he.surj.connectedSpace e.continuous
  have : Smooth q₀ := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h'.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm
  have : SmoothOfRelativeDimension 1 q₀ := ExposeX.smoothOfRelativeDimension_of_isPullback h' 1
  have hk₀c : #k₀ ≤ 𝔠 :=
    (Cardinal.mk_le_aleph0_iff.mpr hc).trans Cardinal.aleph0_le_continuum
  -- the points of the model
  have hpt (j) : e (x j (IsLocalRing.closedPoint k)) = x₀ j (IsLocalRing.closedPoint k₀) := by
    have h1 : (x j ≫ e) (IsLocalRing.closedPoint k) = (ρ ≫ x₀ j) (IsLocalRing.closedPoint k) := by
      rw [(hx₀ j).2]
      rfl
    exact (Scheme.Hom.comp_apply (x j) e _).symm.trans (h1.trans
      ((Scheme.Hom.comp_apply ρ (x₀ j) _).trans (congrArg (x₀ j) (Subsingleton.elim _ _))))
  let : X₀.Over (Spec (.of k₀)) := .ofHom q₀
  have : LocallyOfFiniteType (X₀ ↘ Spec (.of k₀)) := hft
  have hinj : Function.Injective fun j ↦ x₀ j (IsLocalRing.closedPoint k₀) := by
    intro i j hij
    let y (j) : SchemePoints k₀ X₀ := ⟨x₀ j, (hx₀ j).1⟩
    have h1 : y i = y j := SchemePoints.equivClosedPoints.injective (Subtype.ext hij)
    have h2 : x₀ i = x₀ j := congrArg Subtype.val h1
    have h3 : x i = x j := h'.hom_ext (by rw [(hx₀ i).2, (hx₀ j).2, h2]) (by rw [hxf i, hxf j])
    exact ha (by simp only [h3])
  let U₀ : X₀.Opens := ⟨(Set.range fun j ↦ x₀ j (IsLocalRing.closedPoint k₀))ᶜ, by
    rw [← Set.biUnion_of_singleton (Set.range fun j ↦ x₀ j (IsLocalRing.closedPoint k₀))]
    refine (Set.Finite.isClosed_biUnion (Set.toFinite _) ?_).isOpen_compl
    rintro _ ⟨i, rfl⟩
    exact isClosed_of_section q₀ (x₀ i) (hx₀ i).1⟩
  have hx₀' (j) : x j ≫ e = ρ ≫ x₀ j := (hx₀ j).2
  obtain rfl : U = e ⁻¹ᵁ U₀ := by
    apply SetLike.coe_injective
    rw [hU]
    let : X.Over (Spec (.of k)) := .ofHom f
    exact (preimage_eq_compl_range (x := fun j ↦ (⟨x₀ j, (hx₀ j).1⟩ : SchemePoints k₀ X₀))
      (x' := fun j ↦ (⟨x j, hxf j⟩ : SchemePoints k X)) h' hx₀' rfl).symm
  obtain ⟨-, hiff⟩ := tameCurvePrimeToPConclusion_iff_of_isPullback_curve h' x₀
    (fun j ↦ (hx₀ j).1) x hxf hx₀' hinj (U := U₀) rfl ξ g
  rw [hiff, ← hg, Scheme.Hom.genus_eq_stacks, AlgebraicGeometry.genus_baseChange k₀ k e f q₀ h']
  exact tameCurvePrimeToPConclusion_of_mk_le_continuum k₀ hk₀c q₀ x₀ (fun j ↦ (hx₀ j).1) hinj rfl
    Ω _

/-- If every prime number is in `L`, a profinite group is equal to its largest pro-`L` quotient. -/
lemma proLKernel_eq_bot {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {L : Set ℕ} (hL : ∀ p : ℕ, p.Prime → p ∈ L) :
    proLKernel L Γ = ⊥ := by
  rw [← ExposeX.proLKernel_univ (Γ := Γ)]
  have h (N : Subgroup Γ) : IsLIndex L N ↔ IsLIndex Set.univ N :=
    ⟨fun h ↦ ⟨h.1, fun _ _ _ ↦ trivial⟩, fun h ↦ ⟨h.1, fun p hp _ ↦ hL p hp⟩⟩
  simp only [proLKernel, h]

/-- **XIII.2.12 in characteristic `0`**, as SGA states it: let `X` be a proper smooth connected
curve of genus `g` over an algebraically closed field `k` of characteristic `0`, let `a₁, …, aₙ` be
distinct closed points, and `U = X ∖ {a₁, …, aₙ}`. The tame fundamental group of `U` is
topologically generated by elements `xᵢ, yᵢ, σⱼ` with the relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, such that
`σⱼ` generates an inertia group at `aⱼ`. Elements `x'ᵢ, y'ᵢ, σ'ⱼ` with this relation in a finite
group are the images of `xᵢ, yᵢ, σⱼ` by a homomorphism of the tame fundamental group.

This is the conclusion of `TameCurveFundamentalGroupStatement`, for `k` algebraically closed of
characteristic `0`, in universe `0`. -/
theorem tameCurveFundamentalGroup_charZero (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace X] (g n : ℕ) (hg : f.genus = g) (a : Fin n → X) (ha : Function.Injective a)
    (hac : ∀ j, IsClosed {a j}) (U : X.Opens) (hU : (U : Set X) = (Set.range a)ᶜ) (Ω : Type)
    [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    ∃ (x y : Fin g → ExposeV.etaleFundamentalGroup Ω ξ)
      (σ : Fin n → ExposeV.etaleFundamentalGroup Ω ξ),
      surfaceWord x y σ ∈ tameKernel f U ξ ∧
      Dense ((Subgroup.closure (Set.range x ∪ Set.range y ∪ Set.range σ) ⊔ tameKernel f U ξ :
        Subgroup (ExposeV.etaleFundamentalGroup Ω ξ)) : Set (ExposeV.etaleFundamentalGroup Ω ξ)) ∧
      (∀ j, ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : IsSepClosed Ω₀) (xb : Spec (.of Ω₀) ⟶ X)
        (H : Subgroup (ExposeV.etaleFundamentalGroup Ω ξ)),
        xb.imagePoint = a j ∧ IsInertiaSubgroupAt U xb ξ H ∧
        (H ⊔ tameKernel f U ξ).topologicalClosure =
          (Subgroup.zpowers (σ j) ⊔ tameKernel f U ξ).topologicalClosure) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G],
        IsLGroup (primesDifferentFrom (ringChar k)) G →
        ∀ (x' y' : Fin g → G) (σ' : Fin n → G), surfaceWord x' y' σ' = 1 →
          Subgroup.closure (Set.range x' ∪ Set.range y' ∪ Set.range σ') = ⊤ →
          ∃ φ : ContinuousMonoidHom (ExposeV.etaleFundamentalGroup Ω ξ) G,
            tameKernel f U ξ ≤ (φ : ExposeV.etaleFundamentalGroup Ω ξ →* G).ker ∧
            ⇑φ ∘ x = x' ∧ ⇑φ ∘ y = y' ∧ ⇑φ ∘ σ = σ' := by
  obtain ⟨x, y, σ, h, hin⟩ :=
    tameCurvePrimeToPConclusion_charZero k X f g n hg a ha hac U hU Ω ξ
  have hne : Nonempty (U : Scheme.{0}) := ⟨ξ (IsLocalRing.closedPoint Ω)⟩
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨_, -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f
  have : IsIntegral (U : Scheme.{0}) := isIntegral_of_isOpenImmersion U.ι
  have : ConnectedSpace (U : Scheme.{0}) := inferInstance
  -- in characteristic `0`, all prime numbers are allowed, and every covering is tame
  have hL : ∀ p : ℕ, p.Prime → p ∈ primesDifferentFrom (ringChar k) := fun p hp ↦
    ⟨hp, by rw [ringChar.eq_zero]; exact hp.ne_zero⟩
  have hK : proLKernel (primesDifferentFrom (ringChar k)) (etaleFundamentalGroup Ω ξ) = ⊥ :=
    proLKernel_eq_bot hL
  have hT : tameKernel f U ξ = ⊥ := by
    rw [eq_bot_iff, ← hK]
    refine primeToPCoveringsTameStatement k X f U ?_ Ω ξ
    rw [hU, compl_compl]
    exact Set.finite_range a
  rw [hT]
  rw [hK] at hin
  refine ⟨x, y, σ, ?_, ?_, hin, fun G _ _ _ hG x' y' σ' hrel _ ↦ ?_⟩
  · rw [← hK]
    exact h.1
  · rw [sup_bot_eq]
    refine ExposeX.dense_closure_of_forall_hom fun G _ _ _ _ φ ψ hφ ↦
      (h.2 G ⟨inferInstance, fun p hp _ ↦ hL p hp⟩).1 φ ψ ?_ ?_ ?_
    · exact funext fun i ↦ hφ _ (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact funext fun i ↦ hφ _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact funext fun i ↦ hφ _ (Or.inr ⟨i, rfl⟩)
  · obtain ⟨φ, h1, h2, h3⟩ := (h.2 G hG).2 x' y' σ' hrel
    exact ⟨φ, bot_le, h1, h2, h3⟩

end Main

end SGA.SGA1.ExposeXIII
