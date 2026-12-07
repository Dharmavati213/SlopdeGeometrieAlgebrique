/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Birational.Composition
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Ideal
import SGA.SGA1.ExposeX.NormalCompleteLocalBase

/-!
# SGA 1, Exposé X, text after X.3.3: the rational maps of SGA do not compose

SGA says: the connected regular locally noetherian schemes, with the dominant rational maps that
are defined outside a closed subset of codimension `≥ 2`, form a category, and `π₁` is a functor on
it. These rational maps are not stable under composition, so they do not form a category. Here is
the example, on the plane `𝔸² = Spec k[x, y]` over a field `k`:

* `f : 𝔸² ⟶ 𝔸²`, `(x, y) ↦ (x, xy)`, is a dominant morphism (`planeChart`);
* the identity of `𝔸² ∖ {0}` is a dominant rational map `g : 𝔸² ⇢ 𝔸² ∖ {0}`. It is defined
  outside the origin, a point of codimension `2` (`toPuncturedPlane`);
* the composed rational map `𝔸² ⇢ 𝔸² ∖ {0}` (mathlib's `RationalMap.comp`) is defined exactly on
  `D(x)` (`domain_comp_toPuncturedPlane`). So it is not defined at the generic point of the line
  `x = 0`, where the local ring has dimension `1`
  (`exists_ringKrullDim_le_one_not_mem_domain_comp`).

The general fact behind it (`domain_comp_openPartialMap`): let `f : X ⟶ Y` be dominant, `X` reduced
and `Y` separated, and `V ⊆ Y` a dense open set. The rational map `X ⇢ V` made of `f` and of the
identity of `V` is defined exactly on `f⁻¹(V)`.

What holds instead is proved in `RationalMapFunctor` (`rationalPullbackCompIso`): if the composed
map is defined outside codimension `2`, its functor is the composed functor.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace SGA.SGA1.ExposeX

section General

variable {X Y : Scheme.{u}}

/-- The rational map `Y ⇢ V` given by the identity of a dense open subset `V` of `Y`. -/
def openPartialMap (V : Y.Opens) (hV : Dense (V : Set Y)) : Y.PartialMap V :=
  ⟨V, hV, 𝟙 _⟩

variable [PreirreducibleSpace X] [Nonempty Y] (f : X ⟶ Y) [IsDominant f] (V : Y.Opens)
  (hV : Dense (V : Set Y))

lemma comp_openPartialMap_hom_ι :
    (f.toPartialMap.comp (openPartialMap V hV)).hom ≫ V.ι =
      (f.toPartialMap.comp (openPartialMap V hV)).domain.ι ≫ f := by
  change ((f.toPartialMap.domain.ι.isoImage _).inv ≫ f.toPartialMap.hom ∣_ V ≫ 𝟙 _) ≫ V.ι =
    (f.toPartialMap.domain.ι ''ᵁ f.toPartialMap.hom ⁻¹ᵁ V).ι ≫ f
  simp only [Category.id_comp, Category.assoc, morphismRestrict_ι]
  simp only [Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom]
  exact Scheme.Hom.isoImage_inv_ι_assoc _ _ _

/-- If `f : X ⟶ Y` is dominant, `X` is reduced and `Y` is separated, then the rational map `X ⇢ V`
made of `f` and of the identity of a dense open subset `V` of `Y` is defined exactly on
`f⁻¹(V)`. -/
theorem domain_comp_openPartialMap [IsReduced X] [Y.IsSeparated] :
    (f.toRationalMap.comp (openPartialMap V hV).toRationalMap).domain = f ⁻¹ᵁ V := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h, hxh, e⟩ := Scheme.RationalMap.mem_domain.mp hx
    rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff] at e
    obtain ⟨W, hW, hWl, hWr, he⟩ := e
    have he' : X.homOfLE hWl ≫ h.hom =
        X.homOfLE hWr ≫ (f.toPartialMap.comp (openPartialMap V hV)).hom := he
    have : IsDominant (X.homOfLE hWl) := Opens.isDominant_homOfLE hW hWl
    have key : h.hom ≫ V.ι = h.domain.ι ≫ f := by
      refine ext_of_isDominant_of_isSeparated (terminal.from Y) (terminal.hom_ext _ _)
        (X.homOfLE hWl) ?_
      calc X.homOfLE hWl ≫ h.hom ≫ V.ι = (X.homOfLE hWl ≫ h.hom) ≫ V.ι :=
            (Category.assoc _ _ _).symm
        _ = X.homOfLE hWr ≫ (f.toPartialMap.comp (openPartialMap V hV)).hom ≫ V.ι := by
            rw [he', Category.assoc]
        _ = X.homOfLE hWl ≫ h.domain.ι ≫ f := by
            rw [comp_openPartialMap_hom_ι, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
    obtain ⟨y, rfl⟩ : ∃ y : h.domain.toScheme, h.domain.ι y = x := ⟨⟨x, hxh⟩, rfl⟩
    have h2 : f (h.domain.ι y) = V.ι (h.hom y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, key]
    change f (h.domain.ι y) ∈ V
    rw [h2]
    exact (h.hom y).2
  · intro x hx
    rw [Scheme.RationalMap.toRationalMap_comp]
    apply Scheme.PartialMap.le_domain_toRationalMap
    exact ⟨⟨x, trivial⟩, hx, rfl⟩

end General

section Plane

variable (k : Type u) [Field k]

/-- The plane `𝔸² = Spec k[x, y]`. -/
noncomputable abbrev plane : Scheme.{u} := Spec (.of (MvPolynomial (Fin 2) k))

/-- The ring map `x ↦ x`, `y ↦ xy`. -/
noncomputable def planeChartRingHom : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (aeval ![X 0, X 0 * X 1]).toRingHom

/-- The morphism `(x, y) ↦ (x, xy)` from `𝔸²` to `𝔸²`. -/
noncomputable def planeChart : plane k ⟶ plane k :=
  Spec.map (CommRingCat.ofHom (planeChartRingHom k))

lemma planeChartRingHom_X_zero : planeChartRingHom k (X 0) = X 0 := by
  simp [planeChartRingHom]

lemma planeChartRingHom_X_one : planeChartRingHom k (X 1) = X 0 * X 1 := by
  simp [planeChartRingHom]

lemma constantCoeff_planeChartRingHom (p : MvPolynomial (Fin 2) k) :
    constantCoeff (planeChartRingHom k p) = constantCoeff p := by
  have : constantCoeff.comp (planeChartRingHom k) = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [planeChartRingHom]
    · intro i
      fin_cases i <;> simp [planeChartRingHom]
  exact congr($this p)

/-- The map on exponents `(a, b) ↦ (a + b, b)` behind `planeChartRingHom`. -/
noncomputable def planeChartExponent : (Fin 2 →₀ ℕ) →+ (Fin 2 →₀ ℕ) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom 0).comp (Finsupp.applyAddHom 1)

lemma planeChartExponent_injective : Function.Injective (planeChartExponent) := by
  intro m n hmn
  have h1 : m 1 = n 1 := by
    have := congr($hmn 1)
    simpa [planeChartExponent, Finsupp.single_apply] using this
  have : m + Finsupp.single 0 (m 1) = n + Finsupp.single 0 (m 1) := by
    simpa [planeChartExponent, h1] using hmn
  exact add_right_cancel this

lemma planeChartRingHom_eq_mapDomainRingHom : planeChartRingHom k =
    (AddMonoidAlgebra.mapDomainRingHom k planeChartExponent :
      MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have h1 : planeChartRingHom k (C r) = C r := by simp [planeChartRingHom]
    have h2 : (AddMonoidAlgebra.mapDomainRingHom k planeChartExponent :
        MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k) (C r) = C r := by
      rw [AddMonoidAlgebra.mapDomainRingHom_apply]
      change AddMonoidAlgebra.mapDomain planeChartExponent
          (AddMonoidAlgebra.single (0 : Fin 2 →₀ ℕ) r) = AddMonoidAlgebra.single 0 r
      rw [AddMonoidAlgebra.mapDomain_single, map_zero]
    rw [h1, h2]
  · intro i
    have h2 : (AddMonoidAlgebra.mapDomainRingHom k planeChartExponent :
        MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k) (X i) =
          monomial (planeChartExponent (Finsupp.single i 1)) 1 := by
      rw [AddMonoidAlgebra.mapDomainRingHom_apply]
      change AddMonoidAlgebra.mapDomain planeChartExponent
          (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : k)) =
        AddMonoidAlgebra.single (planeChartExponent (Finsupp.single i 1)) (1 : k)
      rw [AddMonoidAlgebra.mapDomain_single]
    rw [h2]
    match i with
    | 0 =>
      rw [planeChartRingHom_X_zero]
      simp [planeChartExponent]
      rfl
    | 1 =>
      rw [planeChartRingHom_X_one]
      simp only [planeChartExponent, AddMonoidHom.add_apply, AddMonoidHom.id_apply,
        AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.applyAddHom_apply,
        Finsupp.single_eq_same, Finsupp.singleAddHom_apply]
      rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, one_mul, add_comm]

lemma planeChartRingHom_injective : Function.Injective (planeChartRingHom k) := by
  rw [planeChartRingHom_eq_mapDomainRingHom]
  exact AddMonoidAlgebra.mapDomain_injective planeChartExponent_injective

instance : IsDominant (planeChart k) := by
  constructor
  have : RingHom.ker (planeChartRingHom k) ≤ nilradical _ := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (planeChartRingHom_injective k)]
    exact bot_le
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr this

/-- The ideal `(x, y)` of the origin: the polynomials with constant coefficient `0`. -/
lemma isMaximal_ker_constantCoeff :
    (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, constantCoeff_C _ _⟩

/-- The origin of `𝔸²`. -/
noncomputable def origin : plane k :=
  ⟨RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k),
    (isMaximal_ker_constantCoeff k).isPrime⟩

lemma isClosed_origin : IsClosed ({origin k} : Set (plane k)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (isMaximal_ker_constantCoeff k)

/-- The punctured plane `𝔸² ∖ {0}`. -/
def puncturedPlane : (plane k).Opens :=
  ⟨{origin k}ᶜ, (isClosed_origin k).isOpen_compl⟩

lemma isPrime_span_X_zero : (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero _)).mpr (X_prime)

/-- The generic point of the line `x = 0`: the prime ideal `(x)`. -/
noncomputable def lineGenericPoint : plane k :=
  ⟨Ideal.span {X 0}, isPrime_span_X_zero k⟩

lemma span_X_zero_lt_ker_constantCoeff :
    Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} < RingHom.ker constantCoeff := by
  refine lt_of_le_of_ne ?_ fun h ↦ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    simp
  · have : (X 1 : MvPolynomial (Fin 2) k) ∈ Ideal.span {X 0} := by
      rw [h]
      simp
    rw [Ideal.mem_span_singleton, X_dvd_X] at this
    exact absurd this (by decide)

/-- The image of the generic point of the line `x = 0` by `(x, y) ↦ (x, xy)` is the origin. -/
lemma planeChart_lineGenericPoint : planeChart k (lineGenericPoint k) = origin k := by
  apply PrimeSpectrum.ext
  change Ideal.comap (planeChartRingHom k) (Ideal.span {X 0}) = RingHom.ker constantCoeff
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hp)
    rw [RingHom.mem_ker, ← constantCoeff_planeChartRingHom, ← hq]
    simp
  · intro hp
    have hspan : p ∈ Ideal.span (X '' Set.univ) := by
      rw [mem_ideal_span_X_image]
      intro m hm
      by_contra h
      push Not at h
      have hm0 : m = 0 := Finsupp.ext fun i ↦ h i (Set.mem_univ i)
      rw [hm0, mem_support_iff, ← constantCoeff_eq] at hm
      exact hm hp
    have hle : Ideal.span (X '' Set.univ) ≤
        Ideal.comap (planeChartRingHom k) (Ideal.span {X 0}) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      match i with
      | 0 => rw [planeChartRingHom_X_zero]; exact Ideal.mem_span_singleton_self _
      | 1 =>
        rw [planeChartRingHom_X_one]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    exact hle hspan

lemma ringKrullDim_stalk_eq_height (x : plane k) :
    ringKrullDim ((plane k).presheaf.stalk x) = x.asIdeal.height := by
  have : x.asIdeal.IsPrime := x.isPrime
  let _: Algebra (MvPolynomial (Fin 2) k) ((plane k).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime ((plane k).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ x
  exact IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal _

/-- The local ring of `𝔸²` at the generic point of the line `x = 0` has dimension `≤ 1` (Krull's
principal ideal theorem). -/
lemma ringKrullDim_stalk_lineGenericPoint :
    ringKrullDim ((plane k).presheaf.stalk (lineGenericPoint k)) ≤ 1 := by
  rw [ringKrullDim_stalk_eq_height]
  have := isPrime_span_X_zero k
  have h := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}) (Ideal.span {X 0})
    (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
  exact_mod_cast h

/-- The local ring of `𝔸²` at the origin has dimension `≥ 2`. -/
lemma two_le_ringKrullDim_stalk_origin :
    2 ≤ ringKrullDim ((plane k).presheaf.stalk (origin k)) := by
  rw [ringKrullDim_stalk_eq_height]
  have := isPrime_span_X_zero k
  have := (isMaximal_ker_constantCoeff k).isPrime
  have hne : Ideal.span {(X 0 : MvPolynomial (Fin 2) k)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_ne_zero _
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (span_X_zero_lt_ker_constantCoeff k)
  have h3 : (2 : ℕ∞) ≤ (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)).height := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ (⊥ : Ideal (MvPolynomial (Fin 2) k)).height + 1 + 1 := by gcongr; exact zero_le
      _ ≤ (Ideal.span {(X 0 : MvPolynomial (Fin 2) k)}).height + 1 := by gcongr
      _ ≤ _ := h2
  have h4 : (origin k).asIdeal = RingHom.ker constantCoeff := rfl
  rw [h4]
  calc (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ _ := WithBot.coe_le_coe.mpr h3

lemma dense_puncturedPlane : Dense ((puncturedPlane k : (plane k).Opens) : Set (plane k)) := by
  refine (puncturedPlane k).2.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ ?_⟩
  have h' : (⊥ : Ideal (MvPolynomial (Fin 2) k)) = RingHom.ker constantCoeff :=
    congr(PrimeSpectrum.asIdeal $(Set.mem_singleton_iff.mp h))
  have : (X 0 : MvPolynomial (Fin 2) k) ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)) := by
    rw [h']
    simp
  exact X_ne_zero (R := k) (0 : Fin 2) ((Submodule.mem_bot _).mp this)

/-- The identity of `𝔸² ∖ {0}`, as a rational map `𝔸² ⇢ 𝔸² ∖ {0}`. -/
noncomputable def toPuncturedPlane : plane k ⤏ puncturedPlane k :=
  (openPartialMap (puncturedPlane k) (dense_puncturedPlane k)).toRationalMap

instance : (toPuncturedPlane k).IsDominant :=
  (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    (show IsDominant (𝟙 (puncturedPlane k).toScheme) from inferInstance)

/-- The composed rational map `𝔸² ⟶ 𝔸² ⇢ 𝔸² ∖ {0}`, `(x, y) ↦ (x, xy)`, is defined exactly on
`D(x)`, the inverse image of `𝔸² ∖ {0}`. -/
theorem domain_comp_toPuncturedPlane :
    ((planeChart k).toRationalMap.comp (toPuncturedPlane k)).domain =
      planeChart k ⁻¹ᵁ puncturedPlane k :=
  domain_comp_openPartialMap (planeChart k) (puncturedPlane k) (dense_puncturedPlane k)

lemma smooth_plane :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))) :=
  have : Algebra.Smooth k (MvPolynomial (Fin 2) k) := ⟨inferInstance, inferInstance⟩
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr this)

theorem isRegularScheme_plane : IsRegularScheme (plane k) :=
  have := smooth_plane k
  isRegularScheme_of_smooth k (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))))

theorem isRegularScheme_puncturedPlane : IsRegularScheme (puncturedPlane k) :=
  have := smooth_plane k
  isRegularScheme_of_smooth k
    ((puncturedPlane k).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k))))

instance : Nonempty (puncturedPlane k) :=
  have := (dense_puncturedPlane k).nonempty.to_subtype
  this

instance : IsIntegral (puncturedPlane k) :=
  isIntegral_of_isOpenImmersion (puncturedPlane k).ι

/-- X.3.3 (text): SGA says that `π₁` is a functor on the category of connected regular locally
noetherian schemes, whose maps are the dominant rational maps defined outside a closed subset of
codimension `≥ 2`. These maps are not stable under composition, so this category does not exist as
stated. Over any field `k`:

* `𝔸²` and `𝔸² ∖ {0}` are integral, regular and noetherian (the first by instances);
* `f : 𝔸² ⟶ 𝔸²`, `(x, y) ↦ (x, xy)`, is a dominant morphism (an instance);
* the identity `g : 𝔸² ⇢ 𝔸² ∖ {0}` is a dominant rational map, defined outside a closed subset
  where the local rings have dimension `≥ 2`;
* but the composed rational map `g ∘ f` is not defined at a point where the local ring has
  dimension `≤ 1` (the generic point of the line `x = 0`).

Codimension is measured as in `RationalMapFunctor`, by the dimension of the local rings. -/
theorem exists_ringKrullDim_le_one_not_mem_domain_comp :
    IsRegularScheme (plane k) ∧ IsRegularScheme (puncturedPlane k) ∧
      IsIntegral (puncturedPlane k) ∧ (toPuncturedPlane k).IsDominant ∧
      (∀ x ∉ (toPuncturedPlane k).domain, 2 ≤ ringKrullDim ((plane k).presheaf.stalk x)) ∧
      ∃ x ∉ ((planeChart k).toRationalMap.comp (toPuncturedPlane k)).domain,
        ringKrullDim ((plane k).presheaf.stalk x) ≤ 1 := by
  refine ⟨isRegularScheme_plane k, isRegularScheme_puncturedPlane k, inferInstance, inferInstance,
    fun x hx ↦ ?_, lineGenericPoint k, ?_, ringKrullDim_stalk_lineGenericPoint k⟩
  · have hxV : x ∉ puncturedPlane k := fun h ↦
      hx (Scheme.PartialMap.le_domain_toRationalMap _ h)
    have : x = origin k := by
      by_contra h
      exact hxV h
    rw [this]
    exact two_le_ringKrullDim_stalk_origin k
  · rw [domain_comp_toPuncturedPlane]
    change planeChart k (lineGenericPoint k) ∉ puncturedPlane k
    rw [planeChart_lineGenericPoint]
    exact fun h ↦ h rfl

end Plane

end SGA.SGA1.ExposeX
