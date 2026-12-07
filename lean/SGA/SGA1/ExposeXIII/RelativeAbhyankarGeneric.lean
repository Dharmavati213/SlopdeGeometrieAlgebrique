/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarRadicial
import SGA.SGA1.ExposeXIII.TameRamificationIndEtale

/-!
# SGA 1, Exposé XIII, 5.5: the tameness hypothesis at a point of the geometric generic fibre

The hypothesis of XIII.5.5 is that the étale covering `V₁` of `U₁ ⊆ X₁ = Spec A` is tamely
ramified on the geometric fibres of `X₁ → S` over the maximal points of `S` (XIII.2.1.1,
`IsTamelyRamifiedSheafAt`). Over a field this was turned into the tameness of `Γ(V₁)` along the
`(aᵢ)` (XIII.2.3 c)) using a point of the geometric fibre whose local ring is radicial over
`A_(a_j)` (`isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_radicial`). Over a base which is
not a field, at the generic point of `div a_j` the local ring `𝒪_{Z,y}` of the geometric generic
fibre `Z = Spec A ×_S Spec Ω` is radicial over a ring `R₁` which is ind-étale (not radicial) over
the non-henselian discrete valuation ring `A_(a_j)`: `R₁` is a local ring of
`A_(a_j) ⊗_{K₀} K₀^{sep}`, `K₀` the function field of `S`.

`isTamelyRamifiedAt_of_isTamelyRamifiedSheafAt_of_indEtale` takes such a factorization
`A_(a_j) → R₁ → 𝒪_{Z,y}` (`R₁` a discrete valuation ring with the uniformizer of `A_(a_j)` and a
separable residue extension, `R₁ → 𝒪_{Z,y}` local, injective and radicial) and descends the
hypothesis at `y` to `A_(a_j)` (`IsTameAlgebra.of_baseChange_of_isPurelyInseparable`). The ring
`A` is only assumed to be a domain with `A_(a_j)` a discrete valuation ring (no regularity), so
that the lemma also applies over normal bases.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open ExposeV

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the hypothesis at a point of the geometric generic fibre, at one component `div a_j`.
Let `A` be a domain, `aᵢ` (`i ∈ I`) nonzero elements with `(a_j)` prime, `A_(a_j)` a discrete
valuation ring and `aᵢ ∉ (a_j)` for `i ≠ j`, `U₁ = D(∏ aᵢ) ⊆ Spec A`, `q : Spec A ⟶ S`,
`s̄ : Spec Ω ⟶ S` a geometric point and `V₁` an étale covering of `U₁` tamely ramified along
`Spec A - U₁` at `s̄` (XIII.2.1.1). Let `y` be a point of `Z = Spec A ×_S Spec Ω` over `(a_j)`
with no strict generization in its fibre, `𝒪_{Z,y}` a domain, and suppose `A_(a_j) → 𝒪_{Z,y}`
factors as `A_(a_j) → R₁ → 𝒪_{Z,y}`, where `R₁` is a discrete valuation ring, `𝔪_{A_(a_j)}`
generates `𝔪_{R₁}`, the residue extension is separable, and `χ : R₁ → 𝒪_{Z,y}` is local,
injective and radicial. Then every prime over `(a_j)` of the normalization of `A` in
`Frac A ⊗_A Γ(V₁)` is tamely ramified (the component `j` of XIII.2.3 c)). -/
theorem isTamelyRamifiedAt_of_isTamelyRamifiedSheafAt_of_indEtale (A : Type u) [CommRing A]
    [IsDomain A] {I : Type} [Fintype I] (a : I → A) (ha : ∀ i, a i ≠ 0) (j : I)
    [(Ideal.span {a j}).IsPrime] [IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {a j}))]
    (hsep : ∀ i, i ≠ j → a i ∉ Ideal.span {a j}) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) {S : Scheme.{u}} (q : Spec (.of A) ⟶ S)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω s)
    (y : ↥(pullback q s)) (hy : (pullback.fst q s y).asIdeal = Ideal.span {a j})
    (hfib : ∀ z, pullback.fst q s z = pullback.fst q s y → z ⤳ y → z = y)
    [IsDomain ((pullback q s).presheaf.stalk y)]
    (R₁ : Type u) [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [Algebra (Localization.AtPrime (Ideal.span {a j})) R₁]
    [IsLocalHom (algebraMap (Localization.AtPrime (Ideal.span {a j})) R₁)]
    (hm : (maximalIdeal (Localization.AtPrime (Ideal.span {a j}))).map
      (algebraMap (Localization.AtPrime (Ideal.span {a j})) R₁) = maximalIdeal R₁)
    [Algebra.IsSeparable (ResidueField (Localization.AtPrime (Ideal.span {a j})))
      (ResidueField R₁)]
    (χ : R₁ →+* (pullback q s).presheaf.stalk y) [IsLocalHom χ] (hinj : Function.Injective χ)
    (r : ℕ) [ExpChar R₁ r] (hrad : ∀ t, ∃ n : ℕ, t ^ r ^ n ∈ χ.range)
    (hχ : ∀ x : A, χ (algebraMap _ R₁ (algebraMap A (Localization.AtPrime (Ideal.span {a j})) x)) =
      (pullback.fst q s).stalkMap y ((Spec.stalkIso (.of A) (pullback.fst q s y)).inv.hom
        (algebraMap A (Localization.AtPrime (pullback.fst q s y).asIdeal) x))) :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] Γ(V₁.left, ⊤)))) [Q.IsPrime],
      Q.LiesOver (Ideal.span {a j}) → IsTamelyRamifiedAt A Q := by
  classical
  let _ : Algebra A Γ(V₁.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
  have : Etale V₁.hom := V₁.prop.2
  have : IsFinite V₁.hom := V₁.prop.1
  have hprod : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i
  obtain ⟨hEt, hFin⟩ := etale_and_finite_fractionRing_tensorProduct A _ hprod U₁ hU V₁
  intro Q _ hQ
  set p := Ideal.span {a j} with hpdef
  let e : pullback q s ⟶ Spec (.of A) := pullback.fst q s
  let D := (pullback q s).presheaf.stalk y
  let R := Localization.AtPrime p
  -- `R₁ → D` and the induced `A`-algebra structure on `D`
  let _ : Algebra R₁ D := χ.toAlgebra
  let _ : Algebra A R₁ := ((algebraMap R R₁).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R R₁ := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra A D := ((algebraMap R₁ D).comp (algebraMap A R₁)).toAlgebra
  have : IsScalarTower A R₁ D := .of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalHom (algebraMap R₁ D) := ‹IsLocalHom χ›
  have hχinj : Function.Injective (algebraMap R₁ D) := hinj
  have : ExpChar D r := expChar_of_injective_algebraMap hχinj r
  have : Algebra.IsIntegral R₁ D := ⟨fun t ↦ by
    obtain ⟨n, c, hc⟩ := hrad t
    refine ⟨Polynomial.X ^ r ^ n - Polynomial.C c,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (expChar_pos R₁ r).ne'), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change t ^ r ^ n - χ c = 0
    rw [hc, sub_self]⟩
  -- `R → R₁` is injective: a uniformizer of `R` stays nonzero
  have hRR₁ : Function.Injective (algebraMap R R₁) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hϖ₁ : algebraMap R R₁ ϖ ≠ 0 := by
      intro h0
      have : maximalIdeal R₁ = ⊥ := by
        rw [← hm, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
          Set.image_singleton, h0, Ideal.span_singleton_eq_bot.mpr rfl]
      exact IsDiscreteValuationRing.not_a_field R₁ this
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    rw [map_mul, map_pow] at hx
    exact pow_ne_zero n hϖ₁ ((Units.mul_right_eq_zero (v.map (algebraMap R R₁).toMonoidHom)).mp hx)
  -- `R = A_p` and the fraction field `K = Frac A`
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra R (FractionRing A) := (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A R (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing R (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  -- the fields of fractions `K₁ = Frac R₁` and `K' = Frac D`, with `K'/K₁` purely inseparable
  let K₁ := FractionRing R₁
  let K' := FractionRing D
  have hg : Function.Injective (algebraMap R₁ K') := by
    rw [IsScalarTower.algebraMap_eq R₁ D K']
    exact (IsFractionRing.injective D K').comp hχinj
  let _ : Algebra K₁ K' := (IsFractionRing.lift hg).toAlgebra
  have : IsScalarTower R₁ K₁ K' :=
    .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hg x).symm
  have hg₁ : Function.Injective (algebraMap R K₁) := by
    rw [IsScalarTower.algebraMap_eq R R₁ K₁]
    exact (IsFractionRing.injective R₁ K₁).comp hRR₁
  let _ : Algebra (FractionRing A) K₁ := (IsFractionRing.lift hg₁).toAlgebra
  have : IsScalarTower R (FractionRing A) K₁ :=
    .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hg₁ x).symm
  let _ : Algebra (FractionRing A) K' :=
    ((algebraMap K₁ K').comp (algebraMap (FractionRing A) K₁)).toAlgebra
  have : IsScalarTower (FractionRing A) K₁ K' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (FractionRing A) K' := .of_algebraMap_eq fun x ↦ by
    have e1 : algebraMap A K' x = algebraMap R₁ K' (algebraMap R R₁ (algebraMap A R x)) := by
      rw [IsScalarTower.algebraMap_apply R₁ D K']
      rfl
    rw [e1, IsScalarTower.algebraMap_apply R₁ K₁ K',
      IsScalarTower.algebraMap_apply A R (FractionRing A)]
    change _ = algebraMap K₁ K' (algebraMap (FractionRing A) K₁
      (algebraMap R (FractionRing A) (algebraMap A R x)))
    rw [← IsScalarTower.algebraMap_apply R (FractionRing A) K₁,
      IsScalarTower.algebraMap_apply R R₁ K₁]
  have : ExpChar K₁ r := expChar_of_injective_algebraMap (IsFractionRing.injective R₁ K₁) r
  have : IsPurelyInseparable K₁ K' := by
    rw [isPurelyInseparable_iff_pow_mem K₁ r]
    intro x
    obtain ⟨d₁, d₂, hd₂, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    obtain ⟨n₁, c₁, hc₁⟩ := hrad d₁
    obtain ⟨n₂, c₂, hc₂⟩ := hrad d₂
    have h₁ : d₁ ^ r ^ (n₁ + n₂) = algebraMap R₁ D (c₁ ^ r ^ n₂) := by
      rw [map_pow]
      change _ = χ c₁ ^ _
      rw [hc₁, ← pow_mul, ← pow_add]
    have h₂ : d₂ ^ r ^ (n₁ + n₂) = algebraMap R₁ D (c₂ ^ r ^ n₁) := by
      rw [map_pow]
      change _ = χ c₂ ^ _
      rw [hc₂, ← pow_mul, ← pow_add, add_comm]
    refine ⟨n₁ + n₂, algebraMap R₁ K₁ (c₁ ^ r ^ n₂) / algebraMap R₁ K₁ (c₂ ^ r ^ n₁), ?_⟩
    rw [map_div₀, div_pow, ← map_pow, ← map_pow, h₁, h₂, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply R₁ D K',
      ← IsScalarTower.algebraMap_apply R₁ D K']
  -- the morphism `κ : Spec K ⟶ U₁`
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) ⊆
      Set.range U₁.ι := by
    rw [Scheme.Opens.range_ι, hU]
    rintro _ ⟨x, rfl⟩
    rw [Spec.map_apply]
    change (∏ i, a i) ∉ Ideal.comap (algebraMap A (FractionRing A)) x.asIdeal
    rw [Ideal.mem_comap, Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot,
      map_eq_zero_iff _ (IsFractionRing.injective A _)]
    exact hprod
  let κ : Spec (.of (FractionRing A)) ⟶ (U₁ : Scheme.{u}) := IsOpenImmersion.lift U₁.ι _ hrange
  have hκ : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) :=
    IsOpenImmersion.lift_fac _ _ _
  let κ' : Spec (.of K') ⟶ (U₁ : Scheme.{u}) :=
    Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A) K')) ≫ κ
  have hκ'A : κ' ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap A K')) := by
    rw [Category.assoc, hκ, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have hR : (pullback q s).fromSpecStalk y ≫ e =
      Spec.map (CommRingCat.ofHom (algebraMap A D)) := by
    have h2 : CommRingCat.ofHom (algebraMap A D) =
        CommRingCat.ofHom (algebraMap A (Localization.AtPrime (e y).asIdeal)) ≫
          (Spec.stalkIso (.of A) (e y)).inv ≫ e.stalkMap y := by
      ext x
      exact hχ x
    have h3 := Spec.algebraMap_stalkIso_inv (R := .of A) (e y)
    rw [h2, ← Category.assoc, h3, Spec.map_comp, ← Spec.fromSpecStalk_eq,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hκ' : κ' ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap D K')) ≫
      (pullback q s).fromSpecStalk y ≫ pullback.fst q s := by
    change _ = _ ≫ (pullback q s).fromSpecStalk y ≫ e
    rw [hκ'A, hR, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [← IsScalarTower.algebraMap_eq]
  -- `y` is a maximal point of `Y₁ = Spec A - U₁` in the geometric fibre
  have hmax : IsMaximalPointOf ((pullback.fst q s) ⁻¹' (U₁ : Set (Spec (.of A)))ᶜ) y := by
    have hmem : e y ∈ (U₁ : Set (Spec (.of A)))ᶜ := by
      rw [hU]
      change ¬ (∏ i, a i) ∉ (e y).asIdeal
      rw [not_not, show (e y).asIdeal = p from hy, hpdef, Ideal.mem_span_singleton]
      exact Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    refine ⟨hmem, fun z hz hzy ↦ hfib z ?_ hzy⟩
    have hle : (e z).asIdeal ≤ p := by
      rw [← show (e y).asIdeal = p from hy]
      exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hzy.map e.continuous)
    have hz' : (∏ i, a i) ∈ (e z).asIdeal := by
      have : e z ∈ (U₁ : Set (Spec (.of A)))ᶜ := hz
      rw [hU] at this
      exact not_not.mp this
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := (e z).isPrime)).mp hz'
    have hij : i = j := by
      by_contra hij
      exact hsep i hij (hle hi)
    subst hij
    refine PrimeSpectrum.ext ?_
    rw [show (e y).asIdeal = p from hy]
    exact le_antisymm hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi))
  -- the hypothesis at `y`
  obtain ⟨L, _, _, _, _, _, hLt, ⟨φL⟩⟩ := hV y hmax K' κ' hκ'
  -- `Spec L ≅ Spec K' ×_{U₁} V₁ ≅ Spec (K' ⊗_A Γ(V₁))`
  let i₁ : etaleSpec K' L ≅ (Scheme.Etale.pullback κ').obj (Scheme.Etale.mk V₁.hom) :=
    Yoneda.fullyFaithful.preimageIso (φL.symm ≪≫
      (sheafToPresheaf _ _).mapIso (Scheme.etalePullbackYonedaIso κ' (Scheme.Etale.mk V₁.hom)))
  have hP := IsPullback.of_isLimit (pullbackIsPullbackOfCompMono V₁.hom κ' U₁.ι)
  obtain ⟨e₁, -⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) (∏ i, a i) U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  have : IsAffine ((𝟭 Scheme.{u}).obj V₁.left) := this
  have hT := isPullback_specMap_tensorProduct_of_iso A K' Γ(V₁.left, ⊤)
    (κ' ≫ U₁.ι) (V₁.hom ≫ U₁.ι) (Iso.refl _) V₁.left.isoSpec
    (by rw [hκ'A, Iso.refl_hom, Category.id_comp])
    (eq_isoSpec_hom_comp_specMap (R := .of A) (V₁.hom ≫ U₁.ι))
  let i₂ := hP.isoIsPullback _ _ hT.flip
  have hi₂ : i₂.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K' (K' ⊗[A] Γ(V₁.left, ⊤)))) = pullback.snd V₁.hom κ' := by
    calc i₂.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap K' (K' ⊗[A] Γ(V₁.left, ⊤)))) =
        i₂.hom ≫ (Spec.map (CommRingCat.ofHom (S := K' ⊗[A] Γ(V₁.left, ⊤))
          Algebra.TensorProduct.includeLeftRingHom) ≫ (Iso.refl _).inv) := by
          rw [Iso.refl_inv, Category.comp_id]
          rfl
      _ = pullback.snd V₁.hom κ' := hP.isoIsPullback_hom_snd _ _ hT.flip
  let i₃ : Spec (.of L) ≅ Spec (.of (K' ⊗[A] Γ(V₁.left, ⊤))) :=
    (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso i₁ ≪≫ i₂
  have hi₃ : i₃.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K' (K' ⊗[A] Γ(V₁.left, ⊤)))) =
        Spec.map (CommRingCat.ofHom (algebraMap K' L)) := by
    rw [Iso.trans_hom, Category.assoc, hi₂]
    exact Over.w ((MorphismProperty.Over.forget _ _ _).map i₁.hom)
  obtain ⟨ε⟩ := nonempty_algEquiv_of_specMap_iso i₃ hi₃
  -- `K' ⊗_A Γ(V₁) ≅ K' ⊗_K (K ⊗_A Γ(V₁))`, and descent to `R`
  let Φ : L ≃ₐ[K'] K' ⊗[FractionRing A] (FractionRing A ⊗[A] Γ(V₁.left, ⊤)) :=
    ε.trans (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) K' K'
      Γ(V₁.left, ⊤)).symm
  have hT' : IsTameAlgebra R (K := FractionRing A) (FractionRing A ⊗[A] Γ(V₁.left, ⊤)) :=
    IsTameAlgebra.of_baseChange_of_isPurelyInseparable (R₁ := R₁) (D := D) (K₁ := K₁)
      (K' := K') hm Φ hLt
  exact isTamelyRamifiedAt_of_isTameAlgebra p R (FractionRing A)
    (FractionRing A ⊗[A] Γ(V₁.left, ⊤)) hT' Γ(V₁.left, ⊤) AlgEquiv.refl Q hQ

section Construction

-- As in `SGA.SGA1.ExposeXIII.TameRamificationIndEtale`: the module structure of the separable
-- closure is taken from its algebra structure.
attribute [-instance] IntermediateField.module'

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] {A : Type u} [CommRing A] [IsDomain A]
  [Algebra R₀ A] {Ω : Type u} [Field Ω] [Algebra (FractionRing R₀) Ω] [Algebra R₀ Ω]
  [IsScalarTower R₀ (FractionRing R₀) Ω] [Algebra.IsAlgebraic (FractionRing R₀) Ω]

omit [IsDomain A] in
/-- The comap of the maximal ideal under a local homomorphism is the maximal ideal. -/
lemma comap_maximalIdeal_of_isLocalHom {X Y : Type*} [CommRing X] [IsLocalRing X] [CommRing Y]
    [IsLocalRing Y] (f : X →+* Y) [IsLocalHom f] : (maximalIdeal Y).comap f = maximalIdeal X := by
  ext x
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_map_iff]

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the local ring of the geometric generic fibre. Let `R₀` be a domain with fraction
field `K₀`, `A` a domain over `R₀`, `P` a prime of `A` with `P ∩ R₀ = 0` and `A_P` a discrete
valuation ring, `Ω` an algebraic extension of `K₀` of characteristic exponent `r` and `Q` a prime
of `A ⊗_{R₀} Ω` over `P`. Then `A_P → (A ⊗_{R₀} Ω)_Q` factors as `A_P → R₁ → (A ⊗_{R₀} Ω)_Q`,
where `R₁` (a local ring of `A_P ⊗_{K₀} E`, `E` the separable closure of `K₀` in `Ω`) is a discrete
valuation ring with the uniformizer of `A_P` and a separable residue extension, and
`χ : R₁ → (A ⊗_{R₀} Ω)_Q` is local, injective and radicial (`Ω/E` is purely inseparable). -/
theorem exists_indEtale_radicial_localization_tensorProduct (P : Ideal A) [P.IsPrime]
    (hP : P.comap (algebraMap R₀ A) = ⊥) [IsDiscreteValuationRing (Localization.AtPrime P)]
    (r : ℕ) [ExpChar (FractionRing R₀) r] (Q : Ideal (A ⊗[R₀] Ω)) [Q.IsPrime]
    (hQ : P = Q.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R₀] Ω)) :
    ∃ (R₁ : Type u) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsDiscreteValuationRing R₁)
      (_ : Algebra (Localization.AtPrime P) R₁)
      (_ : IsLocalHom (algebraMap (Localization.AtPrime P) R₁)) (_ : ExpChar R₁ r),
      (maximalIdeal (Localization.AtPrime P)).map (algebraMap _ R₁) = maximalIdeal R₁ ∧
      Algebra.IsSeparable (ResidueField (Localization.AtPrime P)) (ResidueField R₁) ∧
      ∃ χ : R₁ →+* Localization.AtPrime Q, IsLocalHom χ ∧ Function.Injective χ ∧
        (∀ t, ∃ n : ℕ, t ^ r ^ n ∈ χ.range) ∧
        ∀ x : A, χ (algebraMap _ R₁ (algebraMap A (Localization.AtPrime P) x)) =
          algebraMap (A ⊗[R₀] Ω) (Localization.AtPrime Q) (x ⊗ₜ 1) := by
  classical
  let K₀ := FractionRing R₀
  let B := Localization.AtPrime P
  let T := A ⊗[R₀] Ω
  let D := Localization.AtPrime Q
  -- `K₀ ⊆ B = A_P`, as `P ∩ R₀ = 0`
  have hunit (y : nonZeroDivisors R₀) : IsUnit ((algebraMap A B).comp (algebraMap R₀ A) y) := by
    rw [RingHom.comp_apply, IsLocalization.AtPrime.isUnit_to_map_iff B P]
    intro hy
    have : (y : R₀) ∈ P.comap (algebraMap R₀ A) := hy
    rw [hP, Ideal.mem_bot] at this
    exact nonZeroDivisors.coe_ne_zero y this
  let φB : K₀ →+* B := IsLocalization.lift hunit
  let _ : Algebra K₀ B := φB.toAlgebra
  -- the maps into `D = T_Q`
  let θ : T →+* D := algebraMap T D
  let βB : B →+* D := Localization.localRingHom P Q Algebra.TensorProduct.includeLeftRingHom hQ
  have : IsLocalHom βB := Localization.isLocalHom_localRingHom _ _ _ hQ
  have hβA (x : A) : βB (algebraMap A B x) = θ (x ⊗ₜ 1) :=
    Localization.localRingHom_to_map _ _ _ hQ x
  let ωD : Ω →+* D := θ.comp Algebra.TensorProduct.includeRight.toRingHom
  let _ : Algebra K₀ D := (βB.comp φB).toAlgebra
  have hK₀ : (algebraMap K₀ D) = ωD.comp (algebraMap K₀ Ω) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors R₀) (RingHom.ext fun c ↦ ?_)
    change βB (φB (algebraMap R₀ K₀ c)) = θ ((1 : A) ⊗ₜ algebraMap K₀ Ω (algebraMap R₀ K₀ c))
    rw [IsLocalization.lift_eq, RingHom.comp_apply, hβA, ← IsScalarTower.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one (A := A), Algebra.algebraMap_eq_smul_one (A := Ω),
      TensorProduct.smul_tmul]
  -- `E`, the separable closure of `K₀` in `Ω`
  let E := separableClosure K₀ Ω
  have : IsPurelyInseparable E Ω := separableClosure.isPurelyInseparable K₀ Ω
  have : ExpChar E r := expChar_of_injective_algebraMap (algebraMap K₀ E).injective r
  have : ExpChar D r := expChar_of_injective_ringHom (algebraMap K₀ D).injective r
  let fB : B →ₐ[K₀] D := { βB with commutes' := fun _ ↦ rfl }
  let fE : E →ₐ[K₀] D :=
    { ωD.comp (algebraMap E Ω) with
      commutes' := fun c ↦ by
        change ωD (algebraMap E Ω (algebraMap K₀ E c)) = algebraMap K₀ D c
        rw [← IsScalarTower.algebraMap_apply, hK₀]
        rfl }
  let ψ : B ⊗[K₀] E →+* D := (Algebra.TensorProduct.lift fB fE fun _ _ ↦ .all _ _).toRingHom
  have hψB (b : B) : ψ (algebraMap B _ b) = βB b := by
    change Algebra.TensorProduct.lift fB fE _ (b ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hψE (e : E) : ψ ((1 : B) ⊗ₜ e) = θ ((1 : A) ⊗ₜ algebraMap E Ω e) := by
    change Algebra.TensorProduct.lift fB fE _ ((1 : B) ⊗ₜ e) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  -- `R₁ = (B ⊗_{K₀} E)_{Q₁}`, `Q₁ = ψ⁻¹ 𝔪_D`
  let Q₁ := (maximalIdeal D).comap ψ
  have hQ₁ : Q₁.comap (algebraMap B (B ⊗[K₀] E)) = maximalIdeal B := by
    rw [Ideal.comap_comap]
    have : ψ.comp (algebraMap B (B ⊗[K₀] E)) = βB := RingHom.ext hψB
    rw [this, comap_maximalIdeal_of_isLocalHom]
  let R₁ := Localization.AtPrime Q₁
  obtain ⟨_, _, hm⟩ := exists_isDiscreteValuationRing_localization_tensorProduct_of_isSeparable
    Q₁ hQ₁
  have := isLocalHom_algebraMap_localization_tensorProduct Q₁ hQ₁
  have := isSeparable_residueField_localization_tensorProduct (B := B) Q₁
  have : ExpChar R₁ r := expChar_of_injective_ringHom (algebraMap K₀ R₁).injective r
  -- `χ : R₁ → D`
  have hψu (w : Q₁.primeCompl) : IsUnit (ψ w) := by
    have := w.2
    rwa [Ideal.mem_primeCompl_iff, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff,
      not_not] at this
  let χ : R₁ →+* D := IsLocalization.lift hψu
  have hχψ (z : B ⊗[K₀] E) : χ (algebraMap _ R₁ z) = ψ z := IsLocalization.lift_eq hψu z
  have hχB (b : B) : χ (algebraMap B R₁ b) = βB b := by
    rw [IsScalarTower.algebraMap_apply B (B ⊗[K₀] E) R₁, hχψ, hψB]
  have hχloc : IsLocalHom χ := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨z, w, rfl⟩ := IsLocalization.exists_mk'_eq Q₁.primeCompl x
    rw [IsLocalization.lift_mk', IsUnit.mul_iff] at hx
    rw [IsLocalization.AtPrime.isUnit_mk'_iff R₁ Q₁, Ideal.mem_primeCompl_iff, Ideal.mem_comap,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact hx.1
  -- `βB` is injective: `T` is flat over the domain `A`
  have : Module.Flat R₀ Ω := Module.Flat.trans R₀ K₀ Ω
  have hβinj : Function.Injective βB := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨x, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hb
    obtain ⟨m, hm0⟩ := hb
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨1, ?_⟩
    change (1 : A) * x = 0
    rw [one_mul]
    by_contra hx
    have hreg : IsSMulRegular T x := Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hx)
    have : (m : T) = 0 := hreg (by
      change x • (m : T) = x • 0
      rw [smul_zero, Algebra.smul_def, mul_comm]
      exact hm0)
    exact m.2 (this ▸ Q.zero_mem)
  -- `χ` is injective: a uniformizer of `R₁` comes from `B`, and `βB` is injective
  have hχinj : Function.Injective χ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
    have hirr : Irreducible (algebraMap B R₁ ϖ) := by
      rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hm,
        (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
        Set.image_singleton]
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hirr
    rw [map_mul, map_pow, hχB] at hx
    have hv : IsUnit (χ v) := v.isUnit.map χ
    have : βB (ϖ ^ n) = 0 := by
      rw [map_pow]
      exact (hv.mul_right_eq_zero).mp hx
    exact pow_ne_zero n hϖ.ne_zero (hβinj (this.trans (map_zero βB).symm))
  -- `χ` is radicial
  have hpowT (x : T) : ∃ (n : ℕ) (z : B ⊗[K₀] E), θ x ^ r ^ n = ψ z := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero, pow_zero, pow_one]⟩
    | tmul a w =>
      obtain ⟨n, e, he⟩ := IsPurelyInseparable.pow_mem E r w
      refine ⟨n, (algebraMap A B a ^ r ^ n) ⊗ₜ e, ?_⟩
      have : ((algebraMap A B a ^ r ^ n) ⊗ₜ e : B ⊗[K₀] E) =
          algebraMap B _ (algebraMap A B a ^ r ^ n) * ((1 : B) ⊗ₜ e) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      calc θ (a ⊗ₜ w) ^ r ^ n =
          θ ((a ⊗ₜ[R₀] (1 : Ω)) ^ r ^ n * ((1 : A) ⊗ₜ (w ^ r ^ n))) := by
            rw [← map_pow]
            congr 1
            rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        _ = ψ ((algebraMap A B a ^ r ^ n) ⊗ₜ e) := by
            rw [this, map_mul, map_mul, hψB, hψE, map_pow, map_pow, hβA, he]
    | add x y hx hy =>
      obtain ⟨n, z, hz⟩ := hx
      obtain ⟨m, z', hz'⟩ := hy
      refine ⟨n + m, z ^ r ^ m + z' ^ r ^ n, ?_⟩
      rw [map_add, add_pow_expChar_pow, map_add, map_pow, map_pow, ← hz, ← hz', ← pow_mul,
        ← pow_mul, ← pow_add, ← pow_add, add_comm m n]
  have hrad (t : D) : ∃ n : ℕ, t ^ r ^ n ∈ χ.range := by
    obtain ⟨x, u, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl t
    obtain ⟨n, z, hz⟩ := hpowT x
    obtain ⟨m, w, hw⟩ := hpowT u
    have hu : IsUnit (θ u) := IsLocalization.map_units D u
    have hwu : IsUnit (ψ (w ^ r ^ n)) := by
      rw [map_pow, ← hw, ← pow_mul]
      exact hu.pow _
    have hwQ : w ^ r ^ n ∈ Q₁.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact hwu
    refine ⟨n + m, IsLocalization.mk' R₁ (z ^ r ^ m) ⟨_, hwQ⟩, ?_⟩
    have h1 : χ (IsLocalization.mk' R₁ (z ^ r ^ m) ⟨_, hwQ⟩) * ψ (w ^ r ^ n) =
        ψ (z ^ r ^ m) := by
      rw [← hχψ, ← hχψ, ← map_mul, IsLocalization.mk'_spec]
    have h2 : IsLocalization.mk' D x u ^ r ^ (n + m) * ψ (w ^ r ^ n) = ψ (z ^ r ^ m) := by
      rw [map_pow, map_pow, ← hz, ← hw, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm m n,
        ← mul_pow, IsLocalization.mk'_spec]
    exact hwu.mul_left_injective (h1.trans h2.symm)
  refine ⟨R₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hm, inferInstance, χ, hχloc, hχinj, hrad, fun x ↦ ?_⟩
  rw [hχB, hβA]

omit [IsDomain A] in
/-- Over a prime `P` of `A` with `P ∩ R₀ = 0` there is a prime `Q` of `A ⊗_{R₀} Ω` which is minimal
among the primes over `P` (the fibre is nonempty: `a ⊗ ω ↦ ā σ(ω) ∈ \overline{κ(P)}` for a
`K₀`-embedding `σ : Ω → \overline{κ(P)}`). -/
theorem exists_isPrime_comap_eq_minimal (P : Ideal A) [P.IsPrime]
    (hP : P.comap (algebraMap R₀ A) = ⊥) :
    ∃ Q : Ideal (A ⊗[R₀] Ω), Q.IsPrime ∧
      P = Q.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R₀] Ω) ∧
      ∀ Q' : Ideal (A ⊗[R₀] Ω), Q'.IsPrime →
        Q'.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R₀] Ω) = P →
        Q' ≤ Q → Q' = Q := by
  classical
  let K₀ := FractionRing R₀
  let B := Localization.AtPrime P
  have hunit (y : nonZeroDivisors R₀) : IsUnit ((algebraMap A B).comp (algebraMap R₀ A) y) := by
    rw [RingHom.comp_apply, IsLocalization.AtPrime.isUnit_to_map_iff B P]
    intro hy
    have : (y : R₀) ∈ P.comap (algebraMap R₀ A) := hy
    rw [hP, Ideal.mem_bot] at this
    exact nonZeroDivisors.coe_ne_zero y this
  let φB : K₀ →+* B := IsLocalization.lift hunit
  let C := AlgebraicClosure (ResidueField B)
  let ρ : B →+* C := (algebraMap (ResidueField B) C).comp (residue B)
  let _ : Algebra K₀ C := (ρ.comp φB).toAlgebra
  have : Module.IsTorsionFree K₀ C := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree K₀ Ω := DivisionSemiring.to_moduleIsTorsionFree
  let σ : Ω →ₐ[K₀] C := IsAlgClosed.lift (M := C) (R := K₀) (S := Ω)
  let hA : A →+* C := ρ.comp (algebraMap A B)
  let _ : Algebra R₀ C := (hA.comp (algebraMap R₀ A)).toAlgebra
  let fA : A →ₐ[R₀] C := { hA with commutes' := fun _ ↦ rfl }
  let fΩ : Ω →ₐ[R₀] C :=
    { σ.toRingHom with
      commutes' := fun c ↦ by
        change σ (algebraMap R₀ Ω c) = ρ (algebraMap A B (algebraMap R₀ A c))
        rw [IsScalarTower.algebraMap_apply R₀ K₀ Ω, σ.commutes]
        change ρ (φB (algebraMap R₀ K₀ c)) = _
        rw [IsLocalization.lift_eq]
        rfl }
  let χ : A ⊗[R₀] Ω →+* C := (Algebra.TensorProduct.lift fA fΩ fun _ _ ↦ .all _ _).toRingHom
  have hχ : P = (RingHom.ker χ).comap (Algebra.TensorProduct.includeLeftRingHom) := by
    ext x
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change x ∈ P ↔ (Algebra.TensorProduct.lift fA fΩ _) (x ⊗ₜ 1) = 0
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    change x ∈ P ↔ algebraMap (ResidueField B) C (residue B (algebraMap A B x)) = 0
    rw [map_eq_zero_iff _ (algebraMap (ResidueField B) C).injective, residue_eq_zero_iff,
      ← Ideal.mem_comap, ← Ideal.under_def, Localization.AtPrime.under_maximalIdeal]
  have : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  -- a minimal prime over `P (A ⊗_{R₀} Ω)` below `ker χ`
  let ι : A →+* A ⊗[R₀] Ω := Algebra.TensorProduct.includeLeftRingHom
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le (I := P.map ι) (J := RingHom.ker χ)
    (by rw [Ideal.map_le_iff_le_comap, ← hχ])
  have hQp : Q.IsPrime := hQ.1.1
  have hQP : P = Q.comap ι := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mp hQ.1.2) ?_
    rw [hχ]
    exact Ideal.comap_mono hQle
  refine ⟨Q, hQp, hQP, fun Q' hQ' hQ'P hle ↦ le_antisymm hle (hQ.2 ⟨hQ', ?_⟩ hle)⟩
  rw [Ideal.map_le_iff_le_comap, hQ'P]

/-- A reduced ring which is radicial over a domain (through an injective map) is a domain. -/
theorem isDomain_of_injective_of_pow_mem_range {R' D : Type*} [CommRing R'] [IsDomain R']
    [CommRing D] [IsReduced D] [Nontrivial D] (χ : R' →+* D) (hinj : Function.Injective χ)
    (r : ℕ) (hr : 0 < r) (hrad : ∀ t, ∃ n : ℕ, t ^ r ^ n ∈ χ.range) : IsDomain D := by
  have hcommon (x y : D) : ∃ (N : ℕ) (α β : R'), χ α = x ^ r ^ N ∧ χ β = y ^ r ^ N := by
    obtain ⟨n₁, α, hα⟩ := hrad x
    obtain ⟨n₂, β, hβ⟩ := hrad y
    refine ⟨n₁ + n₂, α ^ r ^ n₂, β ^ r ^ n₁, ?_, ?_⟩
    · rw [map_pow, hα, ← pow_mul, ← pow_add]
    · rw [map_pow, hβ, ← pow_mul, ← pow_add, add_comm n₂]
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy ↦ ?_⟩
  obtain ⟨N, α, β, hα, hβ⟩ := hcommon x y
  have hαβ : α * β = 0 := hinj (by
    rw [map_mul, hα, hβ, ← mul_pow, hxy, zero_pow (pow_ne_zero _ hr.ne'), map_zero])
  rcases mul_eq_zero.mp hαβ with h | h
  · left
    exact IsReduced.eq_zero x ⟨_, by rw [← hα, h, map_zero]⟩
  · right
    exact IsReduced.eq_zero y ⟨_, by rw [← hβ, h, map_zero]⟩

end Construction

end SGA.SGA1.ExposeXIII
