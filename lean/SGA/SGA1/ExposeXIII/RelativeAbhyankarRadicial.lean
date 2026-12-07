/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarFibre
import SGA.SGA1.ExposeXIII.TameRamificationRadicial

/-!
# SGA 1, Exposé XIII, 5.5: the tameness hypothesis through a radicial point of a geometric fibre

The hypothesis of XIII.5.5 is that the étale covering `V₁` of `U₁ ⊆ X₁ = Spec A` is tamely
ramified on the geometric fibres of `X₁` over the maximal points of `S` (XIII.2.1.1,
`IsTamelyRamifiedSheafAt`). `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIso_stalkMap`
(`SGA.SGA1.ExposeXIII.RelativeAbhyankarFibre`) turns it into the tameness of `Γ(V₁)` along the
`(aᵢ)` (XIII.2.3 c), `IsTamelyRamifiedAlong`) when, over each prime `(a_j)`, the geometric fibre
`Z = X₁ ×_S s̄` has a point `y` with `𝒪_{Z,y} ≅ A_(a_j)`. Over an imperfect base field this fails:
the local ring of `Z` at the generic point of the component of `div a_j` is a purely inseparable
thickening `R'` of `A_(a_j)`. This file allows any point `y` over `(a_j)`, with no strict
generization in its fibre, whose local ring `R'` is a domain, flat (injective) and radicial over
`A_(a_j)`: every element of `R'` has a `q^n`-th power coming from `A_(a_j)`, `q` the
characteristic exponent. Then `Frac R'` is purely inseparable over `Frac A`, and the hypothesis at
`y` descends to `A_(a_j)` by `IsTameAlgebra.of_algEquiv_tensorProduct_of_isPurelyInseparable`.

* `etale_and_finite_fractionRing_tensorProduct`: `Frac A ⊗_A Γ(V₁)` is finite étale over
  `Frac A`.
* `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_radicial`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open ExposeV

set_option backward.isDefEq.respectTransparency false in
/-- For a domain `A`, `U₁ = D(g) ⊆ Spec A` (`g ≠ 0`) and an étale covering `V₁` of `U₁`, the
algebra `Frac A ⊗_A Γ(V₁)` is finite étale over `Frac A`. -/
theorem etale_and_finite_fractionRing_tensorProduct (A : Type u) [CommRing A] [IsDomain A] (g : A)
    (hg : g ≠ 0) (U₁ : (Spec (.of A)).Opens) (hU : U₁ = PrimeSpectrum.basicOpen g)
    (V₁ : FEt (U₁ : Scheme.{u})) :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] Γ(V₁.left, ⊤)) ∧
      Module.Finite (FractionRing A) (FractionRing A ⊗[A] Γ(V₁.left, ⊤)) := by
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  obtain ⟨e₁, he₁⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) g U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  let ψ : CommRingCat.of A ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop
  let ψ₀ : CommRingCat.of (Localization.Away g) ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away g))).inv ≫ (V₁.hom ≫ e₁.hom).appTop
  let _ : Algebra A Γ(V₁.left, ⊤) := ψ.hom.toAlgebra
  let _ : Algebra (Localization.Away g) Γ(V₁.left, ⊤) := ψ₀.hom.toAlgebra
  have hψ : CommRingCat.ofHom (algebraMap A (Localization.Away g)) ≫ ψ₀ = ψ := by
    simp only [ψ, ψ₀]
    rw [← he₁, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc]
  have : IsScalarTower A (Localization.Away g) Γ(V₁.left, ⊤) :=
    .of_algebraMap_eq fun x ↦ congr($(hψ.symm).hom x)
  obtain ⟨h₁, h₂⟩ := finite_and_etale_ΓSpecIso_inv_comp_appTop (V₁.hom ≫ e₁.hom)
  have : Module.Finite (Localization.Away g) Γ(V₁.left, ⊤) := RingHom.finite_algebraMap.mp h₁
  have : Algebra.Etale (Localization.Away g) Γ(V₁.left, ⊤) := RingHom.etale_algebraMap.mp h₂
  have hπK : IsUnit (algebraMap A (FractionRing A) g) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr hg)
  let _ : Algebra (Localization.Away g) (FractionRing A) :=
    (IsLocalization.Away.lift _ hπK).toAlgebra
  have : IsScalarTower A (Localization.Away g) (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq _ hπK x).symm
  let eE : FractionRing A ⊗[Localization.Away g] Γ(V₁.left, ⊤) ≃ₐ[FractionRing A]
      FractionRing A ⊗[A] Γ(V₁.left, ⊤) :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers g)
      (Localization.Away g) (FractionRing A) Γ(V₁.left, ⊤)).toRingEquiv) fun _ ↦ rfl
  exact ⟨Algebra.Etale.of_equiv eE, Module.Finite.equiv eE.toLinearEquiv⟩

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the hypothesis at a radicial point of a geometric fibre. Let `A` be a regular local
ring of characteristic exponent `r`, `aᵢ` (`i ∈ I`) part of a regular system of parameters,
`U₁ = D(∏ aᵢ) ⊆ Spec A`, `q : Spec A ⟶ S` a morphism, `s̄ : Spec Ω ⟶ S` a geometric point and `V₁`
an étale covering of `U₁` which is tamely ramified along `Y₁ = Spec A - U₁` at `s̄` (XIII.2.1.1,
`IsTamelyRamifiedSheafAt`). Suppose that for every `j` there is a point `y` of the geometric fibre
`Z = Spec A ×_S Spec Ω` over the prime `(a_j)` such that no other point of the fibre of `Z` over
`(a_j)` specializes to `y`, `𝒪_{Z,y}` is a domain, and `𝒪_{X₁,(a_j)} → 𝒪_{Z,y}` is injective and
radicial (every element of `𝒪_{Z,y}` has an `r^n`-th power in the image). Then `Γ(V₁)` is tamely
ramified along `Σ div aᵢ` in the sense of XIII.2.3 c) (`IsTamelyRamifiedAlong`). -/
theorem isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_radicial (A : Type u)
    [CommRing A] [IsRegularLocalRing A] {I : Type} [Fintype I] (a : I → A)
    (ha : IsPartOfRegularSystemOfParameters a) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) {S : Scheme.{u}} (q : Spec (.of A) ⟶ S)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω s)
    (r : ℕ) [ExpChar A r]
    (hy : ∀ j, ∃ y : ↥(pullback q s), (pullback.fst q s y).asIdeal = Ideal.span {a j} ∧
      (∀ z, pullback.fst q s z = pullback.fst q s y → z ⤳ y → z = y) ∧
      IsDomain ((pullback q s).presheaf.stalk y) ∧
      Function.Injective ((pullback.fst q s).stalkMap y) ∧
      ∀ t : (pullback q s).presheaf.stalk y, ∃ n : ℕ,
        t ^ r ^ n ∈ ((pullback.fst q s).stalkMap y).hom.range) :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong a Γ(V₁.left, ⊤) := by
  classical
  let _ : Algebra A Γ(V₁.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
  have : Etale V₁.hom := V₁.prop.2
  have : IsFinite V₁.hom := V₁.prop.1
  have hprod : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha.ne_zero i
  obtain ⟨hEt, hFin⟩ := etale_and_finite_fractionRing_tensorProduct A _ hprod U₁ hU V₁
  intro j Q _ hQ
  obtain ⟨hp, _⟩ := ha.isDiscreteValuationRing_localization j
  set p := Ideal.span {a j} with hpdef
  obtain ⟨y, hyp, hfib, hdom, hinj, hrad⟩ := hy j
  let e : pullback q s ⟶ Spec (.of A) := pullback.fst q s
  let D := (pullback q s).presheaf.stalk y
  -- `R = A_p`, a discrete valuation ring
  let R := Localization.AtPrime (e y).asIdeal
  have hcompl : (e y).asIdeal.primeCompl = p.primeCompl := by
    ext x
    change x ∉ (e y).asIdeal ↔ x ∉ p
    rw [show (e y).asIdeal = p from hyp]
  have _ : IsLocalization.AtPrime R p := by
    unfold IsLocalization.AtPrime
    rw [← hcompl]
    infer_instance
  have _ : IsDiscreteValuationRing R :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R)
  -- `χ : R → D`, injective, local and radicial
  let χ : CommRingCat.of R ⟶ D := (Spec.stalkIso (.of A) (e y)).inv ≫ e.stalkMap y
  let _ : Algebra R D := χ.hom.toAlgebra
  let _ : Algebra A D := (χ.hom.comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R D := .of_algebraMap_eq fun _ ↦ rfl
  have hinv : Function.Injective (Spec.stalkIso (.of A) (e y)).inv.hom :=
    (Spec.stalkIso (.of A) (e y)).commRingCatIsoToRingEquiv.symm.injective
  have hχinj : Function.Injective (algebraMap R D) := hinj.comp hinv
  have : IsLocalHom (algebraMap R D) := by
    have : IsLocalHom (Spec.stalkIso (.of A) (e y)).inv.hom := isLocalHom_of_isIso _
    change IsLocalHom ((e.stalkMap y).hom.comp (Spec.stalkIso (.of A) (e y)).inv.hom)
    infer_instance
  have hχrad (t : D) : ∃ n : ℕ, t ^ r ^ n ∈ (algebraMap R D).range := by
    obtain ⟨n, z, hz⟩ := hrad t
    refine ⟨n, (Spec.stalkIso (.of A) (e y)).hom z, ?_⟩
    change ((Spec.stalkIso (.of A) (e y)).inv ≫ e.stalkMap y)
      ((Spec.stalkIso (.of A) (e y)).hom z) = _
    rw [CommRingCat.comp_apply, Iso.hom_inv_id_apply]
    exact hz
  have : ExpChar R r :=
    expChar_of_injective_algebraMap (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors) r
  have : Algebra.IsIntegral R D := ⟨fun t ↦ by
    obtain ⟨n, c, hc⟩ := hχrad t
    refine ⟨Polynomial.X ^ r ^ n - Polynomial.C c,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (expChar_pos R r).ne'), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hc, sub_self]⟩
  -- the fields of fractions `K = Frac A` and `K' = Frac D`, purely inseparable over `K`
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra R (FractionRing A) := (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A R (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing R (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  let K' := FractionRing D
  have hg : Function.Injective (algebraMap R K') := by
    rw [IsScalarTower.algebraMap_eq R D K']
    exact (IsFractionRing.injective D K').comp hχinj
  let _ : Algebra (FractionRing A) K' := (IsFractionRing.lift hg).toAlgebra
  have : IsScalarTower R (FractionRing A) K' :=
    .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hg x).symm
  have : IsScalarTower A (FractionRing A) K' := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A R (FractionRing A), ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A D K', IsScalarTower.algebraMap_apply R D K']
    rfl
  have : ExpChar (FractionRing A) r :=
    expChar_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A)) r
  have : IsPurelyInseparable (FractionRing A) K' := by
    rw [isPurelyInseparable_iff_pow_mem (FractionRing A) r]
    intro x
    obtain ⟨d₁, d₂, hd₂, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    obtain ⟨n₁, c₁, hc₁⟩ := hχrad d₁
    obtain ⟨n₂, c₂, hc₂⟩ := hχrad d₂
    have h₁ : d₁ ^ r ^ (n₁ + n₂) = algebraMap R D (c₁ ^ r ^ n₂) := by
      rw [map_pow, hc₁, ← pow_mul, ← pow_add]
    have h₂ : d₂ ^ r ^ (n₁ + n₂) = algebraMap R D (c₂ ^ r ^ n₁) := by
      rw [map_pow, hc₂, ← pow_mul, ← pow_add, add_comm]
    refine ⟨n₁ + n₂, algebraMap R (FractionRing A) (c₁ ^ r ^ n₂) /
      algebraMap R (FractionRing A) (c₂ ^ r ^ n₁), ?_⟩
    rw [map_div₀, div_pow, ← map_pow, ← map_pow, h₁, h₂, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply R D K',
      ← IsScalarTower.algebraMap_apply R D K']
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
        CommRingCat.ofHom (algebraMap A R) ≫ (Spec.stalkIso (.of A) (e y)).inv ≫
          e.stalkMap y := rfl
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
      rw [not_not, show (e y).asIdeal = p from hyp, hpdef, Ideal.mem_span_singleton]
      exact Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    refine ⟨hmem, fun z hz hzy ↦ hfib z ?_ hzy⟩
    have hle : (e z).asIdeal ≤ p := by
      rw [← show (e y).asIdeal = p from hyp]
      exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hzy.map e.continuous)
    have hz' : (∏ i, a i) ∈ (e z).asIdeal := by
      have : e z ∈ (U₁ : Set (Spec (.of A)))ᶜ := hz
      rw [hU] at this
      exact not_not.mp this
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := (e z).isPrime)).mp hz'
    have hij : i = j := by
      by_contra hij
      exact ha.notMem_span_singleton hij (hle hi)
    subst hij
    refine PrimeSpectrum.ext ?_
    rw [show (e y).asIdeal = p from hyp]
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
    IsTameAlgebra.of_algEquiv_tensorProduct_of_isPurelyInseparable (R' := D) (K' := K') Φ hLt
  exact isTamelyRamifiedAt_of_isTameAlgebra p R (FractionRing A)
    (FractionRing A ⊗[A] Γ(V₁.left, ⊤)) hT' Γ(V₁.left, ⊤) AlgEquiv.refl Q hQ

end SGA.SGA1.ExposeXIII
