/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarTame

/-!
# SGA 1, Exposé XIII, 5.5: the tameness hypothesis through a point of a geometric fibre

The hypothesis of XIII.5.5 is that the étale covering `V₁` of `U₁ ⊆ X₁ = Spec A` is tamely
ramified on the geometric fibres of `X₁` over the maximal points of `S` (XIII.2.1.1,
`IsTamelyRamifiedSheafAt`). `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt`
(`SGA.SGA1.ExposeXIII.RelativeAbhyankarTame`) turns it into the tameness of `Γ(V₁)` along the
`(aᵢ)` (XIII.2.3 c), `IsTamelyRamifiedAlong`) when the geometric fibre `Z = X₁ ×_S s̄` is `X₁`
itself (`s̄ : Spec k ≅ S`, `k` algebraically closed). This file does the same for any geometric
point `s̄` of `S`, given, for each `j`, a point `y` of `Z` over the prime `(a_j)` of `A` at which
`Z ⟶ X₁` is a local isomorphism on local rings (`𝒪_{X₁,(a_j)} ≅ 𝒪_{Z,y}`) and which has no
strict generization in its fibre. Then `y` is a maximal point of the inverse image of `Y₁`, its
local ring is the discrete valuation ring `A_(a_j)`, and the hypothesis at `y` is the tameness of
`Frac A ⊗_A Γ(V₁)` over `A_(a_j)`.

* `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIso_stalkMap`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open ExposeV

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the hypothesis at an arbitrary geometric point of the base. Let `A` be a regular
local ring, `aᵢ` (`i ∈ I`) part of a regular system of parameters, `U₁ = D(∏ aᵢ) ⊆ Spec A`,
`q : Spec A ⟶ S` a morphism, `s̄ : Spec Ω ⟶ S` a geometric point and `V₁` an étale covering of
`U₁` which is tamely ramified along `Y₁ = Spec A - U₁` at `s̄` (XIII.2.1.1,
`IsTamelyRamifiedSheafAt`). Suppose that for every `j` there is a point `y` of the geometric fibre
`Z = Spec A ×_S Spec Ω` over the prime `(a_j)` such that `Z ⟶ Spec A` induces an isomorphism
of local rings at `y` and no other point of the fibre of `Z` over `(a_j)` specializes to `y`. Then
`Γ(V₁)` is tamely ramified along `Σ div aᵢ` in the sense of XIII.2.3 c)
(`IsTamelyRamifiedAlong`). -/
theorem isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt_of_isIso_stalkMap (A : Type u)
    [CommRing A] [IsRegularLocalRing A] {I : Type} [Fintype I] (a : I → A)
    (ha : IsPartOfRegularSystemOfParameters a) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) {S : Scheme.{u}} (q : Spec (.of A) ⟶ S)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) Ω s)
    (hy : ∀ j, ∃ y : ↥(pullback q s), IsIso ((pullback.fst q s).stalkMap y) ∧
      (pullback.fst q s y).asIdeal = Ideal.span {a j} ∧
      ∀ z, pullback.fst q s z = pullback.fst q s y → z ⤳ y → z = y) :
    letI : Algebra A Γ(V₁.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
    IsTamelyRamifiedAlong a Γ(V₁.left, ⊤) := by
  classical
  let _ : Algebra A Γ(V₁.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop).hom.toAlgebra
  have : Etale V₁.hom := V₁.prop.2
  have : IsFinite V₁.hom := V₁.prop.1
  intro j Q _ hQ
  obtain ⟨hp, _⟩ := ha.isDiscreteValuationRing_localization j
  set p := Ideal.span {a j} with hpdef
  obtain ⟨y, _, hyp, hfib⟩ := hy j
  let e : pullback q s ⟶ Spec (.of A) := pullback.fst q s
  -- the local ring of the geometric fibre at `y` is `A_p`
  let Ψ : (pullback q s).presheaf.stalk y ≅ CommRingCat.of (Localization.AtPrime (e y).asIdeal) :=
    (asIso (e.stalkMap y)).symm ≪≫ Spec.stalkIso (.of A) (e y)
  let _ : Algebra A ((pullback q s).presheaf.stalk y) :=
    (Ψ.inv.hom.comp (algebraMap A (Localization.AtPrime (e y).asIdeal))).toAlgebra
  let ΨA : Localization.AtPrime (e y).asIdeal ≃ₐ[A] (pullback q s).presheaf.stalk y :=
    AlgEquiv.ofRingEquiv (f := Ψ.symm.commRingCatIsoToRingEquiv) fun _ ↦ rfl
  have hloc : IsLocalization.AtPrime ((pullback q s).presheaf.stalk y) (e y).asIdeal :=
    IsLocalization.isLocalization_of_algEquiv _ ΨA
  have hcompl : (e y).asIdeal.primeCompl = p.primeCompl := by
    ext x
    change x ∉ (e y).asIdeal ↔ x ∉ p
    rw [show (e y).asIdeal = p from hyp]
  have _ : IsLocalization.AtPrime ((pullback q s).presheaf.stalk y) p := by
    unfold IsLocalization.AtPrime
    rw [← hcompl]
    exact hloc
  have _ : IsDomain ((pullback q s).presheaf.stalk y) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ p.primeCompl_le_nonZeroDivisors
  have _ : IsDiscreteValuationRing ((pullback q s).presheaf.stalk y) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        ((pullback q s).presheaf.stalk y))
  -- the field of fractions `K = Frac A`
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra ((pullback q s).presheaf.stalk y) (FractionRing A) :=
    (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A ((pullback q s).presheaf.stalk y) (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing ((pullback q s).presheaf.stalk y) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  -- the morphism `κ : Spec K ⟶ U₁`
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) ⊆
      Set.range U₁.ι := by
    rw [Scheme.Opens.range_ι, hU]
    rintro _ ⟨x, rfl⟩
    rw [Spec.map_apply]
    change (∏ i, a i) ∉ Ideal.comap (algebraMap A (FractionRing A)) x.asIdeal
    rw [Ideal.mem_comap, Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot,
      map_eq_zero_iff _ (IsFractionRing.injective A _)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha.ne_zero i
  let κ : Spec (.of (FractionRing A)) ⟶ (U₁ : Scheme.{u}) := IsOpenImmersion.lift U₁.ι _ hrange
  have hκ : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) :=
    IsOpenImmersion.lift_fac _ _ _
  have hR : (pullback q s).fromSpecStalk y ≫ e =
      Spec.map (CommRingCat.ofHom (algebraMap A ((pullback q s).presheaf.stalk y))) := by
    have h2 : CommRingCat.ofHom (algebraMap A ((pullback q s).presheaf.stalk y)) =
        CommRingCat.ofHom (algebraMap A (Localization.AtPrime (e y).asIdeal)) ≫ Ψ.inv := rfl
    have h3 := Spec.algebraMap_stalkIso_inv (R := .of A) (e y)
    rw [h2, Iso.trans_inv, Iso.symm_inv, asIso_hom, ← Category.assoc, h3, Spec.map_comp,
      ← Spec.fromSpecStalk_eq, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hκ' : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom
      (algebraMap ((pullback q s).presheaf.stalk y) (FractionRing A))) ≫
        (pullback q s).fromSpecStalk y ≫ pullback.fst q s := by
    change _ = _ ≫ (pullback q s).fromSpecStalk y ≫ e
    rw [hκ, hR, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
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
  obtain ⟨L, _, _, _, _, _, hLt, ⟨φL⟩⟩ := hV y hmax (FractionRing A) κ hκ'
  -- `Spec L ≅ Spec K ×_{U₁} V₁ ≅ Spec (K ⊗_A Γ(V₁))`
  let i₁ : etaleSpec (FractionRing A) L ≅ (Scheme.Etale.pullback κ).obj (Scheme.Etale.mk V₁.hom) :=
    Yoneda.fullyFaithful.preimageIso (φL.symm ≪≫
      (sheafToPresheaf _ _).mapIso (Scheme.etalePullbackYonedaIso κ (Scheme.Etale.mk V₁.hom)))
  have hP := IsPullback.of_isLimit (pullbackIsPullbackOfCompMono V₁.hom κ U₁.ι)
  obtain ⟨e₁, -⟩ := exists_iso_spec_away_of_eq_basicOpen (R := .of A) (∏ i, a i) U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  have : IsAffine ((𝟭 Scheme.{u}).obj V₁.left) := this
  have hT := isPullback_specMap_tensorProduct_of_iso A (FractionRing A) Γ(V₁.left, ⊤)
    (κ ≫ U₁.ι) (V₁.hom ≫ U₁.ι) (Iso.refl _) V₁.left.isoSpec
    (by rw [hκ, Iso.refl_hom, Category.id_comp])
    (eq_isoSpec_hom_comp_specMap (R := .of A) (V₁.hom ≫ U₁.ι))
  let i₂ := hP.isoIsPullback _ _ hT.flip
  have hi₂ : i₂.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (FractionRing A) (FractionRing A ⊗[A] Γ(V₁.left, ⊤)))) =
        pullback.snd V₁.hom κ := by
    calc i₂.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap (FractionRing A) (FractionRing A ⊗[A] Γ(V₁.left, ⊤)))) =
        i₂.hom ≫ (Spec.map (CommRingCat.ofHom (S := FractionRing A ⊗[A] Γ(V₁.left, ⊤))
          Algebra.TensorProduct.includeLeftRingHom) ≫ (Iso.refl _).inv) := by
          rw [Iso.refl_inv, Category.comp_id]
          rfl
      _ = pullback.snd V₁.hom κ := hP.isoIsPullback_hom_snd _ _ hT.flip
  let i₃ : Spec (.of L) ≅ Spec (.of (FractionRing A ⊗[A] Γ(V₁.left, ⊤))) :=
    (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso i₁ ≪≫ i₂
  have hi₃ : i₃.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (FractionRing A) (FractionRing A ⊗[A] Γ(V₁.left, ⊤)))) =
        Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A) L)) := by
    rw [Iso.trans_hom, Category.assoc, hi₂]
    exact Over.w ((MorphismProperty.Over.forget _ _ _).map i₁.hom)
  obtain ⟨ε⟩ := nonempty_algEquiv_of_specMap_iso i₃ hi₃
  -- conclusion
  let _ : Algebra A L := ((algebraMap (FractionRing A) L).comp
    (algebraMap A (FractionRing A))).toAlgebra
  have _ : IsScalarTower A (FractionRing A) L := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A ((pullback q s).presheaf.stalk y) L := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply ((pullback q s).presheaf.stalk y) (FractionRing A) L,
      ← IsScalarTower.algebraMap_apply A ((pullback q s).presheaf.stalk y) (FractionRing A)]
    rfl
  exact isTamelyRamifiedAt_of_isTameAlgebra p ((pullback q s).presheaf.stalk y) (FractionRing A) L
    hLt Γ(V₁.left, ⊤) (ε.symm.restrictScalars A) Q hQ

end SGA.SGA1.ExposeXIII
