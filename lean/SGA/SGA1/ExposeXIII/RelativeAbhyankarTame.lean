/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarLocal

/-!
# SGA 1, Exposé XIII, 5.5: the tameness hypothesis over an algebraically closed field

The hypothesis of XIII.5.5 is that the étale covering `V₁` of `U₁` is tamely ramified on the
geometric fibres of `X₁` over the maximal points of `S` (XIII.2.1.1, `IsTamelyRamifiedSheafAt`:
at the maximal points `y` of `Y_s̄`, through the Galois closures of the factors of `V₁` over the
field of fractions of `𝒪_{X_s̄,y}`). The proof of the absolute lemma uses tameness in the form of
XIII.2.3 c) (`IsTamelyRamifiedAlong`: ramification indices and residue extensions at the primes
of the normalization of `A = 𝒪^{sh}_{X,x̄}` above the `(fᵢ)`). This file compares the two when the
base `S` is the spectrum of an algebraically closed field `k`: then `X₁` is its own geometric
fibre over `s̄ = Spec k`, the maximal points of `Y₁` are the primes `(fᵢ)` of `A`, and their local
rings are the discrete valuation rings `A_(fᵢ)`.

* `IsTameAlgebra.isTamelyRamifiedOver_integralClosure`: a finite étale algebra tamely ramified
  over a local ring `R` in the sense of XIII 2.0 (`IsTameAlgebra`) has tamely ramified primes in
  its normalization over `R` (factor by factor, `isTameExtension_iff_isTamelyRamifiedOver`).
* `isTamelyRamifiedAt_of_isTameAlgebra`: the passage from `R = A_p` to `A`.
* `nonempty_algEquiv_of_etaleSpec_iso`: étale `K`-algebras with isomorphic spectra over `K` are
  isomorphic.
* `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt`: the hypothesis of XIII.5.5 at the geometric
  point `s̄ = Spec k ≅ S` implies the tameness of `Γ(V₁)` along the `fᵢ`, `i ∈ I(x)`, in the
  sense of XIII.2.3 c), when the `fᵢ` are part of a regular system of parameters of `A`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Ring

/-- XIII 2.0: if a finite étale `K`-algebra `E` is tamely ramified over the discrete valuation
ring `R` with field of fractions `K`
(`IsTameAlgebra`, through the Galois closures of its factors), every prime of the normalization of
`R` in `E` over the maximal ideal of `R` is tamely ramified: its ramification index is prime to the
residue characteristic and its residue extension is separable. -/
theorem IsTameAlgebra.isTamelyRamifiedOver_integralClosure {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {E : Type*} [CommRing E] [Algebra K E]
    [Algebra.Etale K E] [Algebra R E] [IsScalarTower R K E] (h : IsTameAlgebra R (K := K) E) :
    IsTamelyRamifiedOver R (integralClosure R E) := by
  have : Module.Finite K E := Algebra.FormallyUnramified.finite_of_free K E
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  have : IsReduced E := Algebra.FormallyUnramified.isReduced_of_field K E
  let Φ := ((IsArtinianRing.equivPi E).restrictScalars R).mapIntegralClosure.trans
    (integralClosure.piAlgEquiv R (fun M : MaximalSpectrum E ↦ E ⧸ M.asIdeal))
  intro P _ hP
  obtain ⟨M, q, hq⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    ⟨P.comap Φ.symm.toAlgHom, Ideal.comap_isPrime _ _⟩
  have hPq : P = (q.asIdeal.comap (Pi.evalAlgHom R
      (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M)).comap Φ.toAlgHom := by
    have hq' : q.asIdeal.comap (Pi.evalAlgHom R
        (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M) =
        P.comap Φ.symm.toAlgHom :=
      congrArg PrimeSpectrum.asIdeal hq
    rw [hq']
    ext x
    simp
  have hb1 := Ideal.bijective_localAlgHom_evalAlgHom (A := R)
    (L := fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M q.asIdeal
  have hb2 := bijective_localAlgHom_algEquiv R Φ (q.asIdeal.comap (Pi.evalAlgHom R
    (fun M : MaximalSpectrum E ↦ integralClosure R (E ⧸ M.asIdeal)) M))
  have hqm : q.asIdeal.LiesOver (maximalIdeal R) := ⟨by
    rw [Ideal.over_def P (maximalIdeal R), hPq, Ideal.under_comap_algHom,
      Ideal.under_comap_algHom]⟩
  subst hPq
  refine (isTamelyRamifiedAt_comap_iff_of_bijective R _ _ hb2).mpr
    ((isTamelyRamifiedAt_comap_iff_of_bijective R _ _ hb1).mpr ?_)
  let := Ideal.Quotient.field M.asIdeal
  have : Module.Finite K (E ⧸ M.asIdeal) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ K M.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.FormallyUnramified K (E ⧸ M.asIdeal) := Algebra.FormallyUnramified.comp K E _
  have : Algebra.IsSeparable K (E ⧸ M.asIdeal) := Algebra.FormallyUnramified.isSeparable K _
  exact (isTameExtension_iff_isTamelyRamifiedOver R (E ⧸ M.asIdeal)).mp (h _ M.isMaximal)
    q.asIdeal hqm

/-- Tameness of the primes of a normalization descends from the local ring `R = A_p`: if `E` is
an `R`-algebra (so that the elements of `A - p` are units in `E`) and every prime of the
normalization of `R` in `E` over the maximal ideal is tamely ramified over `R`, every prime of the
normalization of `A` in `E` over `p` is tamely ramified over `A` (the first normalization is a
localization of the second, `IsLocalization.integralClosure`). -/
theorem isTamelyRamifiedAt_of_isTamelyRamifiedOver_localization {A : Type*} [CommRing A]
    (p : Ideal A) [p.IsPrime] (R : Type*) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalization.AtPrime R p] (E : Type*) [CommRing E] [Algebra A E] [Algebra R E]
    [IsScalarTower A R E] (h : IsTamelyRamifiedOver R (integralClosure R E))
    (Q : Ideal (integralClosure A E)) [Q.IsPrime] [Q.LiesOver p] : IsTamelyRamifiedAt A Q := by
  have : IsLocalization (Algebra.algebraMapSubmonoid E p.primeCompl) E := by
    refine IsLocalization.of_le_isUnit ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [IsScalarTower.algebraMap_apply A R E]
    exact (IsLocalization.map_units R (⟨a, ha⟩ : p.primeCompl)).map _
  let ι : integralClosure A E →+* integralClosure R E :=
    { toFun x := ⟨x.1, x.2.tower_top⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  let : Algebra (integralClosure A E) (integralClosure R E) := ι.toAlgebra
  have : IsScalarTower (integralClosure A E) (integralClosure R E) E :=
    ⟨fun x y z ↦ mul_assoc (x : E) (y : E) z⟩
  have : IsScalarTower A (integralClosure A E) (integralClosure R E) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (integralClosure A E) E := inferInstance
  have := IsLocalization.integralClosure (R := A) (S := E) (Rf := R) (Sf := E) p.primeCompl
  have : IsScalarTower A R (integralClosure R E) :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A R E a)
  have := IsLocalization.AtPrime.isPrime_map_of_liesOver (integralClosure A E) p
    (integralClosure R E) Q
  have := IsLocalization.AtPrime.liesOver_map_of_liesOver p R (integralClosure R E) Q
  exact (isTamelyRamifiedAt_map_iff_of_isLocalization A p R (integralClosure R E) Q).mp
    (h _ inferInstance)

/-- XIII.2.3 c) from XIII 2.0 at one prime: let `A` be a domain, `p` a prime such that `R = A_p`
is a discrete valuation ring, `K` the field of fractions, `B` an `A`-algebra and `E` a finite étale
`K`-algebra isomorphic to `Frac A ⊗_A B`. If `E` is tamely ramified over `R` (`IsTameAlgebra`),
every prime of the normalization of `A` in `Frac A ⊗_A B` over `p` is tamely ramified over `A`. -/
theorem isTamelyRamifiedAt_of_isTameAlgebra {A : Type*} [CommRing A] [IsDomain A]
    (p : Ideal A) [p.IsPrime] (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra A R] [IsLocalization.AtPrime R p] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (E : Type*) [CommRing E] [Algebra K E] [Algebra.Etale K E] [Algebra R E]
    [IsScalarTower R K E] [Algebra A E] [IsScalarTower A R E] (h : IsTameAlgebra R (K := K) E)
    (B : Type*) [CommRing B] [Algebra A B] (e : FractionRing A ⊗[A] B ≃ₐ[A] E)
    (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime] (hQ : Q.LiesOver p) :
    IsTamelyRamifiedAt A Q :=
  have h' := isTamelyRamifiedAt_of_isTamelyRamifiedOver_localization p R E
    (IsTameAlgebra.isTamelyRamifiedOver_integralClosure h)
  forall_isTamelyRamifiedAt_of_algEquiv A e.symm.mapIntegralClosure p (fun Q' _ _ ↦ h' Q') Q hQ

end Ring

section Scheme

open ExposeV

/-- Two algebras over a ring `K` whose spectra are isomorphic over `Spec K` are isomorphic. -/
theorem nonempty_algEquiv_of_specMap_iso {K L L' : Type u} [CommRing K] [CommRing L]
    [CommRing L'] [Algebra K L] [Algebra K L'] (i : Spec (.of L) ≅ Spec (.of L'))
    (hw : i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L')) =
      Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    Nonempty (L ≃ₐ[K] L') := by
  let φ : CommRingCat.of L' ⟶ CommRingCat.of L := Spec.preimage i.hom
  let ψ : CommRingCat.of L ⟶ CommRingCat.of L' := Spec.preimage i.inv
  have hφ : Spec.map φ = i.hom := Spec.map_preimage _
  have hψ : Spec.map ψ = i.inv := Spec.map_preimage _
  have h1 : φ ≫ ψ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hφ, hψ, i.inv_hom_id, Spec.map_id])
  have h2 : ψ ≫ φ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hφ, hψ, i.hom_inv_id, Spec.map_id])
  have h3 : CommRingCat.ofHom (algebraMap K L') ≫ φ = CommRingCat.ofHom (algebraMap K L) :=
    Spec.map_injective (by rw [Spec.map_comp, hφ, hw])
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom ψ.hom φ.hom ?_ ?_) fun x ↦ ?_⟩
  · rw [← CommRingCat.hom_comp, h1]
    rfl
  · rw [← CommRingCat.hom_comp, h2]
    rfl
  · have h4 : φ.hom (algebraMap K L' x) = algebraMap K L x := congr($(h3).hom x)
    change ψ.hom (algebraMap K L x) = _
    rw [← h4, ← CommRingCat.comp_apply, h1]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5, the hypothesis over an algebraically closed field. Let `A` be a regular local ring,
`aᵢ` (`i ∈ I`) part of a regular system of parameters, `U₁ = D(∏ aᵢ) ⊆ Spec A`,
`q : Spec A ⟶ S` a morphism to a scheme `S` isomorphic to `Spec k`, `k` algebraically closed, and
`V₁` an étale covering of `U₁` which is tamely ramified along `Y₁ = Spec A - U₁` at the geometric
point `s̄ : Spec k ≅ S` (XIII.2.1.1, `IsTamelyRamifiedSheafAt`). Then `Γ(V₁)` is tamely ramified
along `Σ div aᵢ` in the sense of XIII.2.3 c) (`IsTamelyRamifiedAlong`). The geometric fibre of
`Spec A` at `s̄` is `Spec A` itself, its maximal points on `Y₁` are the primes `p = (a_j)`, with
local rings the discrete valuation rings `A_p`, and the restriction of `V₁` to `Frac A` is
`Spec (Frac A ⊗_A Γ(V₁))`. -/
theorem isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt (A : Type u) [CommRing A]
    [IsRegularLocalRing A] {I : Type} [Fintype I] (a : I → A)
    (ha : IsPartOfRegularSystemOfParameters a) (U₁ : (Spec (.of A)).Opens)
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) {S : Scheme.{u}} (q : Spec (.of A) ⟶ S)
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ S) [IsIso s]
    (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt q (U₁ : Set (Spec (.of A)))ᶜ U₁
        ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) k s) :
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
  let P' : Spec (.of A) := ⟨p, hp⟩
  -- the geometric fibre `Z = Spec A ×_S Spec k`, isomorphic to `Spec A`
  let e : pullback q s ⟶ Spec (.of A) := pullback.fst q s
  let y : ↥(pullback q s) := inv e P'
  have hey : e y = P' := by
    change (inv e ≫ e) P' = P'
    rw [IsIso.inv_hom_id]
    rfl
  have he_inj : ∀ z, e z = P' → z = y := fun z hz ↦ by
    change z = inv e P'
    rw [← hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  -- its local ring at `y` is `A_p`
  let Ψ : (pullback q s).presheaf.stalk y ≅ CommRingCat.of (Localization.AtPrime p) :=
    asIso ((inv e).stalkMap P') ≪≫ Spec.stalkIso (.of A) P'
  let _ : Algebra A ((pullback q s).presheaf.stalk y) :=
    (Ψ.inv.hom.comp (algebraMap A (Localization.AtPrime p))).toAlgebra
  let ΨA : Localization.AtPrime p ≃ₐ[A] (pullback q s).presheaf.stalk y :=
    AlgEquiv.ofRingEquiv (f := Ψ.symm.commRingCatIsoToRingEquiv) fun _ ↦ rfl
  have _ : IsLocalization.AtPrime ((pullback q s).presheaf.stalk y) p :=
    IsLocalization.isLocalization_of_algEquiv p.primeCompl ΨA
  have _ : IsDomain ((pullback q s).presheaf.stalk y) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ p.primeCompl_le_nonZeroDivisors
  have _ : IsDiscreteValuationRing ((pullback q s).presheaf.stalk y) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing ΨA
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
    have h1 : Spec.map ((inv e).stalkMap P') ≫ (pullback q s).fromSpecStalk y ≫ e =
        (Spec (.of A)).fromSpecStalk P' := by
      rw [← Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
    have h2 : CommRingCat.ofHom (algebraMap A ((pullback q s).presheaf.stalk y)) =
        CommRingCat.ofHom (algebraMap A (Localization.AtPrime p)) ≫ Ψ.inv := rfl
    have h3 : CommRingCat.ofHom (algebraMap A (Localization.AtPrime p)) ≫
        (Spec.stalkIso (.of A) P').inv =
          (Scheme.ΓSpecIso (.of A)).inv ≫ (Spec (.of A)).presheaf.germ ⊤ P' trivial :=
      Spec.algebraMap_stalkIso_inv (R := .of A) P'
    rw [h2, Iso.trans_inv, asIso_inv, ← Category.assoc, h3, Spec.map_comp,
      ← Spec.fromSpecStalk_eq, ← h1, ← Category.assoc, ← Spec.map_comp,
      IsIso.hom_inv_id, Spec.map_id]
    exact (Category.id_comp _).symm
  have hκ' : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom
      (algebraMap ((pullback q s).presheaf.stalk y) (FractionRing A))) ≫
        (pullback q s).fromSpecStalk y ≫ pullback.fst q s := by
    change _ = _ ≫ (pullback q s).fromSpecStalk y ≫ e
    rw [hκ, hR, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  -- `y` is a maximal point of `Y₁ = Spec A - U₁` in the geometric fibre
  have hmax : IsMaximalPointOf ((pullback.fst q s) ⁻¹' (U₁ : Set (Spec (.of A)))ᶜ) y := by
    have hmem : P' ∈ (U₁ : Set (Spec (.of A)))ᶜ := by
      rw [hU]
      change ¬ (∏ i, a i) ∉ p
      rw [not_not, hpdef, Ideal.mem_span_singleton]
      exact Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    refine ⟨show e y ∈ _ by rw [hey]; exact hmem, fun z hz hzy ↦ he_inj z ?_⟩
    have hle : (e z).asIdeal ≤ p := by
      have := hzy.map e.continuous
      rw [hey] at this
      exact (PrimeSpectrum.le_iff_specializes _ _).mpr this
    have hz' : (∏ i, a i) ∈ (e z).asIdeal := by
      have : e z ∈ (U₁ : Set (Spec (.of A)))ᶜ := hz
      rw [hU] at this
      exact not_not.mp this
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := (e z).isPrime)).mp hz'
    have hij : i = j := by
      by_contra hij
      exact ha.notMem_span_singleton hij (hle hi)
    subst hij
    exact PrimeSpectrum.ext (le_antisymm hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)))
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

end Scheme

end SGA.SGA1.ExposeXIII
