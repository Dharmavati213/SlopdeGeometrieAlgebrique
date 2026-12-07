/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalPointCount
import SGA.SGA1.ExposeXII.RiemannHigherInduction
import SGA.SGA1.ExposeXII.RiemannHigherUnibranch
import SGA.SGA1.ExposeXII.RiemannExtension
import SGA.SGA1.ExposeXII.RiemannCurvesExistence
import SGA.SGA1.ExposeXII.RiemannReductionUniverse
import SGA.SGA1.ExposeXII.LocalTopologySLSC

/-!
# SGA 1, Exposé XII, 5.1 and 5.2: the Riemann existence theorem, for every scheme

* `isEquivalence_pointsFunctor_of_normal`: XII.5.1 for `X = Spec A`, `A` a normal domain of finite type over
  `ℂ`;
* `riemannExistenceStatement : RiemannExistenceStatement`: XII.5.1 for every affine `X` of finite type over `ℂ`;
* `schemeRiemannExistenceStatement : SchemeRiemannExistenceStatement`: XII.5.1 for every `X` locally of finite type
  over `ℂ`;
* `schemeFundamentalGroupComparisonStatement`, `fundamentalGroupComparisonStatement`: XII.5.2.

Proof for `A` normal. A connected finite covering `E` of `X(ℂ)` is algebraic over a dense open `D(h)`
(`genericRiemannExistenceStatement`), given there by a finite étale `A_h`-algebra `C'`. Let `C` be the integral closure
of `A` in `C'`. Normal varieties are locally irreducible (`topologicallyUnibranchStatement`), so the identification of
`E` with `C(ℂ)` over `D(h)` extends to a continuous injective map `E → C(ℂ)`. So `C` has `n` points over every
`x`, where `n` is its degree, and `C` is étale over `A` (`Points.etale_of_card`). Hence `E = C(ℂ)`.

This is not SGA's proof, which uses resolution of singularities, the extension of coherent analytic sheaves
across codimension `2`, and GAGA. The reduction to normal `X` (normalization and descent) is SGA's.
-/

noncomputable section

open CategoryTheory Topology Set Opposite CommAlgCat TopCat.FiniteCovering Module

namespace SGA.SGA1.ExposeXII

namespace RiemannExtension

open RiemannHigher

attribute [local instance] FractionRing.liftAlgebra

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra ℂ A]
  [Algebra.FiniteType ℂ A]

/-- Points of a normal domain have small neighbourhoods with connected traces on `D(h)`. -/
lemma hasPreconnectedTraces_of_normal {h : A} (hh : h ≠ 0) (x : Points ℂ A) :
    HasPreconnectedTraces {φ : Points ℂ A | φ h ≠ 0} x := fun W hW ↦ by
  obtain ⟨V, hV, hxV, hVW, hVc⟩ := topologicallyUnibranchStatement A h hh x W hW
  exact ⟨V, hV, hxV, hVW, hVc⟩

/-- **XII.5.1 for a normal domain, one connected covering**: a connected finite covering which is algebraic
over a dense open subset is algebraic. -/
theorem mem_essImage_of_isGenericallyAlgebraic
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ A))) [ConnectedSpace E.obj.left]
    (hE : IsGenericallyAlgebraic E) : (pointsFunctor ℂ A).essImage E := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  obtain ⟨h, hhm, T, ⟨i⟩⟩ := hE
  have hh : h ≠ 0 := nonZeroDivisors.ne_zero hhm
  set Ah := Localization.Away h
  have : IsDomain Ah := isDomain_away hh
  have : IsIntegrallyClosed Ah := isIntegrallyClosed_of_isLocalization Ah (Submonoid.powers h)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
  -- the finite étale `A_h`-algebra `C'` with `C'(ℂ) ≅ E|_{D(h)}`
  set C' := T.unop.obj
  let : Algebra ℂ C' := algebraOfFiniteEtale ℂ Ah T.unop
  have : IsScalarTower ℂ Ah C' := isScalarTower_of_finiteEtale ℂ Ah T.unop
  let : Algebra A C' := ((algebraMap Ah C').comp (algebraMap A Ah)).toAlgebra
  have : IsScalarTower A Ah C' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℂ A C' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ Ah C', IsScalarTower.algebraMap_apply ℂ A Ah]
    rfl
  set Ω : Set (Points ℂ A) := {φ | φ h ≠ 0} with hΩdef
  have hΩ : IsOpen Ω := isOpen_compl_singleton.preimage (Points.continuous_apply h)
  have hΩd : Dense Ω := Points.dense_apply_ne_zero AffineAnalytification.rueckertNullstellensatz hhm
  set p : E.obj.left → Points ℂ A := ⇑E.obj.hom
  have hp : IsCoveringMap p := E.isCoveringMap
  have hpfin : ∀ x, (p ⁻¹' {x}).Finite := E.property.2
  -- `Γ : C'(ℂ) → E`, an open embedding onto the part of `E` over `D(h)`
  let ι : TopCat.of (Points ℂ Ah) ⟶ TopCat.of (Points ℂ A) :=
    pointsHom (IsScalarTower.toAlgHom ℂ A Ah)
  have hι : IsOpenEmbedding ι := Points.isOpenEmbedding_map_of_isLocalizationAway h
  have hιrange : range ι = Ω := Points.range_map_of_isLocalizationAway h
  let j := TopCat.homeoOfIso ((Over.forget _).mapIso ((ObjectProperty.ι _).mapIso i))
  let Γ : Points ℂ C' → E.obj.left := fun w ↦ TopCat.FiniteCovering.baseChangeSnd ι E (j w)
  obtain ⟨hsnd, hsndrange⟩ := TopCat.FiniteCovering.isOpenEmbedding_baseChangeSnd hι E
  have hΓ : IsOpenEmbedding Γ := hsnd.comp j.isOpenEmbedding
  have hΓrange : range Γ = p ⁻¹' Ω := by
    rw [← hιrange, ← hsndrange]
    exact j.surjective.range_comp (TopCat.FiniteCovering.baseChangeSnd ι E)
  have hΓp (w : Points ℂ C') : p (Γ w) = ι (Points.proj Ah C' w) :=
    (TopCat.FiniteCovering.hom_baseChangeSnd ι E (j w)).trans
      (congrArg ι (TopCat.FiniteCovering.hom_left_apply i.hom w))
  -- `C'` is a domain: `C'(ℂ) ≅ p⁻¹(Ω)` is connected
  have htr : ∀ x ∉ Ω, HasPreconnectedTraces Ω x := fun x _ ↦ hasPreconnectedTraces_of_normal hh x
  have hpre : IsPreconnected (p ⁻¹' Ω) :=
    isPreconnected_preimage_of_hasPreconnectedTraces hp hΩd htr
  have : Algebra.FiniteType ℂ C' := .trans (S := Ah) inferInstance inferInstance
  have hne : Nonempty (Points ℂ C') := by
    obtain ⟨e, he⟩ := (hΩd.preimage hp.isOpenMap).nonempty
    obtain ⟨w, -⟩ : e ∈ range Γ := hΓrange ▸ he
    exact ⟨w⟩
  have hconn : ConnectedSpace (Points ℂ C') := by
    refine connectedSpace_iff_univ.mpr ⟨univ_nonempty, ?_⟩
    rw [← hΓ.isInducing.isPreconnected_image, image_univ, hΓrange]
    exact hpre
  have : ConnectedSpace (PrimeSpectrum C') := Points.connectedSpace_iff'.mp hconn
  have : IsDomain C' := isDomain_of_connectedSpace_of_etale (A := Ah)
  have : IsIntegrallyClosed C' := ExposeI.isIntegrallyClosed_of_etale (A := Ah)
  -- the integral closure `C` of `A` in `C'`
  set C := integralClosure A C'
  have : Module.Finite A C := finite_integralClosure hh
  have : Algebra.FiniteType ℂ C := .trans (S := A) inferInstance inferInstance
  have hloc : IsLocalization.Away (algebraMap A C h) C' := isLocalization_away_integralClosure h
  have hinjC : Function.Injective (algebraMap A C) := injective_algebraMap_integralClosure hh
  have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr hinjC
  -- `C` is normal, and its degree over `A` is the rank of `C'` over `A_h`
  have hCn : IsIntegrallyClosed C ∧
      finrank (FractionRing A) (FractionRing C) = finrank Ah C' := by
    have iF : FaithfulSMul Ah (FractionRing C') := faithfulSMul_localization_fractionRing hh
    obtain ⟨hfr, hst, hfd, hsep, hic⟩ := integralClosure_setting (C' := C') hh
    have hfrC : IsFractionRing C (FractionRing C') :=
      IsIntegralClosure.isFractionRing_of_finite_extension A (FractionRing Ah) (FractionRing C') C
    refine ⟨(isIntegrallyClosed_iff (FractionRing C')).mpr fun {x} hx ↦ ?_, ?_⟩
    · have : Algebra.IsIntegral A C := inferInstance
      have hx' : IsIntegral A x := isIntegral_trans (R := A) (A := C) x hx
      exact ⟨IsIntegralClosure.mk' C x hx', IsIntegralClosure.algebraMap_mk' _ _ _⟩
    · have e₁ : finrank (FractionRing A) (FractionRing C) = finrank A C :=
        IsFractionRing.finrank_eq A (FractionRing A) C (FractionRing C)
      have e₂ : finrank (FractionRing Ah) (FractionRing C') = finrank A C :=
        IsFractionRing.finrank_eq A (FractionRing Ah) C (FractionRing C')
      have e₃ : finrank (FractionRing Ah) (FractionRing C') = finrank Ah C' :=
        IsFractionRing.finrank_eq Ah (FractionRing Ah) C' (FractionRing C')
      rw [e₁, ← e₂, e₃]
  obtain ⟨hCint, hrank⟩ := hCn
  -- `r : C'(ℂ) → C(ℂ)`, an open embedding onto the part over `D(h)`
  set q : Points ℂ C → Points ℂ A := Points.proj A C
  let r : Points ℂ C' → Points ℂ C := Points.map (IsScalarTower.toAlgHom ℂ C C')
  have hr : IsOpenEmbedding r := Points.isOpenEmbedding_map_of_isLocalizationAway (algebraMap A C h)
  have hrrange : range r = q ⁻¹' Ω := Points.range_map_of_isLocalizationAway (algebraMap A C h)
  have hΓr (w : Points ℂ C') : p (Γ w) = q (r w) := by
    rw [hΓp]
    ext b
    rfl
  have hqfin : ∀ x, (q ⁻¹' {x}).Finite := fun x ↦ Points.finite_proj_preimage_of_finite x
  have hq : IsClosedMap q := (Points.isProperMap_proj_of_isIntegral).isClosedMap
  have hqc : Continuous q := Points.continuous_map _
  have hYtr : ∀ y, q y ∉ Ω → HasPreconnectedTraces (q ⁻¹' Ω) y := fun y _ ↦
    hasPreconnectedTraces_of_normal (A := C) (h := algebraMap A C h)
      ((map_ne_zero_iff _ hinjC).mpr hh) y
  -- the map `E → C(ℂ)`
  obtain ⟨Φ₀, hΦ₀c, hΦ₀q, hΦ₀emb, hΦ₀range⟩ :=
    exists_of_isOpenEmbedding (p := p) (q := q) (Ω := Ω) hΓ hr hΓr hΓrange hrrange
  obtain ⟨Φ, hΦc, hΦq, hΦeq⟩ := exists_continuous_extension_of_hasPreconnectedTraces hp hq hΩ hΩd
    htr (fun x _ ↦ hqfin x) hΦ₀c hΦ₀q
  have hres : (p ⁻¹' Ω).domRestrict Φ = (p ⁻¹' Ω).domRestrict Φ₀ := by
    funext e
    exact hΦeq e.1 e.2
  have hrange' : q ⁻¹' Ω ⊆ Φ '' (p ⁻¹' Ω) := by
    have : Φ '' (p ⁻¹' Ω) = Φ₀ '' (p ⁻¹' Ω) := image_congr fun e he ↦ hΦeq e he
    rw [this]
    exact hΦ₀range
  have hinj : Function.Injective Φ := injective_of_extension_of_hasPreconnectedTraces hp hpfin hqc hΩd
    hΦc hΦq (hres ▸ hΦ₀emb) hrange' hYtr
  let fib (x : Points ℂ A) : p ⁻¹' {x} → {ψ : Points ℂ C // q ψ = x} := fun e ↦
    ⟨Φ e.1, by rw [hΦq]; exact e.2⟩
  have hfibinj (x : Points ℂ A) : Function.Injective (fib x) := fun e₁ e₂ he ↦
    Subtype.ext (hinj (congrArg Subtype.val he))
  have hfinC (x : Points ℂ A) : Finite {ψ : Points ℂ C // q ψ = x} := (hqfin x).to_subtype
  -- all the fibres of `E` have `n` points
  have hconnA : ConnectedSpace (Points ℂ A) := Points.connectedComparison A inferInstance
  have hΩne : Ω.Nonempty := hΩd.nonempty
  have hcardΩ : ∀ x ∈ Ω, Nat.card (p ⁻¹' {x}) = finrank Ah C' := by
    intro x hx
    obtain ⟨z, rfl⟩ : x ∈ range ι := hιrange ▸ hx
    have h₁ : Nat.card {ψ : Points ℂ C' // Points.proj Ah C' ψ = z} = finrank Ah C' :=
      Points.card_fiber_eq_finrank z fun Q _ _ ↦ by
        have hU : Algebra.unramifiedLocus Ah C' = univ :=
          Algebra.unramifiedLocus_eq_univ_iff.mpr inferInstance
        exact (hU.symm ▸ mem_univ (⟨Q, ‹_›⟩ : PrimeSpectrum C') :
          (⟨Q, ‹_›⟩ : PrimeSpectrum C') ∈ Algebra.unramifiedLocus Ah C')
    rw [← h₁]
    let f : {ψ : Points ℂ C' // Points.proj Ah C' ψ = z} → p ⁻¹' {ι z} := fun ψ ↦
      ⟨Γ ψ.1, by
        change p (Γ ψ.1) = ι z
        rw [hΓp, ψ.2]⟩
    refine (Nat.card_congr (Equiv.ofBijective f ⟨fun ψ ψ' he ↦ ?_, ?_⟩)).symm
    · exact Subtype.ext (hΓ.injective (congrArg Subtype.val he))
    · rintro ⟨e, he⟩
      have he' : p e = ι z := he
      obtain ⟨w, rfl⟩ : e ∈ range Γ := by
        rw [hΓrange]
        change p e ∈ Ω
        rw [he']
        exact hx
      refine ⟨⟨w, hι.injective ?_⟩, rfl⟩
      rw [← hΓp]
      exact he'
  have hcard : ∀ x, Nat.card (p ⁻¹' {x}) = finrank Ah C' := by
    have hlc : IsLocallyConstant fun x ↦ Nat.card (p ⁻¹' {x}) :=
      (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ hp.eventually_card_fiber_eq x
    intro x
    obtain ⟨y, hy⟩ := hΩne
    rw [← hcardΩ y hy]
    exact hlc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  -- hence `C` is étale over `A`, and `Φ` is bijective
  have hEt : Algebra.Etale A C := by
    refine Points.etale_of_card fun x ↦ ?_
    rw [hrank, ← hcard x]
    exact Nat.card_le_card_of_injective _ (hfibinj x)
  have hsurj : Function.Surjective Φ := by
    intro ψ
    have hb := (hfibinj (q ψ)).bijective_of_nat_card_le (by
      rw [hcard, ← hrank]
      exact Points.card_fibre_le_finrank (C := C) (q ψ))
    obtain ⟨e, he⟩ := hb.2 ⟨ψ, rfl⟩
    exact ⟨e.1, congrArg Subtype.val he⟩
  exact mem_essImage_pointsFunctor_of_bijective E hΦc hΦq ⟨hinj, hsurj⟩

end RiemannExtension

open RiemannExtension in
/-- **XII.5.1 for normal domains**: for `A` a normal domain of finite type over `ℂ`, the functor
`Ψ : S ↦ S(ℂ)` from finite étale `A`-algebras to finite coverings of `X(ℂ)`, `X = Spec A`, is an
equivalence. -/
theorem isEquivalence_pointsFunctor_of_normal (A : Type) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    (pointsFunctor ℂ A).IsEquivalence := by
  refine isEquivalence_pointsFunctor_of_forall_isConnected A fun E hE ↦ ?_
  have : ConnectedSpace (Points ℂ A) := Points.connectedComparison A inferInstance
  have : PathConnectedSpace (Points ℂ A) := .of_locallyPathConnectedSpace
  have := TopCat.FiniteCovering.connectedSpace_of_isConnected E
  exact mem_essImage_of_isGenericallyAlgebraic E (genericRiemannExistenceStatement A E)

/-- XII.5.1 for affine `X = Spec A`, `A : Type` of finite type over `ℂ`. -/
theorem isEquivalence_pointsFunctor (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    (pointsFunctor ℂ A).IsEquivalence :=
  isEquivalence_pointsFunctor_of_forall_normalization A fun _ ↦
    isEquivalence_pointsFunctor_of_normal _

universe u

/-- **XII.5.1, affine form**, in every universe. This proves `RiemannExistenceStatement`: for `A` of finite
type over `ℂ`, the functor from finite étale coverings of `X = Spec A` to finite coverings of the topological
space `X(ℂ)` is an equivalence. SGA states it with finite étale coverings of the analytic space `X^an`; these
are the finite topological coverings of `X(ℂ)`. -/
theorem riemannExistenceStatement : RiemannExistenceStatement.{u} :=
  riemannExistence_iff_zero.mpr fun A _ _ _ ↦ isEquivalence_pointsFunctor A

/-- **XII.5.1** (Riemann existence theorem). This proves `SchemeRiemannExistenceStatement`: for every scheme
`X` locally of finite type over `ℂ` (not necessarily separated or proper), the functor `Y ↦ Y(ℂ)` from finite
étale coverings of `X` to finite coverings of the topological space `X(ℂ)` is an equivalence. It differs from
SGA in two ways: it is stated in universe `0`, and with topological coverings of `X(ℂ)` in place of finite
étale coverings of the analytic space `X^an` (for separated `X` see `AnalyticGluing.analyticRiemannExistence`
in `RiemannAnalytic.lean`). -/
theorem schemeRiemannExistenceStatement : SchemeRiemannExistenceStatement :=
  schemeRiemannExistence_iff.mpr riemannExistenceStatement

/-- **XII.5.2, affine form**: the étale fundamental group of a connected `X = Spec A`, `A` of finite type over
`ℂ`, is the profinite completion of `π₁(X(ℂ), x)`. The isomorphism is only stated to exist. -/
theorem fundamentalGroupComparisonStatement : FundamentalGroupComparisonStatement.{u} :=
  fundamentalGroupComparison_of_riemannExistence riemannExistenceStatement

/-- **XII.5.2**: for every connected `X` locally of finite type over `ℂ`, the étale fundamental group of `X` is
the profinite completion of `π₁(X(ℂ), x)`. The isomorphism is only stated to exist; SGA says it is canonical.
Stated in universe `0`. -/
theorem schemeFundamentalGroupComparisonStatement : SchemeFundamentalGroupComparisonStatement :=
  schemeFundamentalGroupComparison_of_riemannExistence schemeRiemannExistenceStatement

/-- The extension of coverings across divisors of normal varieties. This proves
`NormalDivisorExtensionStatement` (the hypothesis that the covering is algebraic over `D(g)` is not needed). -/
theorem normalDivisorExtensionStatement : NormalDivisorExtensionStatement := fun A _ _ _ _ _ _ _ E _ ↦
  have := isEquivalence_pointsFunctor A
  Functor.EssSurj.mem_essImage _ E

/-- XII.5.1 for smooth affine schemes. This proves `SmoothRiemannExistenceStatement`. -/
theorem smoothRiemannExistenceStatement : SmoothRiemannExistenceStatement := fun A _ _ _ _ ↦
  isEquivalence_pointsFunctor A

end SGA.SGA1.ExposeXII
