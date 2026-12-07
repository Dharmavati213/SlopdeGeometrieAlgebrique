/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.NormalCompleteLocalBase
import SGA.SGA1.ExposeX.Purity
import SGA.SGA1.ExposeXIII.CoinvariantsFundamentalGroup
import SGA.SGA1.ExposeXIII.ProperSmoothHomotopySequence

/-!
# SGA 1, Exposé XIII, remark a) after 4.8

The conditions a)–e) of XIII 4.7 hold in the following situation: `S` is normal, connected and locally noetherian, `U` is a nonempty open part of `S`, and `f` is proper and flat,
with reduced connected geometric fibres and a section `g`. Over the complement `T` of `U`, the fibres are irreducible and the local rings of `X` are regular. And `f` is smooth over
`U` and near `g(T)`. The primes in `L` are invertible on `S`. So 4.7.4 and 4.8 hold (`exists_coinvariants_semidirectProduct_of_isProper`).

* `extendsConstantSections_of_isNormalScheme`: condition c) for a normal scheme.
* `isPureAt_of_isRegularLocalRing`: `prof hop_x(X) ≥ 3` at a regular point of dimension `≥ 2` (the purity theorem of Zariski and Nagata).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Normal

/-- **Condition c) of XIII 4.7** for a normal scheme: let `S` be locally noetherian and normal, and `U` a dense open part. For each `W` étale over `S`, the locally constant
functions on the part of `W` over `U` extend uniquely to `W`. -/
theorem extendsConstantSections_of_isNormalScheme {S : Scheme.{u}} [IsLocallyNoetherian S] (hS : ExposeI.IsNormalScheme S) (U : S.Opens) (hU : Dense (U : Set S)) :
    ExtendsConstantSections U.ι := by
  intro E _
  -- the part over `U` is dense
  have hdense (W : S.Etale) (O : Set W.left) (hO : IsOpen O) (w : W.left) (hw : w ∈ O) : ∃ z : ((Scheme.Etale.pullback U.ι).obj W).left, pullback.fst W.hom U.ι z ∈ O := by
    have hW : Etale W.hom := W.prop
    obtain ⟨y, hyU, hy⟩ := (hU.preimage W.hom.isOpenMap).exists_mem_open hO ⟨w, hw⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := U.ι) y ⟨W.hom y, hyU⟩ rfl
    exact ⟨z, hz ▸ hy⟩
  have hinj (W : S.Etale) : Function.Injective (constantRestrict U.ι E W) := by
    intro d d' hdd
    refine LocallyConstant.ext fun w ↦ ?_
    obtain ⟨z, hz⟩ := hdense W (d ⁻¹' {d w} ∩ d' ⁻¹' {d' w}) ((d.isLocallyConstant _).inter (d'.isLocallyConstant _)) w ⟨rfl, rfl⟩
    have h₁ : d (pullback.fst W.hom U.ι z) = d' (pullback.fst W.hom U.ι z) := congrArg (fun r : LocallyConstant ((Scheme.Etale.pullback U.ι).obj W).left E ↦ r z) hdd
    exact hz.1.symm.trans (h₁.trans hz.2)
  intro W
  refine ⟨hinj W, fun d ↦ exists_constantRestrict_eq hinj d fun w ↦ ?_⟩
  -- a connected neighbourhood, which is irreducible
  have hW : Etale W.hom := W.prop
  have hWn : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (show W.left ⟶ S from W.hom)
  have hWl : LocallyConnectedSpace W.left := ExposeX.locallyConnectedSpace_of_isLocallyNoetherian W.left
  let O : W.left.Opens := ⟨connectedComponent w, isOpen_connectedComponent⟩
  have hOc : ConnectedSpace (O : Scheme.{u}) := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hOn : ExposeI.IsNormalScheme (O : Scheme.{u}) := ExposeI.isNormalScheme_of_etale (O.ι ≫ W.hom) hS
  have hOi : IsIntegral (O : Scheme.{u}) := ExposeX.isIntegral_of_isDomain_stalk fun x ↦ (hOn x).1
  let N : S.Etale := openEtale W O
  let b : N ⟶ W := openEtaleι W O
  have hNl : IsIntegral N.left := hOi
  have hwO : w ∈ O := mem_connectedComponent
  -- the function is constant on the part over `U`
  let p : ((Scheme.Etale.pullback U.ι).obj N).left ⟶ N.left := pullback.fst N.hom U.ι
  have hpo : IsOpenImmersion p := MorphismProperty.pullback_fst (P := @IsOpenImmersion) N.hom U.ι inferInstance
  have hPirr : PreirreducibleSpace ((Scheme.Etale.pullback U.ι).obj N).left := by
    have h₁ : IsPreirreducible (Set.range p) := (PreirreducibleSpace.isPreirreducible_univ (X := N.left)).open_subset p.isOpenEmbedding.isOpen_range (Set.subset_univ _)
    refine ⟨?_⟩
    have h₂ := h₁.preimage p.isOpenEmbedding
    rwa [Set.preimage_range] at h₂
  have hPc : PreconnectedSpace ((Scheme.Etale.pullback U.ι).obj N).left :=
    ⟨(PreirreducibleSpace.isPreirreducible_univ (X := ((Scheme.Etale.pullback U.ι).obj N).left)).isPreconnected⟩
  obtain ⟨w', hw'⟩ := mem_range_openEtaleι W O hwO
  obtain ⟨z₀, -⟩ := hdense N Set.univ isOpen_univ w' (Set.mem_univ _)
  refine ⟨N, b, LocallyConstant.const _ (d (((Scheme.Etale.pullback U.ι).map b).left z₀)), ⟨w', hw'⟩, fun z ↦ ?_⟩
  change d (((Scheme.Etale.pullback U.ι).map b).left z₀) = d (((Scheme.Etale.pullback U.ι).map b).left z)
  let d' : LocallyConstant ((Scheme.Etale.pullback U.ι).obj N).left E := d.comap ⟨((Scheme.Etale.pullback U.ι).map b).left, ((Scheme.Etale.pullback U.ι).map b).left.continuous⟩
  exact d'.isLocallyConstant.apply_eq_of_preconnectedSpace z₀ z

end Normal

section Regular

attribute [local instance] isLocalHom_algebraMap_of_isScalarTower in
/-- The strict henselization of a regular local ring is regular, and has the same dimension. -/
lemma isRegularLocalRing_strictHenselization_and_ringKrullDim_eq (R : Type u) [CommRing R] [IsLocalRing R] (k' : Type u) [Field k'] [Algebra R k']
    [Algebra (ResidueField R) k'] [IsScalarTower R (ResidueField R) k'] (hreg : IsRegularLocalRing R) :
    IsRegularLocalRing (StrictHenselization R k') ∧ ringKrullDim (StrictHenselization R k') = ringKrullDim R := by
  have hN : IsNoetherianRing R := hreg.toIsNoetherian
  have hN' : IsNoetherianRing (StrictHenselization R k') := inferInstance
  have hfl : Module.Flat R (StrictHenselization R k') := inferInstance
  exact ⟨(ExposeI.isRegularLocalRing_iff_of_flat StrictHenselization.map_maximalIdeal).mp hreg,
    (ExposeI.ringKrullDim_eq_of_flat_of_map_maximalIdeal StrictHenselization.map_maximalIdeal).symm⟩

/-- The strict localization at a regular point is regular, and has the same dimension. -/
lemma isRegularLocalRing_strictLocalization {X : Scheme.{u}} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk ξ.imagePoint)) :
    IsRegularLocalRing ξ.strictLocalization ∧ ringKrullDim ξ.strictLocalization = ringKrullDim (X.presheaf.stalk ξ.imagePoint) := by
  let _ := ξ.residueFieldAlgebra
  let _ := ξ.stalkAlgebra
  have := ξ.isScalarTower_stalkAlgebra
  exact isRegularLocalRing_strictHenselization_and_ringKrullDim_eq (X.presheaf.stalk ξ.imagePoint) Ω hreg

/-- **SGA 2 XIV 1.11**: `prof hop_x(X) ≥ 3` if the local ring of `X` at `x` is regular of dimension `≥ 2`. -/
theorem isPureAt_of_isRegularLocalRing {X : Scheme.{u}} (x : X) (hreg : IsRegularLocalRing (X.presheaf.stalk x)) (hx : 2 ≤ ringKrullDim (X.presheaf.stalk x)) : IsPureAt x := by
  intro Ω _ _ ξ hξ
  subst hξ
  obtain ⟨h₁, h₂⟩ := isRegularLocalRing_strictLocalization ξ hreg
  exact (ExposeX.isEquivalence_pullback_puncturedSpectrum ξ.strictLocalization (h₂ ▸ hx)).essSurj

/-- A chain of specializations gives a lower bound of the dimension of the local ring. -/
lemma two_le_ringKrullDim_of_specializes {X : Scheme.{u}} {x y z : X} (hyx : y ⤳ x) (hzy : z ⤳ y) (hy : y ≠ x) (hz : z ≠ y) : 2 ≤ ringKrullDim (X.presheaf.stalk x) := by
  have hlift {y₁ y₂ : X} (h : y₁ ⤳ y₂) (p₂ : Spec (X.presheaf.stalk x)) (h₂ : X.fromSpecStalk x p₂ = y₂) : ∃ p₁, p₁ ⤳ p₂ ∧ X.fromSpecStalk x p₁ = y₁ := by
    have h₃ : y₁ ⤳ X.fromSpecStalk x p₂ := h₂ ▸ h
    obtain ⟨p₁, hp₁, rfl⟩ := Flat.generalizingMap (X.fromSpecStalk x) h₃
    exact ⟨p₁, hp₁, rfl⟩
  obtain ⟨p, hp, hpy⟩ := hlift hyx (closedPoint _) (X.fromSpecStalk_closedPoint)
  obtain ⟨q, hq, hqz⟩ := hlift hzy p hpy
  let p' : PrimeSpectrum (X.presheaf.stalk x) := p
  let q' : PrimeSpectrum (X.presheaf.stalk x) := q
  have h₁ : q' < p' := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes q' p').2 hq) fun h ↦ hz ?_
    exact hqz.symm.trans ((congrArg (X.fromSpecStalk x) h).trans hpy)
  have h₂ : p' < closedPoint (X.presheaf.stalk x) := by
    refine lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes p' _).2 hp) fun h ↦ hy ?_
    exact hpy.symm.trans ((congrArg (X.fromSpecStalk x) h).trans X.fromSpecStalk_closedPoint)
  let c : LTSeries (PrimeSpectrum (X.presheaf.stalk x)) := LTSeries.mk 2 ![q', p', closedPoint _] (Fin.strictMono_iff_lt_succ.2 fun k ↦ by
    fin_cases k
    · exact h₁
    · exact h₂)
  exact Order.LTSeries.length_le_krullDim c

end Regular

section Local

/-- A morphism is the base change of its composite with a monomorphism. -/
lemma isPullback_id_comp_mono {A B D : Scheme.{u}} (f : A ⟶ B) (i : B ⟶ D) [Mono i] : IsPullback (𝟙 A) f (f ≫ i) i :=
  IsPullback.of_isLimit' ⟨Category.id_comp _⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id _)
    (fun s ↦ by rw [← cancel_mono i, Category.assoc, s.condition]) (fun s m h₁ _ ↦ (Category.comp_id m).symm.trans h₁))

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ}

/-- Local asphericity at a point is local. -/
lemma isLocallyOneAsphericalAt_of_opens (W : X.Opens) (h : IsLocallyOneAspherical L (W.ι ≫ f)) {x : X} (hx : x ∈ W) : IsLocallyOneAsphericalAt L f x := by
  intro Ω _ _ ξ hξ K _ _ t ht
  obtain ⟨ξ', hξ', -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.ι ξ ⟨x, hx⟩ (hξ.symm.trans (ξ.apply_eq_imagePoint _).symm)
  subst hξ'
  have h₁ := (IsOneAspherical.{u} L).prop_of_iso (Scheme.Hom.milnorFibreCompEtaleIso W.ι ξ' (t ≫
    (Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc ξ' W.ι f)).hom))
    (h Ω ξ' K _ (Scheme.Hom.isAlgebraicPoint_comp_strictLocalizationIsoOfEq _ ht))
  simpa using h₁

end Local

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f] [LocallyOfFinitePresentation f]
  [ConnectedSpace S] [IsLocallyNoetherian S] (hS : ExposeI.IsNormalScheme S) {g : S ⟶ X} (hg : g ≫ f = 𝟙 S) (U : S.Opens) (hU : (U : Set S).Nonempty)

/-- The section over an open part of the base. -/
noncomputable def restrictSection (hg : g ≫ f = 𝟙 S) : (U : Scheme.{u}) ⟶ f ⁻¹ᵁ U :=
  (isPullback_morphismRestrict f U).lift (𝟙 _) (U.ι ≫ g) (by rw [Category.id_comp, Category.assoc, hg, Category.comp_id])

omit [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f] [LocallyOfFinitePresentation f] [ConnectedSpace S] [IsLocallyNoetherian S] in
lemma restrictSection_base : restrictSection f U hg ≫ f ∣_ U = 𝟙 _ := (isPullback_morphismRestrict f U).lift_fst _ _ _

omit [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f] [LocallyOfFinitePresentation f] [ConnectedSpace S] [IsLocallyNoetherian S] in
lemma restrictSection_ι : restrictSection f U hg ≫ (f ⁻¹ᵁ U).ι = U.ι ≫ g := (isPullback_morphismRestrict f U).lift_snd _ _ _

include hS hU in
/-- **XIII 4.8, remark a)**: the situation where the conditions a)–e) of 4.7 hold. Let `S` be a normal connected scheme, `U` a nonempty open part with complement `T`, and
`f : X ⟶ S` proper and flat, of finite presentation, with reduced connected geometric fibres, and a section `g`. Suppose that `f` is smooth on an open part `W` which contains
`X_U` and `g(T)`, that the fibres over the points of `T` are irreducible, and that the local rings of `X` at the points over `T` are regular. Let `L` be the set of the primes which
are invertible on `S`, `X_s` a geometric fibre over a point of `U` (with values in an algebraically closed field), and `a` a geometric point of `X_s` on the section.

Then the first sequence of (4.7.0) is exact, `π₁(U) → π₁(S)` is surjective with kernel `K`, and `π'₁(X)` is the semidirect product of `π₁(U)/K` and of the coinvariants of
`π₁^L(X_s)` under `K`. The two factors are the images of `π₁(X_s)`, and of `π₁(U)` by the section. (SGA does not suppose that `S` is locally noetherian.) -/
theorem exists_coinvariants_semidirectProduct_of_isProper (W : X.Opens) [Smooth (W.ι ≫ f)] (hWU : f ⁻¹ᵁ U ≤ W) (hWT : ∀ t ∉ U, g t ∈ W)
    (hirr : ∀ t ∉ U, IrreducibleSpace (f.fiber t)) (hreg : ∀ x : X, f x ∉ U → IsRegularLocalRing (X.presheaf.stalk x)) {Ω₀ : Type u} [Field Ω₀] [IsAlgClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ U) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback (f ∣_ U) s)
    (ha : ((a ≫ pullback.fst (f ∣_ U) s) ≫ f ∣_ U) ≫ restrictSection f U hg = a ≫ pullback.fst (f ∣_ U) s) :
    ∃ hex : IsProLShortExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (f ∣_ U) s) a) (FundamentalGroup.map (f ∣_ U) (a ≫ pullback.fst (f ∣_ U) s)),
    Function.Surjective (baseMap (isPullback_morphismRestrict f U).w.symm (a ≫ pullback.fst (f ∣_ U) s)) ∧
    ∃ w : FundamentalGroup ((a ≫ pullback.fst (f ∣_ U) s) ≫ f ∣_ U) →* FundamentalGroup (a ≫ pullback.fst (f ∣_ U) s),
      (FundamentalGroup.map (f ∣_ U) (a ≫ pullback.fst (f ∣_ U) s)).comp w = MonoidHom.id _ ∧
      w.range = ((nameChange ha).toMonoidHom.comp (FundamentalGroup.map (restrictSection f U hg) ((a ≫ pullback.fst (f ∣_ U) s) ≫ f ∣_ U))).range ∧
      ∃ φ : FundamentalGroup ((a ≫ pullback.fst (f ∣_ U) s) ≫ f ∣_ U) →* MulAut (ProLQuotient (primesInvertibleOn S) (FundamentalGroup a)),
        (∀ c y, proLToPrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (f ∣_ U) s) a) (FundamentalGroup.map (f ∣_ U) _)
          (FundamentalGroup.continuous_map _ _) hex.1.1 (φ c y) =
          (w c : PrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map (f ∣_ U) (a ≫ pullback.fst (f ∣_ U) s))) *
            proLToPrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (f ∣_ U) s) a) (FundamentalGroup.map (f ∣_ U) _)
              (FundamentalGroup.continuous_map _ _) hex.1.1 y *
              (w c : PrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map (f ∣_ U) (a ≫ pullback.fst (f ∣_ U) s)))⁻¹) ∧
        ∃ (ψ : FundamentalGroup ((a ≫ pullback.fst (f ∣_ U) s) ≫ f ∣_ U) ⧸ (baseMap (isPullback_morphismRestrict f U).w.symm (a ≫ pullback.fst (f ∣_ U) s)).ker →*
            MulAut (ClosedCoinvariants (actingGroup φ (baseMap (isPullback_morphismRestrict f U).w.symm (a ≫ pullback.fst (f ∣_ U) s)).ker)))
          (E : ClosedCoinvariants (actingGroup φ (baseMap (isPullback_morphismRestrict f U).w.symm (a ≫ pullback.fst (f ∣_ U) s)).ker) ⋊[ψ]
            (FundamentalGroup ((a ≫ pullback.fst (f ∣_ U) s) ≫ f ∣_ U) ⧸ (baseMap (isPullback_morphismRestrict f U).w.symm (a ≫ pullback.fst (f ∣_ U) s)).ker) ≃*
              PrimeQuotient (primesInvertibleOn S) (FundamentalGroup.map f ((a ≫ pullback.fst (f ∣_ U) s) ≫ (f ⁻¹ᵁ U).ι))),
          (∀ y : FundamentalGroup a, E (SemidirectProduct.inl (QuotientGroup.mk (QuotientGroup.mk y))) =
            QuotientGroup.mk (FundamentalGroup.map (f ⁻¹ᵁ U).ι _ (FundamentalGroup.map (pullback.fst (f ∣_ U) s) a y))) ∧
          ∀ c, E (SemidirectProduct.inr (QuotientGroup.mk c)) = QuotientGroup.mk (FundamentalGroup.map (f ⁻¹ᵁ U).ι _ (w c)) := by
  have hsq : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have hSi : IsIntegral S := ExposeX.isIntegral_of_isDomain_stalk fun x ↦ (hS x).1
  have hUd : Dense (U : Set S) := U.2.dense hU
  have hc : ExtendsConstantSections U.ι := extendsConstantSections_of_isNormalScheme hS U hUd
  have hf : f.IsLocallyZeroAcyclic := (localAcyclicityFlatReducedStatement f).isLocallyAcyclicFor
  -- the schemes are connected
  have hUc : ConnectedSpace (U : Scheme.{u}) :=
    isConnected_iff_connectedSpace.1 ⟨hU, ((PreirreducibleSpace.isPreirreducible_univ (X := S)).open_subset U.2 (Set.subset_univ _)).isPreconnected⟩
  have hXc : ConnectedSpace X := ExposeIX.connectedSpace_of_universally_isQuotientMap f (ExposeIX.universally_isQuotientMap_of_universallyClosed f)
  have hfUp : IsProper (f ∣_ U) := MorphismProperty.of_isPullback (P := @IsProper) hsq.flip inferInstance
  have hfUf : Flat (f ∣_ U) := MorphismProperty.of_isPullback (P := @Flat) hsq.flip inferInstance
  have hfUc : GeometricallyConnected (f ∣_ U) := MorphismProperty.of_isPullback (P := @GeometricallyConnected) hsq.flip inferInstance
  have hXUc : ConnectedSpace (f ⁻¹ᵁ U : Scheme.{u}) :=
    ExposeIX.connectedSpace_of_universally_isQuotientMap (f ∣_ U) (ExposeIX.universally_isQuotientMap_of_universallyClosed (f ∣_ U))
  have hXs : ConnectedSpace ↥(pullback (f ∣_ U) s) := GeometricallyConnected.geometrically_connectedSpace s _ _ (IsPullback.of_hasPullback (f ∣_ U) s)
  -- smoothness
  have hsm : Smooth (f ∣_ U) := by
    have h₁ : Smooth ((f ⁻¹ᵁ U).ι ≫ f) := by
      have h₂ : X.homOfLE hWU ≫ W.ι ≫ f = (f ⁻¹ᵁ U).ι ≫ f := by rw [← Category.assoc, Scheme.homOfLE_ι]
      rw [← h₂]
      infer_instance
    rw [← hsq.w] at h₁
    exact MorphismProperty.of_isPullback (P := @Smooth) (isPullback_id_comp_mono (f ∣_ U) U.ι) h₁
  have hasph : IsLocallyOneAspherical (primesInvertibleOn S) (f ∣_ U) :=
    localAsphericitySmoothStatement (f ∣_ U ≫ U.ι) U.ι (𝟙 _) (f ∣_ U) (isPullback_id_comp_mono (f ∣_ U) U.ι)
  have hex : IsProLShortExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst (f ∣_ U) s) a) (FundamentalGroup.map (f ∣_ U) (a ≫ pullback.fst (f ∣_ U) s)) := by
    refine isProLShortExact_of_section_of_isLocallyNoetherian isZeroAcyclic_of_geometricallyConnected hasph (restrictSection_base f hg U) (fun C _ hC ↦ ?_)
      (fun C _ hC Ω' _ _ ξ ↦ ?_) s a
    · have hfin : Finite C := hC.1
      exact isCohomologicallyProperLEOneGroup_of_isProper (𝟙 _) (f ∣_ U) (isSheaf_locConstGroup _ C) (isIndFiniteGroup_locConstGroup (C := C) _)
    · have hfin : Finite C := hC.1
      exact finite_fibre_directImageR1_of_isProper (f ∣_ U) C Ω' ξ
  refine ⟨hex, ?_⟩
  have hrange (t : S) : t ∉ Set.range U.ι ↔ t ∉ U := by rw [Scheme.Opens.range_ι]; rfl
  refine exists_coinvariants_semidirectProduct hsq hg (restrictSection_base f hg U) (restrictSection_ι f hg U) hf hc (fun t ht ↦ ?_) (fun x hx hmax ↦ ?_)
    (fun x hx hxg hmax ↦ ?_) s a ha hex
  · exact isLocallyOneAsphericalAt_of_opens W (localAsphericitySmoothStatement (W.ι ≫ f)).isLocallyAcyclicFor (hWT t ((hrange t).1 ht))
  · -- the generic point of the fibre
    have hi := hirr (f x) ((hrange _).1 hx)
    obtain ⟨x', hx'⟩ : ∃ x', f.fiberι (f x) x' = x := by
      have h₁ : x ∈ Set.range (f.fiberι (f x)) := by
        rw [Scheme.Hom.range_fiberι]
        rfl
      exact h₁
    obtain ⟨y', hy'⟩ : ∃ y', f.fiberι (f x) y' = g (f x) := by
      have h₁ : g (f x) ∈ Set.range (f.fiberι (f x)) := by
        rw [Scheme.Hom.range_fiberι]
        exact (Scheme.Hom.comp_apply g f _).symm.trans congr($hg (f x))
      exact h₁
    let η := genericPoint (f.fiber (f x))
    have h₁ : f (f.fiberι (f x) η) = f x := by
      have h₂ : f.fiberι (f x) η ∈ Set.range (f.fiberι (f x)) := ⟨η, rfl⟩
      rw [Scheme.Hom.range_fiberι] at h₂
      exact h₂
    have h₂ : f.fiberι (f x) η ⤳ f.fiberι (f x) x' := (genericPoint_specializes x').map (f.fiberι (f x)).continuous
    rw [hx'] at h₂
    have h₃ : f.fiberι (f x) η ⤳ f.fiberι (f x) y' := (genericPoint_specializes y').map (f.fiberι (f x)).continuous
    rw [hy', hmax _ h₁ h₂] at h₃
    exact h₃
  · have hr := hreg x ((hrange _).1 hx)
    obtain ⟨y, hyf, hyx, hne⟩ : ∃ y, f y = f x ∧ y ⤳ x ∧ y ≠ x := by
      by_contra h
      exact hmax fun y h₁ h₂ ↦ by_contra fun h₃ ↦ h ⟨y, h₁, h₂, h₃⟩
    -- a generization over the generic point of the base
    have h₁ : genericPoint S ⤳ f y := genericPoint_specializes _
    obtain ⟨z, hzy, hz⟩ := Flat.generalizingMap f h₁
    refine isPureAt_of_isRegularLocalRing x hr (two_le_ringKrullDim_of_specializes hyx hzy hne ?_)
    rintro rfl
    refine (hrange _).1 hx ?_
    rw [← hyf, hz]
    obtain ⟨t, ht⟩ := hU
    exact (genericPoint_specializes t).mem_open U.2 ht

end Main

end SGA.SGA1.ExposeXIII
