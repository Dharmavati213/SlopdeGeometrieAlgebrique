/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SectionsConnectedCover
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase
import SGA.SGA1.ExposeXIII.TameMaximalPoints

/-!
# SGA 1, Exposé XIII, 2.4 1), for sheaves of sets

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y` and
`i : U ⟶ X`.

* `isCohomologicallyProperLEZero_of_isTamelyRamifiedSheaf` (case b)): if `F` is a locally constant
  constructible sheaf of sets on `U`, tamely ramified along `Y` relative to `S`, then `(F, i)` is
  cohomologically proper relative to `S` in dimension `≤ 0`.
* `tameBaseChangeStatement`: XIII 2.4 1) for sheaves of sets, both cases.

In case b), `F` is represented by an étale covering `V` of `U`. By XIII 5.5, `V` is trivial over a Kummer
covering of `U₁ ⊆ Spec 𝒪^{sh}_{X,x̄}`, and the same Kummer covering is connected over `S` and after a change
of base `S' ⟶ S`. So the sections of `V` over `U₁` and `U'₁` agree
(`existsUnique_section_of_connected_cover`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace Opposite
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda RestrictsBijectively etalePullbackComp
  etalePullbackYonedaIso)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Kummer

/-- The base change of `κ` to an open subset `U₁`, up to an isomorphism `γ : P ≅ U₁`. -/
lemma exists_isPullback_morphismRestrict {T T' P : Scheme.{u}} (κ : T' ⟶ T) (U₁ : T.Opens) {a : P ⟶ T}
    (γ : P ⟶ U₁) (hγ : γ ≫ U₁.ι = a) :
    ∃ l : pullback κ a ⟶ (κ ⁻¹ᵁ U₁ : T'.Opens), IsPullback l (pullback.snd κ a) (κ ∣_ U₁) γ := by
  have sq := (isPullback_morphismRestrict κ U₁).flip
  let l : pullback κ a ⟶ (κ ⁻¹ᵁ U₁ : T'.Opens) :=
    sq.lift (pullback.fst κ a) (pullback.snd κ a ≫ γ) (by
      rw [Category.assoc, hγ, pullback.condition])
  have hl₁ : l ≫ (κ ⁻¹ᵁ U₁).ι = pullback.fst κ a := sq.lift_fst _ _ _
  have hl₂ : l ≫ κ ∣_ U₁ = pullback.snd κ a ≫ γ := sq.lift_snd _ _ _
  refine ⟨l, IsPullback.of_right (h₁₂ := (κ ⁻¹ᵁ U₁).ι) (h₂₂ := U₁.ι) (v₁₃ := κ) ?_ hl₂ sq⟩
  rw [hl₁, hγ]
  exact IsPullback.of_hasPullback κ a

/-- `Spec A[Tᵢ]/(Tᵢ^{nᵢ} - aᵢ) ⟶ Spec A` is surjective if all `nᵢ > 0`: over an algebraically closed field
the `aᵢ` have roots. -/
lemma surjective_specMap_kummerAlgebra {A : Type u} [CommRing A] {I : Type} {n : I → ℕ} {a : I → A}
    (hn : ∀ i, 0 < n i) : Surjective (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra n a)))) := by
  refine ⟨fun z ↦ ?_⟩
  let M := AlgebraicClosure z.asIdeal.ResidueField
  let θ : A →+* M := (algebraMap z.asIdeal.ResidueField M).comp (algebraMap A z.asIdeal.ResidueField)
  let _ : Algebra A M := θ.toAlgebra
  choose α hα using fun i ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap A M (a i)) (hn i)
  let φ : KummerAlgebra n a →ₐ[A] M := KummerAlgebra.lift α hα
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) (closedPoint M), PrimeSpectrum.ext ?_⟩
  change ((maximalIdeal M).comap φ.toRingHom).comap (algebraMap A (KummerAlgebra n a)) = z.asIdeal
  have h₁ : φ.toRingHom.comp (algebraMap A (KummerAlgebra n a)) = θ := RingHom.ext fun x ↦ φ.commutes x
  rw [Ideal.comap_comap, h₁, maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  ext x
  rw [RingHom.mem_ker]
  change algebraMap z.asIdeal.ResidueField M (algebraMap A z.asIdeal.ResidueField x) = 0 ↔ _
  rw [map_eq_zero, Ideal.algebraMap_residueField_eq_zero]

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {p : X ⟶ S}
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)

include hf in
/-- `connectedSpace_kummer_complement` for a set `I` and a family `b` which are the ones of 5.5 up to
equality. -/
lemma connectedSpace_kummer_of_eq (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) (I : Set ι)
    (hI : I = {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) (n : I → ℕ) (b : I → ξ.strictLocalization)
    (hb : b = fun i : I ↦ toStrictLocalizationTop ξ (f i)) (hn0 : ∀ i, 0 < n i)
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    ConnectedSpace ((Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization (KummerAlgebra n b)))
      ⁻¹ᵁ complementOpens ξ f : Scheme.Opens _) : Scheme.{u}) := by
  subst hI hb
  exact connectedSpace_kummer_complement ξ n hf hξ hn0 hn

omit [IsSepClosed Ω] [Finite ι] in
/-- The image of a function under the map of strict localizations. -/
lemma strictLocalizationMap_toStrictLocalizationTop {X' : Scheme.{u}} (g : X' ⟶ X)
    (y : Spec (.of Ω) ⟶ X') (ψ : (y ≫ g).strictLocalization ⟶ y.strictLocalization)
    (hψ : Spec.map ψ = g.strictLocalizationMap y) (s : Γ(X, ⊤)) :
    ψ (toStrictLocalizationTop (y ≫ g) s) = toStrictLocalizationTop y (g.appTop s) := by
  have h₁ : (y ≫ g).fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso _).hom ≫ ψ =
      g.appTop ≫ y.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso _).hom := by
    rw [← Scheme.ΓSpecIso_naturality, hψ, ← Category.assoc, ← Category.assoc,
      ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
      Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  exact congr($(h₁).hom s)

end Kummer

section Section

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- XIII 2.4 1), case b), at a geometric point `y` of a base change `W'` of a chart `W` whose image in `W`
lies on `Y`: every section of `V` over `U'₁ ≅ P'` comes from exactly one section over `U₁ ≅ P`. -/
theorem existsUnique_section_at_point (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s (closedPoint Ω)) →
      haveI : Etale V.hom := V.prop.2
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)) Ω s)
    {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
    (hf : IsStrictNormalCrossings (e ≫ p) f) (hYe : e ⁻¹' Y = ⋃ i, W.zeroLocus {f i})
    {S' W' : Scheme.{u}} {t : S' ⟶ S} {s' : W' ⟶ S'} {g : W' ⟶ W} (hX : IsPullback g s' (e ≫ p) t)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ W')
    (hy : e (y ≫ g).imagePoint ∈ Y) {P P' : Scheme.{u}} {a : P ⟶ Spec (y ≫ g).strictLocalization}
    {a' : P' ⟶ Spec y.strictLocalization} [IsOpenImmersion a] [IsOpenImmersion a']
    (ha : Set.range a = complementOpens (y ≫ g) f)
    (ha' : Set.range a' = complementOpens y fun i ↦ g.appTop (f i)) {q : P' ⟶ P}
    (hq : q ≫ a = a' ≫ g.strictLocalizationMap y) (r : P ⟶ (U : Scheme.{u}))
    (hr : r ≫ U.ι = a ≫ (y ≫ g).fromSpecStrictLocalization ≫ e)
    (σ : P' ⟶ pullback V.hom r) (hσ : σ ≫ pullback.snd V.hom r = q) :
    ∃! τ : P ⟶ pullback V.hom r, τ ≫ pullback.snd V.hom r = 𝟙 P ∧ q ≫ τ = σ := by
  have hVfin : IsFinite V.hom := V.prop.1
  have hVet : Etale V.hom := V.prop.2
  let x := y ≫ g
  let A := x.strictLocalization
  let A' := y.strictLocalization
  let f' (i : ι) : Γ(W', ⊤) := g.appTop (f i)
  have hf' : IsStrictNormalCrossings s' f' := hf.of_isPullback hX
  obtain ⟨n, hn0, hn, c, hc, hsec⟩ := exists_kummer_hasSections_of_chart hU hY V hV e hf hYe x hy
  let I := {i | x.imagePoint ∈ W.zeroLocus {f i}}
  let ψ : A ⟶ A' := Spec.preimage (g.strictLocalizationMap y)
  have hψ : Spec.map ψ = g.strictLocalizationMap y := Spec.map_preimage _
  let _ : Algebra A A' := ψ.hom.toAlgebra
  let κ : Spec (.of (relativeAbhyankarRing x f I n)) ⟶ Spec A := kummerMap x n
  let b (i : I) : A := toStrictLocalizationTop x (f i)
  let κ' : Spec (.of (KummerAlgebra n fun i ↦ algebraMap A A' (b i))) ⟶ Spec A' :=
    Spec.map (CommRingCat.ofHom (algebraMap A' _))
  obtain ⟨m, hm⟩ := isPullback_spec_kummerAlgebra (A := A) (E := A') n b
  have hm' : IsPullback m κ' κ (g.strictLocalizationMap y) := by
    rw [← hψ]
    exact hm
  -- `P ≅ U₁` and `P' ≅ U'₁`
  let U₁ := complementOpens x f
  let U₁' := complementOpens y f'
  let γ : P ≅ (U₁ : Scheme.{u}) := IsOpenImmersion.isoOfRangeEq a U₁.ι (by
    rw [ha, Scheme.Opens.range_ι])
  have hγ : γ.hom ≫ U₁.ι = a := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let γ' : P' ≅ (U₁' : Scheme.{u}) := IsOpenImmersion.isoOfRangeEq a' U₁'.ι (by
    rw [ha', Scheme.Opens.range_ι])
  have hγ' : γ'.hom ≫ U₁'.ι = a' := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  obtain ⟨l, hl⟩ := exists_isPullback_morphismRestrict κ U₁ γ.hom hγ
  obtain ⟨l', hl'⟩ := exists_isPullback_morphismRestrict κ' U₁' γ'.hom hγ'
  have hliso : IsIso l := hl.isIso_fst_of_isIso
  have hl'iso : IsIso l' := hl'.isIso_fst_of_isIso
  -- the Kummer covering of `P`
  let k : pullback κ a ⟶ P := pullback.snd κ a
  have hket : Etale k := MorphismProperty.of_isPullback (P := @Etale) hl (etale_kummerMap_restrict x n hn)
  have hκfin : IsFinite κ := by
    have : Algebra.IsIntegral A (relativeAbhyankarRing x f I n) := KummerAlgebra.isIntegral _ hn0
    have : Algebra.FiniteType A (relativeAbhyankarRing x f I n) := inferInstance
    have : Module.Finite A (relativeAbhyankarRing x f I n) := Algebra.IsIntegral.finite
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this)
  have hκsurj : Surjective κ := surjective_specMap_kummerAlgebra hn0
  have hkfin : IsFinite k := inferInstance
  have hksurj : Surjective k := inferInstance
  have hImem (i : ι) : y.imagePoint ∈ W'.zeroLocus {f' i} ↔ x.imagePoint ∈ W.zeroLocus {f i} := by
    rw [mem_zeroLocus_appTop_iff, ← Scheme.Hom.imagePoint_comp]
  have hξ : x.imagePoint ∈ ⋃ i, W.zeroLocus {f i} := by
    rw [← hYe]
    exact hy
  have hξ' : y.imagePoint ∈ ⋃ i, W'.zeroLocus {f' i} := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hξ
    exact Set.mem_iUnion.mpr ⟨i, (hImem i).mpr hi⟩
  have hK : ConnectedSpace ↥(pullback κ a) := by
    have h₁ : ConnectedSpace (kummerOpen x n) := connectedSpace_kummer_complement x n hf hξ hn0 hn
    exact (asIso l).hom.homeomorph.connectedSpace_iff.2 h₁
  have hK' : ConnectedSpace ↥(pullback κ' a') := by
    have h₁ := connectedSpace_kummer_of_eq y hf' hξ' I (Set.ext fun i ↦ (hImem i).symm) n
      (fun i ↦ algebraMap A A' (b i))
      (funext fun i ↦ strictLocalizationMap_toStrictLocalizationTop g y ψ hψ (f i)) hn0 fun i ↦ by
        have h₂ := (hn i).map ψ.hom
        rwa [map_natCast] at h₂
    exact (asIso l').hom.homeomorph.connectedSpace_iff.2 h₁
  -- the Kummer covering of `P'` is its base change
  let k' : pullback κ' a' ⟶ P' := pullback.snd κ' a'
  let β : pullback κ' a' ⟶ pullback κ a := pullback.lift (pullback.fst κ' a' ≫ m) (k' ≫ q) (by
    rw [Category.assoc, hm'.w, Category.assoc, hq, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hβ₁ : β ≫ pullback.fst κ a = pullback.fst κ' a' ≫ m := pullback.lift_fst _ _ _
  have hβ₂ : β ≫ k = k' ≫ q := pullback.lift_snd _ _ _
  have hsq : IsPullback β k' k q := by
    refine IsPullback.of_right (h₁₂ := pullback.fst κ a) (h₂₂ := a) (v₁₃ := κ) ?_ hβ₂
      (IsPullback.of_hasPullback κ a)
    rw [hβ₁, hq]
    exact (IsPullback.of_hasPullback κ' a').paste_horiz hm'
  -- `V` is trivial over the Kummer covering
  have hcr : γ.hom ≫ c = r := by
    rw [← cancel_mono U.ι, Category.assoc, hc, hr, ← Category.assoc, hγ]
  have hsec' : HasSections (pullback.snd (pullback.snd V.hom r) k) := by
    rw [hasSections_pullback_snd_iff]
    refine hsec.pullback_snd_of_comp l ?_
    rw [← Category.assoc, hl.w, Category.assoc, hcr]
  exact existsUnique_section_of_connected_cover (pullback.snd V.hom r) k hsq hsec' σ hσ

/-- The same at a point off `Y`: there `P` is the whole strict localization, and `V` is trivial. -/
theorem existsUnique_section_of_surjective (V : FEt (U : Scheme.{u})) {A A' : Type u} [CommRing A]
    [IsStrictlyHenselian A] [CommRing A'] [IsLocalRing A'] {P P' : Scheme.{u}} (a : P ⟶ Spec (.of A))
    (a' : P' ⟶ Spec (.of A')) [IsIso a] [IsIso a'] (q : P' ⟶ P) (r : P ⟶ (U : Scheme.{u}))
    (σ : P' ⟶ pullback V.hom r) (hσ : σ ≫ pullback.snd V.hom r = q) :
    ∃! τ : P ⟶ pullback V.hom r, τ ≫ pullback.snd V.hom r = 𝟙 P ∧ q ≫ τ = σ := by
  have hVfin : IsFinite V.hom := V.prop.1
  have hVet : Etale V.hom := V.prop.2
  have hA : ConnectedSpace ↥(Spec (.of A)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have hA' : ConnectedSpace ↥(Spec (.of A')) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A'))
  have hP : ConnectedSpace P := (asIso a).hom.homeomorph.connectedSpace_iff.2 hA
  have hP' : ConnectedSpace P' := (asIso a').hom.homeomorph.connectedSpace_iff.2 hA'
  let E : FEt (Spec (.of A)) := (FEt.pullback (inv a ≫ r)).obj V
  have hE : HasSections (pullback.snd V.hom (inv a ≫ r)) :=
    hasSections_of_isCompletelyDecomposed E
      (ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing A E)
  have hsec : HasSections (pullback.snd (pullback.snd V.hom r) (𝟙 P)) := by
    rw [hasSections_pullback_snd_iff]
    exact hE.pullback_snd_of_comp a (by rw [IsIso.hom_inv_id_assoc, Category.id_comp])
  have hsq : IsPullback q (𝟙 P') (𝟙 P) q := IsPullback.of_vert_isIso ⟨by simp⟩
  exact existsUnique_section_of_connected_cover (pullback.snd V.hom r) (𝟙 P) hsq hsec σ hσ

/-- XIII 2.4 1), case b), on a chart `e : W ⟶ X` in which the divisor has strictly normal crossings. -/
theorem isCohomologicallyProperLEZero_chart (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (V : FEt (U : Scheme.{u}))
    (hV : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsMaximalPointOf Set.univ (s (closedPoint Ω)) →
      haveI : Etale V.hom := V.prop.2
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V.hom)) Ω s)
    {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
    (hf : IsStrictNormalCrossings (e ≫ p) f) (hYe : e ⁻¹' Y = ⋃ i, W.zeroLocus {f i}) :
    haveI : Etale V.hom := V.prop.2
    IsCohomologicallyProperLEZero (e ≫ p) (pullback.snd U.ι e)
      ((etalePullback (pullback.fst U.ι e)).obj ((etaleYoneda _).obj (Scheme.Etale.mk V.hom))) := by
  have hVet : Etale V.hom := V.prop.2
  intro S' W' U' t s' g h i' hX hU'
  let j : pullback U.ι e ⟶ W := pullback.snd U.ι e
  -- the open subset of `W`
  have hj : Set.range j = (⨅ i, W.basicOpen (f i) : W.Opens) := by
    ext z
    have h₁ : z ∈ Set.range j ↔ e z ∈ U := by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      rfl
    have h₂ : e z ∈ U ↔ z ∉ e ⁻¹' Y := by
      rw [← SetLike.mem_coe, hU]
      rfl
    rw [h₁, h₂, hYe, Set.mem_iUnion, not_exists, Opens.coe_iInf, Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [Scheme.zeroLocus_singleton]
    exact not_not
  have hqc : QuasiCompact j := by
    have := quasiCompact_ι_iInf_basicOpen f
    have hc := IsOpenImmersion.isoOfRangeEq_hom_fac j (⨅ i, W.basicOpen (f i) : W.Opens).ι (by
      rw [hj, Scheme.Opens.range_ι])
    rw [← hc]
    infer_instance
  have hi' : IsOpenImmersion i' :=
    MorphismProperty.of_isPullback hU' (inferInstance : IsOpenImmersion j)
  have hr : Set.range i' = (⨅ i, W'.basicOpen (g.appTop (f i)) : W'.Opens) := by
    ext z
    have h₁ : z ∈ Set.range i' ↔ g z ∈ Set.range j := by
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨h w, by rw [← Scheme.Hom.comp_apply, hU'.w, Scheme.Hom.comp_apply]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨w', -, hw'⟩ := Scheme.exists_preimage_of_isPullback hU' w z hw
        exact ⟨w', hw'⟩
    rw [h₁, hj, Opens.coe_iInf, Opens.coe_iInf, Set.mem_iInter, Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [← Scheme.preimage_basicOpen_top]
    rfl
  refine Scheme.isIso_etaleBaseChangeMap_of_forall_bijective_of_quasiSeparated _ hU'
    fun Ω _ _ y ↦ ?_
  rw [Scheme.bijective_etaleSquareRestrict_iff]
  let x := y ≫ g
  let a : pullback x.fromSpecStrictLocalization j ⟶ Spec x.strictLocalization := pullback.fst _ _
  let a' : pullback y.fromSpecStrictLocalization i' ⟶ Spec y.strictLocalization := pullback.fst _ _
  let q := Scheme.strictLocalizationPullbackMap hU'.w y
  have hq : q ≫ a = a' ≫ g.strictLocalizationMap y := Scheme.strictLocalizationPullbackMap_fst hU'.w y
  let r : pullback x.fromSpecStrictLocalization j ⟶ (U : Scheme.{u}) :=
    pullback.snd _ _ ≫ pullback.fst U.ι e
  have hr' : r ≫ U.ι = a ≫ x.fromSpecStrictLocalization ≫ e := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    congr 1
    exact pullback.condition.symm
  have ha : Set.range a = complementOpens x f := by
    rw [Scheme.Pullback.range_fst, hj]
    rfl
  have ha' : Set.range a' = complementOpens y fun i ↦ g.appTop (f i) := by
    rw [Scheme.Pullback.range_fst, hr]
    rfl
  -- the sheaf is represented by the inverse image of `V`
  refine RestrictsBijectively.of_iso (G := (etaleYoneda _).obj
    ((Scheme.Etale.pullback r).obj (Scheme.Etale.mk V.hom)))
    ((etalePullbackYonedaIso r (Scheme.Etale.mk V.hom)).symm ≪≫
      ((etalePullbackComp (pullback.snd x.fromSpecStrictLocalization j) (pullback.fst U.ι e)).app
        ((etaleYoneda _).obj (Scheme.Etale.mk V.hom))).symm) ?_
  refine restrictsBijectively_etaleYoneda q _ fun σ hσ ↦ ?_
  by_cases hy : e x.imagePoint ∈ Y
  · exact existsUnique_section_at_point hU hY V hV e hf hYe hX y hy ha ha' hq r hr' σ hσ
  · -- off `Y`
    have hxU : x.imagePoint ∈ (⨅ i, W.basicOpen (f i) : W.Opens) := by
      rw [← SetLike.mem_coe, ← hj, Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      change e x.imagePoint ∈ (U : Set X)
      rw [hU]
      exact hy
    have hisoa : IsIso a := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Opens.ext ?_)
      refine Set.eq_univ_of_forall fun z ↦ ?_
      change z ∈ Set.range a
      rw [ha]
      exact fromSpecStrictLocalization_mem_opens x hxU z
    have hyU : y.imagePoint ∈ (⨅ i, W'.basicOpen (g.appTop (f i)) : W'.Opens) := by
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      intro i
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter] at hxU
      have h₁ := hxU i
      rw [Scheme.Hom.imagePoint_comp] at h₁
      rw [← Scheme.preimage_basicOpen_top]
      exact h₁
    have hisoa' : IsIso a' := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Opens.ext ?_)
      refine Set.eq_univ_of_forall fun z ↦ ?_
      change z ∈ Set.range a'
      rw [ha']
      exact fromSpecStrictLocalization_mem_opens y hyU z
    exact existsUnique_section_of_surjective V (A := x.strictLocalization) (A' := y.strictLocalization)
      a a' q r σ hσ

/-- **XIII 2.4 1), case b), for sheaves of sets**: let `Y` be the support of a divisor of `X` with normal
crossings relative to `S`, `U = X - Y` and `F` a locally constant constructible sheaf of sets on `U`,
tamely ramified along `Y` relative to `S`. Then `(F, i)` is cohomologically proper relative to `S` in
dimension `≤ 0`, for `i : U ⟶ X` the inclusion. `S` is arbitrary. -/
theorem isCohomologicallyProperLEZero_of_isTamelyRamifiedSheaf (hU : (U : Set X) = Yᶜ)
    (hY : IsNormalCrossingsSupport p Y) (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u))
    (hF : IsLocallyConstantConstructible F) (hFt : IsTamelyRamifiedSheaf p Y U F) :
    IsCohomologicallyProperLEZero p U.ι F := by
  obtain ⟨V, hVfin, ⟨eV⟩⟩ := hF.exists_etaleYoneda_iso
  have hVet : Etale V.hom := V.prop
  let V' : FEt (U : Scheme.{u}) := MorphismProperty.Over.mk ⊤ V.hom ⟨hVfin, hVet⟩
  have hV (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
      (_ : IsMaximalPointOf Set.univ (s (closedPoint Ω))) :
      IsTamelyRamifiedSheafAt p Y U ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V'.hom)) Ω s :=
    (hFt Ω s).of_iso eV.symm
  have hY' := hY
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY'
  have hsurj (x : X) : ∃ a w, e a w = x := by
    obtain ⟨a, w, hw⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x : x ∈ ⋃ a, Set.range (e a))
    exact ⟨a, w, hw⟩
  rw [isCohomologicallyProperLEZero_iff_of_etale_cover e hsurj]
  intro a
  have := he a
  obtain ⟨ι, _, f, hf, hYa⟩ := hloc a
  exact (isCohomologicallyProperLEZero_chart hU hY V' hV (e a) hf hYa).of_iso
    ((etalePullback (pullback.fst U.ι (e a))).mapIso eV)

/-- **XIII 2.4 1) for sheaves of sets**, over every base `S`. -/
theorem tameBaseChangeStatement : TameBaseChangeStatement.{u} := by
  intro X S p Y U hY hU F hF
  rcases hF with hF | ⟨hF, hFt⟩
  · exact isCohomologicallyProperLEZero_of_isLocallyInverseImageFromBase Y U hY hU F hF
  · exact isCohomologicallyProperLEZero_of_isTamelyRamifiedSheaf hU hY F hF hFt

end Section

end SGA.SGA1.ExposeXIII
