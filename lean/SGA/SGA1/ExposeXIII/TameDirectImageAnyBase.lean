/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.NormalCrossingsAnyBase
import SGA.SGA1.ExposeXIII.TameAboveMaximalPoints
import SGA.SGA1.ExposeXIII.TameFibrewise
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TamePushforwardLocallyConstant

/-!
# SGA 1, Exposé XIII, 2.8 for tame sheaves of sets, over any base

Let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to `S`, and `F` a locally constant constructible
sheaf of sets on `U`, tamely ramified relative to `S`. The base `S` is any scheme.

* `isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf_of_smooth`: **XIII 2.8** for sheaves of sets. The direct image of `F` on `S` is
  locally constant with finite values, and `F` is cohomologically proper relative to `S` in dimension `≤ 0`.

Tools:

* `IsTamelyRamifiedSheaf.of_isPullback`: tameness is kept by a change of base.
* `isTameAboveMaximalPoints_of_isPullback`: tameness goes down to a model over `S₀`, above the points of `S₀` which come from `S`.
* `mem_range_specMap_of_isMaximalPointOf`: if `R ⟶ R'` is injective, every maximal point of `Spec R` comes from `Spec R'` (Stacks 00FK).

The proof. On an affine part `Spec A` of `S`, the divisor comes from a noetherian ring `B ⊆ A` (`exists_normalCrossings_noetherianModel`). The étale
covering `V` of `U` which represents `F` comes from a finite stage `B' ⊆ A` (Stacks 01ZM). Its model is tame: above the maximal points of `Spec B'`,
which all come from `Spec A` because `B' ⊆ A`, it is the inverse image of `V`. So 2.3 a), in the form `isTamelyRamifiedSheaf_of_isTameAboveMaximalPoints`,
makes it tame everywhere. Then the noetherian 2.8 applies at the stage `B'`, and the direct image commutes with the change of base `Spec A ⟶ Spec B'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etalePushforward IsLocallyConstantFiniteSheaf etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Points

/-- **Stacks 00FK**: if `φ : R ⟶ R'` is injective, every maximal point of `Spec R` (a minimal prime of `R`) is the image of a point of `Spec R'`. -/
lemma mem_range_specMap_of_isMaximalPointOf {R R' : CommRingCat.{u}} (φ : R ⟶ R') (hφ : Function.Injective φ.hom) (s : Spec R)
    (hs : IsMaximalPointOf Set.univ s) : s ∈ Set.range (Spec.map φ) := by
  have hmin : s.asIdeal ∈ minimalPrimes R := by
    refine ⟨⟨s.isPrime, bot_le⟩, fun q hq hle ↦ ?_⟩
    have h₁ : (⟨q, hq.1⟩ : PrimeSpectrum R) ⤳ s := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h₂ : (⟨q, hq.1⟩ : PrimeSpectrum R) = s := hs.2 _ trivial h₁
    rw [← h₂]
  obtain ⟨P, hP, hPs⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hφ _ hmin
  exact ⟨⟨P, hP⟩, PrimeSpectrum.ext hPs⟩

end Points

section Tame

variable {X S X₁ S₁ : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} {t : S₁ ⟶ S} {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S₁}
  (sq : IsPullback g p₁ p t) (hY : IsNormalCrossingsSupport p Y)

include sq hY in
/-- XIII 2.1.5 for a change of base: let `X₁ = X ×_S S₁`. The inverse image on `X₁` of a sheaf on `U` which is tame relative to `S` is tame relative
to `S₁`. -/
theorem IsTamelyRamifiedSheaf.of_isPullback {U₁ : X₁.Opens} (c : (U₁ : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U₁.ι ≫ g)
    {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hA : IsTamelyRamifiedSheaf p Y U A) :
    IsTamelyRamifiedSheaf p₁ (g ⁻¹' Y) U₁ ((etalePullback c).obj A) := by
  have w : (𝟙 X₁ ≫ g) ≫ p = (𝟙 X₁ ≫ p₁) ≫ t := by rw [Category.id_comp, Category.id_comp, sq.w]
  have hY₁ : IsNormalCrossingsSupport (𝟙 X₁ ≫ p₁) (g ⁻¹' Y) := by
    rw [Category.id_comp]
    exact hY.of_isPullback sq
  have h := IsTamelyRamifiedSheaf.of_flat (fun Ω _ _ s y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2)
    (fun Ω _ _ s y hy ↦ normalCrossingsLocalRingStatement (𝟙 X₁ ≫ p₁) (g ⁻¹' Y) hY₁ Ω s y hy.1 hy.2) hA w
    (fun Ω _ _ s ↦ flat_changeOfBaseFibreMap sq (𝟙 X₁) w s) (Y' := g ⁻¹' Y) (by rw [Category.id_comp]) c
    (by rw [hc, Category.id_comp])
  exact h.congr (Category.id_comp p₁) rfl

include sq hY in
/-- **Tameness goes down to a model.** Let `X₁ = X ×_S S₁`, and suppose that every maximal point of `S` comes from `S₁`. If the inverse image of a sheaf
`A` on `U` is tame relative to `S₁`, then `A` is tame above the maximal points of `S` (`IsTameAboveMaximalPoints`). So it is tame relative to `S`
(`isTamelyRamifiedSheaf_of_isTameAboveMaximalPoints`). -/
theorem isTameAboveMaximalPoints_of_isPullback (ht : ∀ s : S, IsMaximalPointOf Set.univ s → s ∈ Set.range t)
    {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hA : IsTamelyRamifiedSheaf p₁ (g ⁻¹' Y) (g ⁻¹ᵁ U) ((etalePullback (g ∣_ U)).obj A)) :
    IsTameAboveMaximalPoints p Y U A := by
  intro k _ s hs
  obtain ⟨a, ha⟩ := ht _ hs
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := s) (g := t) (closedPoint k) a ha.symm
  -- a geometric point of `Spec k ×_S S₁`
  let P := pullback s t
  let K := AlgebraicClosure (P.residueField z)
  let γ : Spec (.of K) ⟶ P := Spec.map (CommRingCat.ofHom (algebraMap (P.residueField z) K)) ≫ P.fromSpecResidueField z
  let φ : k →+* K := (Spec.preimage (γ ≫ pullback.fst s t)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = γ ≫ pullback.fst s t := Spec.map_preimage _
  refine ⟨K, inferInstance, inferInstance, φ, ?_⟩
  have h₁ : Spec.map (CommRingCat.ofHom φ) ≫ s = (γ ≫ pullback.snd s t) ≫ t := by
    rw [hφ]
    simp only [γ, Category.assoc, pullback.condition]
  rw [h₁]
  have hY₁ := hY.of_isPullback sq
  exact isTamelyRamifiedSheafAt_of_isPullback sq (γ ≫ pullback.snd s t)
    (fun y hy ↦ normalCrossingsLocalRingStatement p Y hY K _ y hy.1 hy.2)
    (fun y hy ↦ normalCrossingsLocalRingStatement p₁ (g ⁻¹' Y) hY₁ K _ y hy.1 hy.2) (hA K _)

end Tame

section Model

variable {S₀ S₁ X₀ X₁ : Scheme.{u}} {f₀ : X₀ ⟶ S₀} [IsProper f₀] [Smooth f₀] [IsLocallyNoetherian S₀] {U₀ : X₀.Opens}
  (hY₀ : IsNormalCrossingsSupport f₀ (U₀ : Set X₀)ᶜ) {t : S₁ ⟶ S₀} {g : X₁ ⟶ X₀} {f₁ : X₁ ⟶ S₁} (sq : IsPullback g f₁ f₀ t)

include hY₀ sq in
/-- **2.8 from a noetherian model.** Let `S₀` be locally noetherian, `f₀ : X₀ ⟶ S₀` proper and smooth, `U₀` the complement of a divisor with normal
crossings, `X₁ = X₀ ×_{S₀} S₁` and `U₁` the inverse image of `U₀`. Suppose that every maximal point of `S₀` comes from `S₁`. Let `F₁` on `U₁` be the
inverse image of a locally constant constructible sheaf `F₀` on `U₀`, and tame relative to `S₁`. Then the direct image of `F₁` on `S₁` is locally
constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_tameModel (ht : ∀ s : S₀, IsMaximalPointOf Set.univ s → s ∈ Set.range t)
    {U₁ : X₁.Opens} (hU₁ : g ⁻¹ᵁ U₀ = U₁) {F₀ : Sheaf (U₀ : Scheme.{u}).smallEtaleTopology (Type u)} (hF₀ : IsLocallyConstantConstructible F₀)
    {c : (U₁ : Scheme.{u}) ⟶ U₀} (hc : c ≫ U₀.ι = U₁.ι ≫ g) {F₁ : Sheaf (U₁ : Scheme.{u}).smallEtaleTopology (Type u)}
    (e : F₁ ≅ (etalePullback c).obj F₀) (hF₁ : IsTamelyRamifiedSheaf f₁ (U₁ : Set X₁)ᶜ U₁ F₁) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U₁.ι ≫ f₁)).obj F₁) := by
  subst hU₁
  have hcg : c = g ∣_ U₀ := by
    rw [← cancel_mono U₀.ι, hc, morphismRestrict_ι]
  subst hcg
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hq : QuasiCompact U₀.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY₀
  -- `F₀` is tame
  have hA : IsTamelyRamifiedSheaf f₁ (g ⁻¹' (U₀ : Set X₀)ᶜ) (g ⁻¹ᵁ U₀) ((etalePullback (g ∣_ U₀)).obj F₀) :=
    (hF₁.of_iso e).congr rfl rfl
  have hF₀t : IsTamelyRamifiedSheaf f₀ (U₀ : Set X₀)ᶜ U₀ F₀ :=
    isTamelyRamifiedSheaf_of_isTameAboveMaximalPoints hY₀ (compl_compl _).symm hF₀ (isTameAboveMaximalPoints_of_isPullback sq hY₀ ht hA)
  -- 2.8 over the noetherian base, and the change of base
  have hg₀ : (U₀.ι ≫ f₀).IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base (U₀.ι ≫ f₀)).isLocallyZeroAcyclic
  obtain ⟨h₀, hcp⟩ := isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf f₀ hY₀ hF₀ hF₀t hg₀
  have he : IsPullback (g ∣_ U₀) ((g ⁻¹ᵁ U₀).ι ≫ f₁) (U₀.ι ≫ f₀) t := (isPullback_morphismRestrict g U₀).paste_vert sq
  have hiso : IsIso ((etaleBaseChangeMap he.w).app F₀) := hcp.isIso_etaleBaseChangeMap he
  exact (h₀.etalePullback t).of_iso (asIso ((etaleBaseChangeMap he.w).app F₀) ≪≫ (etalePushforward _).mapIso e.symm)

end Model

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f] {U : X.Opens}
  (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)

include hY in
/-- 2.8 for a tame sheaf of sets, over an affine base. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf_of_affine {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hF : IsLocallyConstantConstructible F) (hFt : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U F) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj F) := by
  classical
  have hq : QuasiCompact U.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hUc : IsCompact (U : Set X) := isCompact_iff_compactSpace.2 (QuasiCompact.compactSpace_of_compactSpace U.ι)
  obtain ⟨B, X₀, f₀, U₀, e, hf₁, hf₂, hU₀, hY₀, hsq, rfl⟩ := exists_normalCrossings_noetherianModel ℤ A f hUc hY
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hq₀ : QuasiCompact U₀.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY₀
  -- `U` is the limit of the `U₀ ×_B B'`, for the finitely generated subrings `B ⊆ B' ⊆ A`
  let E := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let c := Algebra.FGSubalgebra.specCone ℤ A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  let j₀ : (Algebra.FGSubalgebra ℤ A)ᵒᵖ := op B
  let p : (U₀ : Scheme.{u}) ⟶ E.obj j₀ := U₀.ι ≫ f₀
  have he : IsPullback (e ∣_ U₀) ((e ⁻¹ᵁ U₀).ι ≫ f) p (c.π.app j₀) := (isPullback_morphismRestrict e U₀).paste_vert hsq
  have hpqc : QuasiCompact p := by
    have h₁ : QuasiCompact f₀ := inferInstance
    exact inferInstanceAs (QuasiCompact (U₀.ι ≫ f₀))
  have hpqs : QuasiSeparated p := by
    have h₁ : QuasiSeparated U₀.ι := inferInstance
    have h₂ : QuasiSeparated f₀ := inferInstance
    exact inferInstanceAs (QuasiSeparated (U₀.ι ≫ f₀))
  have hD₁ (k : Over j₀) : CompactSpace ((Scheme.baseChangeDiagramOver E p).obj k) := Scheme.compactSpace_baseChangeDiagram p k
  have hD₂ (k : Over j₀) : QuasiSeparatedSpace ((Scheme.baseChangeDiagramOver E p).obj k) :=
    Scheme.quasiSeparatedSpace_baseChangeDiagram p k
  -- the covering which represents `F` comes from a finite stage `k`
  obtain ⟨V, hVfin, ⟨eV⟩⟩ := hF.exists_etaleYoneda_iso
  have hVet : Etale V.hom := V.prop
  obtain ⟨k, Yk, qk, e₁, hqf, hqe, hpb⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_isFinite_of_etale (Scheme.isLimitBaseChangeConeOver hc he) V.hom
  -- the model at the stage `k`
  let σ : E.obj k.left ⟶ E.obj j₀ := E.map k.hom
  have hsqk : IsPullback (pullback.fst f₀ σ) (pullback.snd f₀ σ) f₀ σ := .of_hasPullback f₀ σ
  have hpk : IsProper (pullback.snd f₀ σ) := MorphismProperty.pullback_snd _ _ hf₁
  have hsk : Smooth (pullback.snd f₀ σ) := MorphismProperty.pullback_snd _ _ hf₂
  let Uk : (pullback f₀ σ).Opens := pullback.fst f₀ σ ⁻¹ᵁ U₀
  have hYk : IsNormalCrossingsSupport (pullback.snd f₀ σ) (Uk : Set ↥(pullback f₀ σ))ᶜ := hY₀.of_isPullback hsqk
  have hUk : IsPullback (pullback.fst f₀ σ ∣_ U₀) (Uk.ι ≫ pullback.snd f₀ σ) p σ :=
    (isPullback_morphismRestrict _ U₀).paste_vert hsqk
  let θ : (Uk : Scheme.{u}) ≅ pullback p σ := hUk.isoPullback
  -- the change of base from the stage `k` to `A`
  let g : X ⟶ pullback f₀ σ := pullback.lift e (f ≫ c.π.app k.left) (by rw [Category.assoc, c.w k.hom]; exact hsq.w)
  have hg₁ : g ≫ pullback.fst f₀ σ = e := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd f₀ σ = f ≫ c.π.app k.left := pullback.lift_snd _ _ _
  have sq : IsPullback g f (pullback.snd f₀ σ) (c.π.app k.left) := by
    refine IsPullback.of_right ?_ hg₂ hsqk
    rw [hg₁, c.w k.hom]
    exact hsq
  have ht : ∀ s : E.obj k.left, IsMaximalPointOf Set.univ s → s ∈ Set.range (c.π.app k.left) :=
    fun s hs ↦ mem_range_specMap_of_isMaximalPointOf _ Subtype.val_injective s hs
  have hU₁ : g ⁻¹ᵁ Uk = e ⁻¹ᵁ U₀ := by
    ext x
    change pullback.fst f₀ σ (g x) ∈ U₀ ↔ e x ∈ U₀
    rw [← Scheme.Hom.comp_apply, hg₁]
  -- the map `U ⟶ Uk`
  have hrange : Set.range ((e ⁻¹ᵁ U₀).ι ≫ g) ⊆ Set.range Uk.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change pullback.fst f₀ σ (((e ⁻¹ᵁ U₀).ι ≫ g) x) ∈ U₀
    rw [← Scheme.Hom.comp_apply, Category.assoc, hg₁]
    exact x.2
  let cU : ((e ⁻¹ᵁ U₀ : X.Opens) : Scheme.{u}) ⟶ Uk := IsOpenImmersion.lift Uk.ι _ hrange
  have hcU : cU ≫ Uk.ι = (e ⁻¹ᵁ U₀).ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hθ₁ : θ.hom ≫ pullback.fst p σ = pullback.fst f₀ σ ∣_ U₀ := hUk.isoPullback_hom_fst
  have hθ₂ : θ.hom ≫ pullback.snd p σ = Uk.ι ≫ pullback.snd f₀ σ := hUk.isoPullback_hom_snd
  have hcθ : cU ≫ θ.hom = (Scheme.baseChangeConeOver (E := E) (c := c) he).π.app k := by
    rw [Scheme.baseChangeConeOver_π_app]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simp only [Category.assoc]
      rw [hθ₁, ← cancel_mono U₀.ι]
      simp only [Category.assoc, morphismRestrict_ι]
      rw [reassoc_of% hcU, hg₁]
    · rw [pullback.lift_snd]
      simp only [Category.assoc]
      rw [hθ₂, reassoc_of% hcU, hg₂]
  -- the model of `F` at the stage `k`
  have hWf : IsFinite (qk ≫ θ.inv) := inferInstance
  have hWe : Etale (qk ≫ θ.inv) := inferInstance
  let W₀ : (Uk : Scheme.{u}).Etale := Scheme.Etale.mk (qk ≫ θ.inv)
  have hW₀ : IsFinite W₀.hom := hWf
  let F₀ := (Scheme.etaleYoneda (Uk : Scheme.{u})).obj W₀
  have hF₀ : IsLocallyConstantConstructible F₀ := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda W₀
  -- `V` is the inverse image of `W₀`
  have hpb' : IsPullback e₁ V.hom W₀.hom cU := by
    have h₁ : IsPullback (e₁ ≫ 𝟙 Yk) V.hom qk (cU ≫ θ.hom) := by rw [Category.comp_id, hcθ]; exact hpb
    have h₂ : IsPullback (𝟙 Yk) (qk ≫ θ.inv) qk θ.hom := IsPullback.of_horiz_isIso ⟨by simp⟩
    have hw : e₁ ≫ qk = V.hom ≫ cU ≫ θ.hom := by rw [hcθ]; exact hpb.w
    refine IsPullback.of_right h₁ ?_ h₂
    change e₁ ≫ qk ≫ θ.inv = V.hom ≫ cU
    rw [← Category.assoc, hw]
    simp
  let iV : V ≅ (Scheme.Etale.pullback cU).obj W₀ :=
    MorphismProperty.Over.isoMk hpb'.isoPullback hpb'.isoPullback_hom_snd
  let eF : F ≅ (etalePullback cU).obj F₀ :=
    eV.symm ≪≫ (Scheme.etaleYoneda _).mapIso iV ≪≫ (Scheme.etalePullbackYonedaIso cU W₀).symm
  have hkN : IsLocallyNoetherian (E.obj k.left) := by
    have : IsNoetherianRing k.left.unop.1 := inferInstance
    exact inferInstanceAs (IsLocallyNoetherian (Spec (.of k.left.unop.1)))
  exact isLocallyConstantFiniteSheaf_pushforward_of_tameModel hYk sq ht hU₁ hF₀ hcU eF hFt

end Affine

section Any

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)

include hY in
/-- **XIII 2.8** for sheaves of sets, over any base: let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative
to `S`, and `F` a locally constant constructible sheaf of sets on `U`, tamely ramified relative to `S`. Then the direct image of `F` on `S` is locally
constant with finite values, and `F` is cohomologically proper relative to `S` in dimension `≤ 0`.

How this differs from SGA: SGA asks `f` to be proper of finite presentation and `U ⟶ S` to be locally `0`-acyclic. Here `f` is smooth, which makes
`U ⟶ S` locally `0`-acyclic. (Over a locally noetherian base, SGA's form is `isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf`.) -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf_of_smooth {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hF : IsLocallyConstantConstructible F) (hFt : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U F) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj F) ∧ IsCohomologicallyProperLEZero (𝟙 S) (U.ι ≫ f) F := by
  have hcp := isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm F hF hFt
  have hg : (U.ι ≫ f).IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base (U.ι ≫ f)).isLocallyZeroAcyclic
  refine ⟨isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg fun s ↦ ?_, hcp⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let q : pullback f j ⟶ X := pullback.fst f j
  let f' : pullback f j ⟶ Spec (.of Γ(S, V)) := pullback.snd f j
  have hsq : IsPullback q f' f j := .of_hasPullback f j
  have hY' : IsNormalCrossingsSupport f' ((q ⁻¹ᵁ U : (pullback f j).Opens) : Set ↥(pullback f j))ᶜ := hY.of_isPullback hsq
  have hsq' : IsPullback (q ∣_ U) ((q ⁻¹ᵁ U).ι ≫ f') (U.ι ≫ f) j := (isPullback_morphismRestrict q U).paste_vert hsq
  have hiso : IsIso ((etaleBaseChangeMap hsq'.w).app F) := hcp.isIso_etaleBaseChangeMap hsq'
  have hFt' : IsTamelyRamifiedSheaf f' ((q ⁻¹ᵁ U : (pullback f j).Opens) : Set ↥(pullback f j))ᶜ (q ⁻¹ᵁ U) ((etalePullback (q ∣_ U)).obj F) :=
    IsTamelyRamifiedSheaf.of_isPullback hsq hY (q ∣_ U) (morphismRestrict_ι q U) hFt
  have h₁ := isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf_of_affine f' hY' (hF.etalePullback _) hFt'
  refine ⟨_, j, inferInstance, ?_, (h₁.of_iso (asIso ((etaleBaseChangeMap hsq'.w).app F)).symm).isConstructibleSheaf⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

end Any

end SGA.SGA1.ExposeXIII
