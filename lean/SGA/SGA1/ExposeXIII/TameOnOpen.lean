/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameSpread

/-!
# SGA 1, Exposé XIII, 2.1.1: tame sheaves, for an open immersion

The definition of a tame sheaf is stated for an open subset of `X`. Here it is used for an open immersion `i : U ⟶ X`.

* `IsTameOn`: the definition.
* `IsTameOn.of_weaklyEtale`: tameness passes to schemes weakly étale over `X`.
* `IsTameOn.isTameNear`: a tame sheaf is tame near every geometric point of a chart.
* `exists_isTameOn_nbhd`: a sheaf on `U ×_X V`, with `V` an étale neighbourhood of a point of the divisor, whose inverse image on `Ū`
  is tame, is tame over a smaller neighbourhood.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Def

variable {X S U : Scheme.{u}}

/-- XIII 2.1.1 for an open immersion `i : U ⟶ X`: a sheaf on `U` is tamely ramified along `Y` relative to `S`. -/
def IsTameOn (p : X ⟶ S) (Y : Set X) (i : U ⟶ X) [IsOpenImmersion i] (A : Sheaf U.smallEtaleTopology (Type u)) : Prop :=
  IsTamelyRamifiedSheaf p Y i.opensRange ((etalePullback i.isoOpensRange.inv).obj A)

variable {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i]

lemma IsTameOn.of_iso {A B : Sheaf U.smallEtaleTopology (Type u)} (e : A ≅ B) (h : IsTameOn p Y i A) : IsTameOn p Y i B :=
  IsTamelyRamifiedSheaf.of_iso ((etalePullback _).mapIso e) h

/-- A tame sheaf stays tame on a scheme weakly étale over `X`, if the local rings at the maximal points of the divisor are discrete
valuation rings. -/
theorem IsTamelyRamifiedSheaf.of_weaklyEtale_of_isDiscreteValuationRing {U : X.Opens}
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTamelyRamifiedSheaf p Y U A) {X₁ : Scheme.{u}} (e : X₁ ⟶ X) [WeaklyEtale e] {U₁ : X₁.Opens}
    (c : (U₁ : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U₁.ι ≫ e) :
    IsTamelyRamifiedSheaf (e ≫ p) (e ⁻¹' Y) U₁ ((etalePullback c).obj A) := by
  obtain ⟨V, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hA
  let V' := (Scheme.Etale.pullback c).obj (fEtToEtale V)
  let eV' : (Scheme.etaleYoneda _).obj V' ≅ (etalePullback c).obj A :=
    (Scheme.etalePullbackYonedaIso c (fEtToEtale V)).symm ≪≫ (etalePullback c).mapIso eV
  intro Ω _ _ s
  exact (IsTamelyRamifiedSheafAt.of_weaklyEtale p e rfl c hc (fEtToEtale V) V' (IsPullback.of_hasPullback V.hom c)
    (fun y hy ↦ hdvr Ω s y hy) ((hAt Ω s).of_iso eV.symm)).of_iso eV'

/-- A tame sheaf stays tame on a scheme weakly étale over `X`. -/
theorem IsTameOn.of_weaklyEtale (hY : IsNormalCrossingsSupport p Y) {A : Sheaf U.smallEtaleTopology (Type u)}
    (hA : IsLocallyConstantConstructible A) (h : IsTameOn p Y i A) {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [WeaklyEtale e]
    (i₁ : U₁ ⟶ X₁) [IsOpenImmersion i₁] (c : U₁ ⟶ U) (hc : c ≫ i = i₁ ≫ e) : IsTameOn (e ≫ p) (e ⁻¹' Y) i₁ ((etalePullback c).obj A) := by
  let c' : (i₁.opensRange : Scheme.{u}) ⟶ (i.opensRange : Scheme.{u}) := i₁.isoOpensRange.inv ≫ c ≫ i.isoOpensRange.hom
  have hc' : c' ≫ i.opensRange.ι = i₁.opensRange.ι ≫ e := by
    have h₁ : i.isoOpensRange.hom ≫ i.opensRange.ι = i := by simp
    have h₂ : i₁.isoOpensRange.inv ≫ i₁ = i₁.opensRange.ι := by simp
    calc c' ≫ i.opensRange.ι = i₁.isoOpensRange.inv ≫ c ≫ i.isoOpensRange.hom ≫ i.opensRange.ι := by
          simp only [c', Category.assoc]
      _ = i₁.isoOpensRange.inv ≫ i₁ ≫ e := by rw [h₁, hc]
      _ = _ := by rw [← Category.assoc, h₂]
  have h₃ := IsTamelyRamifiedSheaf.of_weaklyEtale hY (hA.etalePullback i.isoOpensRange.inv) h e c' hc'
  refine h₃.of_iso (etalePullbackSquareIso ?_ A)
  simp only [c', Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For an open subset, the two definitions agree on the sheaves considered here. -/
lemma isTameOn_ι {U : X.Opens} (hY : IsNormalCrossingsSupport p Y) {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hA : IsLocallyConstantConstructible A) (h : IsTamelyRamifiedSheaf p Y U A) : IsTameOn p Y U.ι A := by
  have h₁ : IsTamelyRamifiedSheaf (𝟙 X ≫ p) ((𝟙 X : X ⟶ X) ⁻¹' Y) U.ι.opensRange ((etalePullback U.ι.isoOpensRange.inv).obj A) :=
    IsTamelyRamifiedSheaf.of_weaklyEtale hY hA h (𝟙 X) U.ι.isoOpensRange.inv (by rw [Category.comp_id]; simp)
  exact h₁.congr (Category.id_comp p) (by ext; rfl)

/-- A tame sheaf is tame near every geometric point of a chart. -/
theorem IsTameOn.isTameNear (hY : IsNormalCrossingsSupport p Y) {A : Sheaf U.smallEtaleTopology (Type u)}
    (hA : IsLocallyConstantConstructible A) (h : IsTameOn p Y i A) {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type}
    {f : ι → Γ(W, ⊤)} (hYe : e ⁻¹' Y = ⋃ j, W.zeroLocus {f j}) {U₁ : Scheme.{u}} {i₁ : U₁ ⟶ W} [IsOpenImmersion i₁]
    (hi : Set.range i₁ = (⨅ j, W.basicOpen (f j) : W.Opens)) (c : U₁ ⟶ U) (hc : c ≫ i = i₁ ≫ e) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W) : IsTameNear ξ (e ≫ p) hi ((etalePullback c).obj A) := by
  have h₁ : i.isoOpensRange.hom ≫ i.opensRange.ι = i := by simp
  have h₂ := isTameNear_of_isTamelyRamifiedSheaf hY (hA.etalePullback i.isoOpensRange.inv) h e hYe hi (c ≫ i.isoOpensRange.hom)
    (by rw [Category.assoc, h₁, hc]) ξ
  have h₃ : (c ≫ i.isoOpensRange.hom) ≫ i.isoOpensRange.inv = c := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact h₂.of_iso ((Scheme.etalePullbackComp _ _).app A ≪≫ eqToIso (by rw [h₃]))

end Def

section Nbhd

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {i : U ⟶ X} [IsOpenImmersion i] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The map from `Spec 𝒪^{sh}` to an étale neighbourhood, on the strict localization of the neighbourhood. -/
lemma strictLocalizationMap_etaleNbhdHom (V : X.Etale) (ξ₀ : Spec (.of Ω) ⟶ V.left) :
    V.hom.strictLocalizationMap ξ₀ ≫ (ξ₀ ≫ V.hom).etaleNbhdHom V (Over.homMk ξ₀ rfl) = ξ₀.fromSpecStrictLocalization := by
  let v : (Scheme.pointSmallEtale (ξ₀ ≫ V.hom)).fiber.obj V := Over.homMk ξ₀ rfl
  rw [← Scheme.Hom.etaleNbhdHom_pullback_fst]
  let δ : V.left ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hδ₁ : δ ≫ pullback.fst V.hom V.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have hδ₂ : δ ≫ pullback.snd V.hom V.hom = 𝟙 _ := pullback.lift_snd _ _ _
  have h₁ : ξ₀.etaleNbhdHom ((Scheme.Etale.pullback V.hom).obj V) ((Scheme.pointSmallEtaleFiberHom V.hom ξ₀).app V v) =
      ξ₀.fromSpecStrictLocalization ≫ δ := by
    refine ξ₀.etaleNbhdHom_eq (V := (Scheme.Etale.pullback V.hom).obj V) (ξ₀.fromSpecStrictLocalization ≫ δ) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hδ₂).trans (Category.comp_id _))
    · apply pullback.hom_ext
      · simp [Scheme.pointSmallEtaleFiberHom, v, δ]
      · simp [Scheme.pointSmallEtaleFiberHom, v, δ]
  rw [h₁, Category.assoc, hδ₁, Category.comp_id]

include hf in
/-- A sheaf on `U ×_X W`, with `W` étale over `X`, whose inverse image on `Ū` is tame, is tame near the point of `W`. -/
theorem isTameNear_of_nbhd {W : Scheme.{u}} (v : W ⟶ X) [Etale v] (ξ₀ : Spec (.of Ω) ⟶ W)
    (hiV : Set.range (pullback.fst v i) = (⨅ j, W.basicOpen (pullbackFunctions v f j) : W.Opens))
    {A : Sheaf (pullback v i).smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    {π : (complementOpens (ξ₀ ≫ v) f : Scheme.{u}) ⟶ pullback v i}
    (hπ : π ≫ pullback.fst v i =
      (complementOpens (ξ₀ ≫ v) f).ι ≫ (ξ₀ ≫ v).etaleNbhdHom (Scheme.Etale.mk v) (Over.homMk ξ₀ rfl))
    (h : IsTamelyRamifiedSheaf ((ξ₀ ≫ v).fromSpecStrictLocalization ≫ p)
      ((ξ₀ ≫ v).fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j}) (complementOpens (ξ₀ ≫ v) f) ((etalePullback π).obj A)) :
    IsTameNear ξ₀ (v ≫ p) hiV A := by
  let σ := complementMap v ξ₀ f
  have hσ : σ ≫ (complementOpens (ξ₀ ≫ v) f).ι =
    (complementOpens ξ₀ (pullbackFunctions v f)).ι ≫ v.strictLocalizationMap ξ₀ := complementMap_ι v ξ₀ f
  have hiso : IsIso (v.strictLocalizationMap ξ₀) := Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale v ξ₀
  have h₁ := IsTamelyRamifiedSheaf.of_weaklyEtale_of_isDiscreteValuationRing
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization (ξ₀ ≫ v) hf Ω' s y hy) (hA.etalePullback π) h
    (v.strictLocalizationMap ξ₀) σ hσ
  have h₂ : σ ≫ π = complementToOpen ξ₀ hiV := by
    have h₃ : v.strictLocalizationMap ξ₀ ≫ (ξ₀ ≫ v).etaleNbhdHom (Scheme.Etale.mk v) (Over.homMk ξ₀ rfl) =
      ξ₀.fromSpecStrictLocalization := strictLocalizationMap_etaleNbhdHom (Scheme.Etale.mk v) ξ₀
    rw [← cancel_mono (pullback.fst v i), Category.assoc, hπ, reassoc_of% hσ, h₃, complementToOpen_comp]
  refine (h₁.congr ?_ ?_).of_iso ((Scheme.etalePullbackComp σ π).app A ≪≫ eqToIso (by rw [h₂]))
  · rw [← Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Category.assoc]
  · ext z
    have h₃ : (ξ₀ ≫ v).fromSpecStrictLocalization (v.strictLocalizationMap ξ₀ z) = v (ξ₀.fromSpecStrictLocalization z) := by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Scheme.Hom.comp_apply]
    change (ξ₀ ≫ v).fromSpecStrictLocalization (v.strictLocalizationMap ξ₀ z) ∈ ⋃ j, X.zeroLocus {f j} ↔
      ξ₀.fromSpecStrictLocalization z ∈ ⋃ j, W.zeroLocus {pullbackFunctions v f j}
    rw [h₃, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) _).symm

end Nbhd

end SGA.SGA1.ExposeXIII
