/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TameBaseChangeR1
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase

/-!
# SGA 1, Exposé XIII, §2: tameness near a point, for any sheaf of sets

The files on case b) of XIII 2.4 say how tameness passes to étale neighbourhoods, for locally constant sheaves of finite sets. Case a)
needs the same for every sheaf of sets. The proofs use `IsTamelyRamifiedSheaf.of_flat`.

* `IsTamelyRamifiedSheaf.of_weaklyEtale_map`: a tame sheaf stays tame on a scheme weakly étale over `X`.
* `IsTameOn.isTameNear_sheaf`: a tame sheaf is tame near every geometric point of a chart.
* `IsTameNear.of_etale`: tameness near a point does not change when `X` is replaced by a scheme étale over `X`.
* `isTameNear_of_nbhd_sheaf`: the same for a sheaf on `U ×_X W`.
* `IsTameNear.of_comp_etale`: if `X ⟶ S` factors through an étale `S₁ ⟶ S`, tame relative to `S` implies tame relative to `S₁`.
* `IsTamelyRamifiedSheaf.isTameOn_of_etale`: from an open subset of a scheme étale over `X` to another model of this open subset.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Weakly

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}
  (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
    IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
      ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))

include hdvr in
/-- XIII 2.1.5: a tame sheaf stays tame on a scheme weakly étale over `X`, if the local rings at the maximal points of the divisor in
the geometric fibres are discrete valuation rings. -/
theorem IsTamelyRamifiedSheaf.of_weaklyEtale_map {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hA : IsTamelyRamifiedSheaf p Y U A) {X₁ : Scheme.{u}} (e : X₁ ⟶ X) [WeaklyEtale e] {U₁ : X₁.Opens}
    (c : (U₁ : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U₁.ι ≫ e) :
    IsTamelyRamifiedSheaf (e ≫ p) (e ⁻¹' Y) U₁ ((etalePullback c).obj A) := by
  have hflat (g : X₁ ⟶ X) (hg : g = e ≫ 𝟙 X) (w : g ≫ p = (e ≫ p) ≫ 𝟙 S) (Ω : Type u) [Field Ω] (s : Spec (.of Ω) ⟶ S) :
      Flat (changeOfBaseFibreMap (p' := e ≫ p) g (𝟙 S) w s) := by
    subst hg
    exact flat_changeOfBaseFibreMap (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) p p (𝟙 S)) e _ s
  exact hA.of_flat hdvr (fun Ω _ _ s y hy ↦ exists_isDiscreteValuationRing_of_weaklyEtale e (hdvr Ω s) y hy)
    (g := e) (t := 𝟙 S) (Category.comp_id _).symm (fun Ω _ _ s ↦ hflat e (Category.comp_id e).symm _ Ω s) rfl c hc

end Weakly

section Near

variable {X S U : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i]

/-- A tame sheaf is tame near every geometric point of a chart. -/
theorem IsTameOn.isTameNear_sheaf (hY : IsNormalCrossingsSupport p Y) {A : Sheaf U.smallEtaleTopology (Type u)}
    (h : IsTameOn p Y i A) {W : Scheme.{u}} (e : W ⟶ X) [Etale e] {ι : Type}
    {f : ι → Γ(W, ⊤)} (hYe : e ⁻¹' Y = ⋃ j, W.zeroLocus {f j}) {U₁ : Scheme.{u}} {i₁ : U₁ ⟶ W} [IsOpenImmersion i₁]
    (hi : Set.range i₁ = (⨅ j, W.basicOpen (f j) : W.Opens)) (c : U₁ ⟶ U) (hc : c ≫ i = i₁ ≫ e) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W) : IsTameNear ξ (e ≫ p) hi ((etalePullback c).obj A) := by
  have h₁ : i.isoOpensRange.hom ≫ i.opensRange.ι = i := by simp
  let c' := complementToOpen ξ hi ≫ c ≫ i.isoOpensRange.hom
  have hc' : c' ≫ i.opensRange.ι = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ e := by
    simp only [c', Category.assoc, h₁, hc]
    rw [← Category.assoc, complementToOpen_comp, Category.assoc]
  have h₂ := IsTamelyRamifiedSheaf.of_weaklyEtale_map
    (fun Ω' _ _ s y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω' s y hy.1 hy.2) h (ξ.fromSpecStrictLocalization ≫ e) c' hc'
  have h₃ : c' ≫ i.isoOpensRange.inv = complementToOpen ξ hi ≫ c := by
    simp only [c', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine (h₂.congr (Category.assoc _ _ _) ?_).of_iso (etalePullbackSquareIso h₃ A)
  rw [← hYe]
  rfl

end Near

section Etale

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

include hf in
/-- Let `W` be étale over `X`. A sheaf which is tame near the image in `X` of a geometric point of `W` is tame near this point of `W`. -/
theorem IsTameNear.of_etale {W U₁ : Scheme.{u}} (v : W ⟶ X) [Etale v] (ξ₀ : Spec (.of Ω) ⟶ W) {i₁ : U₁ ⟶ W} [IsOpenImmersion i₁]
    (hi₁ : Set.range i₁ = (⨅ j, W.basicOpen (pullbackFunctions v f j) : W.Opens)) {c : U₁ ⟶ U} (hc : c ≫ i = i₁ ≫ v)
    {A : Sheaf U.smallEtaleTopology (Type u)} (h : IsTameNear (ξ₀ ≫ v) p hi A) :
    IsTameNear ξ₀ (v ≫ p) hi₁ ((etalePullback c).obj A) := by
  have hiso : IsIso (v.strictLocalizationMap ξ₀) := Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale v ξ₀
  have h₁ := IsTamelyRamifiedSheaf.of_weaklyEtale_map
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization (ξ₀ ≫ v) hf Ω' s y hy) h
    (v.strictLocalizationMap ξ₀) (complementMap v ξ₀ f) (complementMap_ι v ξ₀ f)
  refine (h₁.congr ?_ ?_).of_iso (etalePullbackSquareIso (complementMap_comp_complementToOpen v ξ₀ hi hi₁ hc) A)
  · rw [← Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Category.assoc]
  · ext z
    have h₃ : (ξ₀ ≫ v).fromSpecStrictLocalization (v.strictLocalizationMap ξ₀ z) = v (ξ₀.fromSpecStrictLocalization z) := by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Scheme.Hom.comp_apply]
    change (ξ₀ ≫ v).fromSpecStrictLocalization (v.strictLocalizationMap ξ₀ z) ∈ ⋃ j, X.zeroLocus {f j} ↔
      ξ₀.fromSpecStrictLocalization z ∈ ⋃ j, W.zeroLocus {pullbackFunctions v f j}
    rw [h₃, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) _).symm

include hf in
/-- A sheaf on `U ×_X W`, with `W` étale over `X`, whose inverse image on `Ū` is tame, is tame near the point of `W`. -/
theorem isTameNear_of_nbhd_sheaf {W : Scheme.{u}} (v : W ⟶ X) [Etale v] (ξ₀ : Spec (.of Ω) ⟶ W) {ξ : Spec (.of Ω) ⟶ X} (w : ξ₀ ≫ v = ξ)
    (hiV : Set.range (pullback.fst v i) = (⨅ j, W.basicOpen (pullbackFunctions v f j) : W.Opens))
    {A : Sheaf (pullback v i).smallEtaleTopology (Type u)} {π : (complementOpens ξ f : Scheme.{u}) ⟶ pullback v i}
    (hπ : π ≫ pullback.fst v i = (complementOpens ξ f).ι ≫ ξ.etaleNbhdHom (Scheme.Etale.mk v) (Over.homMk ξ₀ w))
    (h : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j}) (complementOpens ξ f) ((etalePullback π).obj A)) :
    IsTameNear ξ₀ (v ≫ p) hiV A := by
  subst w
  let σ := complementMap v ξ₀ f
  have hσ : σ ≫ (complementOpens (ξ₀ ≫ v) f).ι =
    (complementOpens ξ₀ (pullbackFunctions v f)).ι ≫ v.strictLocalizationMap ξ₀ := complementMap_ι v ξ₀ f
  have hiso : IsIso (v.strictLocalizationMap ξ₀) := Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale v ξ₀
  have h₁ := IsTamelyRamifiedSheaf.of_weaklyEtale_map
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization (ξ₀ ≫ v) hf Ω' s y hy) h (v.strictLocalizationMap ξ₀) σ hσ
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

include hf in
/-- `isTameNear_of_nbhd_sheaf` for an affine étale neighbourhood. -/
theorem isTameNear_of_affineEtaleNbhd {ξ : Spec (.of Ω) ⟶ X} (k : ξ.AffineEtaleNbhd)
    {A : Sheaf ((ξ.affineEtaleNbhdPullbackDiagram i).obj k).smallEtaleTopology (Type u)}
    (hAt : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})
      (complementOpens ξ f) ((etalePullback (nbhdProj (complementIso ξ hi).hom k)).obj A)) :
    IsTameNear (X := k.nbhd.left) k.point.left (k.nbhd.hom ≫ p) (i := pullback.fst k.nbhd.hom i) (range_nbhd hi k.nbhd.hom) A := by
  let W : Scheme.{u} := k.nbhd.left
  let w : W ⟶ X := k.nbhd.hom
  have hw : Etale w := k.nbhd.prop
  let ξ₀ : Spec (.of Ω) ⟶ W := k.point.left
  have hξ₀ : ξ₀ ≫ w = ξ := Over.w k.point
  have hπ : nbhdProj (complementIso ξ hi).hom k ≫ pullback.fst w i =
      (complementOpens ξ f).ι ≫ ξ.etaleNbhdHom (Scheme.Etale.mk w) (Over.homMk ξ₀ hξ₀) := by
    have e₁ : (ξ.affineEtaleNbhdPullbackCone i).π.app k ≫ nbhdFst i k =
        pullback.fst ξ.fromSpecStrictLocalization i ≫ ξ.etaleNbhdHom k.nbhd k.point := by simp [pullback.map]
    have e₂ := complementIso_hom_fst ξ hi
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
    rw [← Category.assoc, e₂]
    rfl
  exact isTameNear_of_nbhd_sheaf hf w ξ₀ hξ₀ (range_nbhd hi w) hπ hAt

/-- Let `X ⟶ S` factor through an étale `S₁ ⟶ S`. A sheaf which is tame relative to `S` is tame relative to `S₁`. -/
theorem IsTamelyRamifiedSheaf.of_comp_etale {S₁ : Scheme.{u}} {t : S₁ ⟶ S} [Etale t] {p₁ : X ⟶ S₁} (hp₁ : p₁ ≫ t = p) {Y : Set X}
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    (hdvr₁ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S₁) (y : ↥(pullback p₁ s)),
      IsMaximalPointOf ((pullback.fst p₁ s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p₁ s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p₁ s).presheaf.stalk y))
    {U : X.Opens} {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hA : IsTamelyRamifiedSheaf p Y U A) :
    IsTamelyRamifiedSheaf p₁ Y U A := by
  let γ : X ⟶ pullback p t := pullback.lift (𝟙 X) p₁ (by rw [Category.id_comp, hp₁])
  have hγ₁ : γ ≫ pullback.fst p t = 𝟙 X := pullback.lift_fst _ _ _
  have hγ₂ : γ ≫ pullback.snd p t = p₁ := pullback.lift_snd _ _ _
  have hγ : Etale γ := by
    have h₁ : Etale (γ ≫ pullback.fst p t) := by rw [hγ₁]; infer_instance
    exact Etale.of_comp γ (pullback.fst p t)
  have hflat (g : X ⟶ X) (hg : g = γ ≫ pullback.fst p t) (q : X ⟶ S₁) (hq : q = γ ≫ pullback.snd p t) (w : g ≫ p = q ≫ t) (Ω : Type u) [Field Ω]
      (s : Spec (.of Ω) ⟶ S₁) : Flat (changeOfBaseFibreMap (p' := q) g t w s) := by
    subst hg hq
    exact flat_changeOfBaseFibreMap (IsPullback.of_hasPullback p t) γ _ s
  have h₁ := hA.of_flat hdvr hdvr₁ (g := 𝟙 X) (t := t) (by rw [Category.id_comp, hp₁])
    (fun Ω _ _ s ↦ hflat (𝟙 X) hγ₁.symm p₁ hγ₂.symm _ Ω s) (Y' := Y) (by ext; rfl) (U' := U) (𝟙 _) (by simp)
  exact h₁.of_iso (etalePullbackIdIso A)

include hf in
/-- Let `X ⟶ S` factor through an étale `S₁ ⟶ S`. A sheaf which is tame near a point relative to `S` is so relative to `S₁`. -/
theorem IsTameNear.of_comp_etale {S₁ : Scheme.{u}} {t : S₁ ⟶ S} [Etale t] {p₁ : X ⟶ S₁} (hp₁ : p₁ ≫ t = p) {ξ : Spec (.of Ω) ⟶ X}
    {A : Sheaf U.smallEtaleTopology (Type u)} (h : IsTameNear ξ p hi A) : IsTameNear ξ p₁ hi A :=
  IsTamelyRamifiedSheaf.of_comp_etale (t := t) (by rw [Category.assoc, hp₁])
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization ξ hf Ω' s y hy)
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization ξ (IsStrictNormalCrossings.of_comp_etale t (by rwa [hp₁]))
      Ω' s y hy) h

include hf in
/-- Let `v : V ⟶ X` be étale. If a sheaf on `U` is tame on the open subset `O` of `V` over `U`, it is tame on `U ×_X V`. -/
theorem IsTamelyRamifiedSheaf.isTameOn_of_etale {V : Scheme.{u}} (v : V ⟶ X) [Etale v] {O : V.Opens} {c : (O : Scheme.{u}) ⟶ U}
    (hc : c ≫ i = O.ι ≫ v) {A : Sheaf U.smallEtaleTopology (Type u)}
    (h : IsTamelyRamifiedSheaf (v ≫ p) (v ⁻¹' ⋃ j, X.zeroLocus {f j}) O ((etalePullback c).obj A)) {U₂ : Scheme.{u}} {q₁ : U₂ ⟶ U}
    {q₂ : U₂ ⟶ V} [IsOpenImmersion q₂] (hq : q₁ ≫ i = q₂ ≫ v) (hr : Set.range q₂ ⊆ O) :
    IsTameOn (v ≫ p) (v ⁻¹' ⋃ j, X.zeroLocus {f j}) q₂ ((etalePullback q₁).obj A) := by
  have hY : IsNormalCrossingsSupport (v ≫ p) (v ⁻¹' ⋃ j, X.zeroLocus {f j}) :=
    (isNormalCrossingsSupport_iUnion_zeroLocus hf).comp_etale v
  let d : U₂ ⟶ (O : Scheme.{u}) := IsOpenImmersion.lift O.ι q₂ (by rwa [Scheme.Opens.range_ι])
  have hd : d ≫ O.ι = q₂ := IsOpenImmersion.lift_fac _ _ _
  have hdc : d ≫ c = q₁ := by rw [← cancel_mono i, Category.assoc, hc, reassoc_of% hd, hq]
  let d' : (q₂.opensRange : Scheme.{u}) ⟶ (O : Scheme.{u}) := q₂.isoOpensRange.inv ≫ d
  have hd' : d' ≫ O.ι = q₂.opensRange.ι ≫ 𝟙 V := by
    rw [Category.assoc, hd, Category.comp_id]
    simp
  have h₁ := IsTamelyRamifiedSheaf.of_weaklyEtale_map
    (fun Ω' _ _ s y hy ↦ normalCrossingsLocalRingStatement _ _ hY Ω' s y hy.1 hy.2) h (𝟙 V) d' hd'
  refine (h₁.congr (Category.id_comp _) (by ext; rfl)).of_iso (etalePullbackSquareIso ?_ A)
  rw [Category.assoc, hdc]

end Etale

end SGA.SGA1.ExposeXIII
