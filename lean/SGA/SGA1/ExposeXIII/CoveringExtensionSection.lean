/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceGeneral
import SGA.SGA1.ExposeXIII.CoveringExtension
import SGA.SGA1.ExposeXIII.LocalAcyclicityIntegral
import SGA.SGA1.ExposeXIII.SpecializationTorsorsLocal
import SGA.SGA1.ExposeXIII.ZeroAcyclicFlat

/-!
# SGA 1, Exposé XIII, 4.7.4: the covering near the section

Let `f : X ⟶ S` be a morphism with a section `g`, and `U` an open part of `S`. Let `Q` be a Galois covering of `X_U`. Suppose that its restriction to the section extends
to `S`, and that its restriction to each geometric fibre is dominated by a covering whose group is an `L`-group. If `f` is locally `1`-aspherical for `L` at a point of the
section, then `Q` is trivial near this point (`hasSections_of_section`).

* `IsLocallyOneAsphericalAt`: SGA 4 XV 1.11 at one point.
* `exists_section_of_isOneAspherical`: the coverings that come from a group whose order has its prime factors in `L` are trivial on the Milnor fibres.
* `nonempty_section_of_isFibrewiseConstant`: SGA 4 XV 1.15 with a section.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap ConstantValue etalePushforward etalePullback etaleRestrict etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Aspherical

/-- SGA 4 XV 1.11, in degree `1`, at one point: the Milnor fibres of `f` at the geometric points over `x` are `1`-aspherical for `L`. -/
def IsLocallyOneAsphericalAt (L : Set ℕ) {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = x → ∀ (K : Type u) [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Spec (ξ ≫ f).strictLocalization), t.IsAlgebraicPoint → IsOneAspherical L (pullback (f.strictLocalizationMap ξ) t)

lemma IsLocallyOneAspherical.isLocallyOneAsphericalAt {L : Set ℕ} {X S : Scheme.{u}} {f : X ⟶ S} (h : IsLocallyOneAspherical L f) (x : X) :
    IsLocallyOneAsphericalAt L f x := fun Ω _ _ ξ _ K _ _ t ht ↦ h Ω ξ K t ht

/-- A geometric point factors through an algebraic one. -/
lemma exists_isAlgebraicPoint_fac {T : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ T) :
    ∃ (K₀ : Type u) (_ : Field K₀) (_ : IsSepClosed K₀) (t₀ : Spec (.of K₀) ⟶ T) (r : Spec (.of K) ⟶ Spec (.of K₀)),
      t₀.IsAlgebraicPoint ∧ r ≫ t₀ = t := by
  obtain ⟨⟨b, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K T).symm.surjective t
  let κ := T.residueField b
  let : Algebra κ K := φ.hom.toAlgebra
  let K₀ := separableClosure κ K
  have hK₀ : IsSepClosure κ K₀ := separableClosure.isSepClosure κ K
  have hs : IsSepClosed K₀ := hK₀.sep_closed
  have halg : Algebra.IsIntegral κ K₀ := inferInstance
  refine ⟨K₀, inferInstance, hs, (Scheme.SpecToEquivOfField K₀ T).symm ⟨b, CommRingCat.ofHom (algebraMap κ K₀)⟩,
    Spec.map (CommRingCat.ofHom (algebraMap K₀ K)), Scheme.isAlgebraicPoint_SpecToEquivOfField_symm b _ halg.isIntegral, ?_⟩
  simp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_symm_mk, ← Category.assoc, ← Spec.map_comp]
  rfl

variable {L : Set ℕ}

/-- Let `Φ` be `1`-aspherical for `L`, and `m : Φ ⟶ Y`. A covering of `Y` on whose fibres the kernel of `π₁ → π₁^L` acts trivially has a section over `Φ`. -/
theorem exists_section_of_isOneAspherical {Φ Y : Scheme.{u}} (hΦ : IsOneAspherical L Φ) (m : Φ ⟶ Y) (E : FEt Y) [Surjective E.hom]
    (hE : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Y) (σ : FundamentalGroup a), σ ∈ proLKernel L (FundamentalGroup a) →
      ∀ z : (ExposeV.FEt.fiber Ω a).obj E, σ.hom.app E z = z) : ∃ s : Φ ⟶ E.left, s ≫ E.hom = m := by
  have hconn : ConnectedSpace Φ := hΦ.1
  obtain ⟨x⟩ : Nonempty Φ := inferInstance
  let φ := ExposeV.geometricPointAt Φ x
  have hsub := hΦ.2 _ φ
  let E' := (ExposeV.FEt.pullback m).obj E
  have hE'e : Etale E'.hom := E'.prop.2
  have hsurj : Surjective E'.hom := MorphismProperty.pullback_snd (P := @Surjective) E.hom m inferInstance
  -- the action on the fibre is trivial
  have htriv : ExposeIX.IsCompletelyDecomposed E' := by
    rw [ExposeIX.isCompletelyDecomposed_iff (ExposeV.FEt.fiber _ φ)]
    intro σ z
    have hσ : (σ : FundamentalGroup φ) ∈ proLKernel L (FundamentalGroup φ) := by
      rw [← QuotientGroup.eq_one_iff]
      exact Subsingleton.elim _ _
    have hσ' := proLKernel_le_comap L _ (FundamentalGroup.continuous_map m φ) hσ
    have h₁ := hE _ (φ ≫ m) (FundamentalGroup.map m φ σ) hσ' ((fiberPullbackIso m φ).hom.app E z)
    have h₂ : (FundamentalGroup.map m φ σ).hom.app E ((fiberPullbackIso m φ).hom.app E z) = (fiberPullbackIso m φ).hom.app E (σ.hom.app E' z) := by
      rw [FundamentalGroup.map_eq_autHom]
      have h₃ : (fiberPullbackIso m φ).inv.app E ((fiberPullbackIso m φ).hom.app E z) = z := by
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
        rfl
      change (fiberPullbackIso m φ).hom.app E (σ.hom.app E' ((fiberPullbackIso m φ).inv.app E ((fiberPullbackIso m φ).hom.app E z))) = _
      rw [h₃]
    have hinj : Function.Injective ((fiberPullbackIso m φ).hom.app E) := ConcreteCategory.injective_of_mono_of_preservesPullback _
    exact hinj (h₂.symm.trans h₁)
  obtain ⟨e₀, he₀⟩ := hsurj.surj (φ (closedPoint _))
  obtain ⟨v, hv, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed E'.hom φ e₀ (he₀.trans (congrArg φ (Subsingleton.elim _ _)))
  obtain ⟨t, ht, -⟩ := exists_section_of_isCompletelyDecomposed φ E' htriv v hv
  refine ⟨t ≫ pullback.fst E.hom m, ?_⟩
  have ht' : t ≫ pullback.snd E.hom m = 𝟙 Φ := ht
  rw [Category.assoc, pullback.condition, reassoc_of% ht']

end Aspherical

section Galois

variable {X T : Scheme.{u}} [ConnectedSpace X] (Q : FEt X) [IsGalois Q] (c : T ⟶ X)

/-- A Galois covering with a section over `T` is a sum of copies of `T`. -/
theorem nonempty_constantValue_of_galois_section (σ : T ⟶ Q.left) (hσ : σ ≫ Q.hom = c) :
    Nonempty (ConstantValue ((etaleYoneda T).obj ((Scheme.Etale.pullback c).obj (fEtObj Q))) (Aut Q)) := by
  have hQe : Etale Q.hom := Q.prop.2
  have hQ₁ : IsFinite Q.hom := Q.prop.1
  have hw (a : Aut Q) : a.hom.left ≫ Q.hom = Q.hom := MorphismProperty.Over.w a.hom
  let γ (W : T.Etale) (a : Aut Q) : W ⟶ (Scheme.Etale.pullback c).obj (fEtObj Q) := Scheme.Etale.toPullback (W.hom ≫ σ ≫ a.hom.left) (by
    change (W.hom ≫ σ ≫ a.hom.left) ≫ Q.hom = W.hom ≫ c
    rw [Category.assoc, Category.assoc, hw, hσ])
  have hγ (W : T.Etale) (a : Aut Q) : (γ W a).left ≫ pullback.fst Q.hom c = W.hom ≫ σ ≫ a.hom.left := Scheme.Etale.toPullback_left_fst _ _
  refine ⟨{ γ := γ
            map_γ := fun {W W'} b a ↦ ?_
            exists_local := fun W x w ↦ ?_
            γ_injective := fun W w a a' h ↦ ?_ }⟩
  · refine Scheme.Etale.toPullback_hom_ext ?_
    have hb : b.left ≫ W.hom = W'.hom := MorphismProperty.Over.w b
    change (b.left ≫ (γ W a).left) ≫ pullback.fst Q.hom c = _
    rw [Category.assoc]
    refine (congrArg (b.left ≫ ·) (hγ W a)).trans ?_
    rw [← Category.assoc, hb]
    exact (hγ W' a).symm
  · let x' : W ⟶ (Scheme.Etale.pullback c).obj (fEtObj Q) := x
    have hx : (x'.left ≫ pullback.fst Q.hom c) ≫ Q.hom = W.hom ≫ c := by
      have h₁ : x'.left ≫ pullback.snd Q.hom c = W.hom := MorphismProperty.Over.w x'
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    let ω : Spec (.of (AlgebraicClosure (W.left.residueField w))) ⟶ W.left := ExposeV.geometricPointAt W.left w
    obtain ⟨a, ha⟩ := ExposeIX.DescentFiniteGeneration.exists_aut_comp_eq Q (ω ≫ W.hom ≫ σ) (ω ≫ x'.left ≫ pullback.fst Q.hom c) (by
      change (ω ≫ W.hom ≫ σ) ≫ Q.hom = (ω ≫ x'.left ≫ pullback.fst Q.hom c) ≫ Q.hom
      rw [Category.assoc, Category.assoc, hσ, Category.assoc, hx])
    obtain ⟨V, b, ⟨v, hv⟩, hb⟩ := exists_comp_eq_of_agree x' (γ W a) ω (by
      refine pullback.hom_ext (f := Q.hom) (g := c) ?_ ?_
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ (congrArg (ω ≫ ·) (hγ W a)).symm
        refine ha.symm.trans ?_
        simp only [Category.assoc]
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (ω ≫ ·) ((MorphismProperty.Over.w x').trans (MorphismProperty.Over.w (γ W a)).symm)) (closedPoint _)
    refine ⟨V, b, a, ⟨v, hv.trans (Scheme.fromSpecResidueField_apply w _ |> fun h ↦ (Scheme.Hom.comp_apply _ _ _).trans h)⟩, ?_⟩
    refine hb.trans ?_
    refine Scheme.Etale.toPullback_hom_ext ?_
    have hbw : b.left ≫ W.hom = V.hom := MorphismProperty.Over.w b
    change (b.left ≫ (γ W a).left) ≫ pullback.fst Q.hom c = _
    rw [Category.assoc]
    refine (congrArg (b.left ≫ ·) (hγ W a)).trans ?_
    rw [← Category.assoc, hbw]
    exact (hγ V a).symm
  · have h₁ : W.hom ≫ σ ≫ a.hom.left = W.hom ≫ σ ≫ a'.hom.left := by
      rw [← hγ W a, ← hγ W a']
      exact congrArg (fun r : W ⟶ (Scheme.Etale.pullback c).obj (fEtObj Q) ↦ r.left ≫ pullback.fst Q.hom c) h
    have hconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
    have hne : Nonempty W.left := ⟨w⟩
    refine Iso.ext (MorphismProperty.Over.Hom.ext (@ExposeX.eq_of_comp_eq_of_connectedSpace _ _ _ W.left Q.hom _ _ _ hconn _ _
      ((hw a).trans (hw a').symm) hne (W.hom ≫ σ) ?_))
    rw [Category.assoc, Category.assoc]
    exact h₁

/-- A Galois covering with one section over `T` has a section through each point over `T`. -/
theorem hasSections_of_galois_section (σ : T ⟶ Q.left) (hσ : σ ≫ Q.hom = c) : HasSections (pullback.snd Q.hom c) := by
  intro y
  let P : Scheme.{u} := pullback Q.hom c
  let ω : Spec (.of (AlgebraicClosure (P.residueField y))) ⟶ P := ExposeV.geometricPointAt P y
  have hω : ω (closedPoint _) = y := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply y _)
  obtain ⟨a, ha⟩ := ExposeIX.DescentFiniteGeneration.exists_aut_comp_eq Q (ω ≫ pullback.snd Q.hom c ≫ σ) (ω ≫ pullback.fst Q.hom c) (by
    change (ω ≫ pullback.snd Q.hom c ≫ σ) ≫ Q.hom = (ω ≫ pullback.fst Q.hom c) ≫ Q.hom
    rw [Category.assoc, Category.assoc, hσ, Category.assoc, pullback.condition])
  have hw : a.hom.left ≫ Q.hom = Q.hom := MorphismProperty.Over.w a.hom
  let s : T ⟶ P := pullback.lift (σ ≫ a.hom.left) (𝟙 T) (by rw [Category.assoc, hw, hσ, Category.id_comp])
  refine ⟨s, pullback.lift_snd _ _ _, (ω ≫ pullback.snd Q.hom c) (closedPoint _), ?_⟩
  have h₁ : (ω ≫ pullback.snd Q.hom c) ≫ s = ω := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← ha]
      simp only [Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  rw [← Scheme.Hom.comp_apply, h₁, hω]

end Galois

section Sheaf

variable {X T : Scheme.{u}} (c : T ⟶ X) (E : X.Etale)

/-- The global sections of the inverse image of a representable sheaf. -/
lemma nonempty_sections_etalePullback_yoneda_iff :
    Nonempty (((etalePullback c).obj ((etaleYoneda X).obj E)).obj.obj (op (Scheme.Etale.top T))) ↔ ∃ ζ : T ⟶ E.left, ζ ≫ E.hom = c := by
  have hb : Function.Bijective ((Scheme.etalePullbackYonedaIso c E).hom.hom.app (op (Scheme.Etale.top T))) :=
    Scheme.RestrictsBijectively.bijective_hom_app _ _
  constructor
  · rintro ⟨x⟩
    let y : Scheme.Etale.top T ⟶ (Scheme.Etale.pullback c).obj E := (Scheme.etalePullbackYonedaIso c E).hom.hom.app (op (Scheme.Etale.top T)) x
    have hy : y.left ≫ pullback.snd E.hom c = 𝟙 T := MorphismProperty.Over.w y
    refine ⟨y.left ≫ pullback.fst E.hom c, ?_⟩
    rw [Category.assoc, pullback.condition, reassoc_of% hy]
    exact Category.id_comp c
  · rintro ⟨ζ, hζ⟩
    let y : Scheme.Etale.top T ⟶ (Scheme.Etale.pullback c).obj E := Scheme.Etale.toPullback ζ (hζ.trans (Category.id_comp c).symm)
    exact ⟨(hb.2 y).choose⟩

/-- **SGA 4 XV 1.15 with a section**: let `p : N ⟶ M` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with connected geometric fibres and a section `σ`, and
`M` quasi-compact and quasi-separated. A sheaf on `N` which is constant on the geometric fibres has a global section, if its inverse image by `σ` has one. -/
theorem nonempty_section_of_isFibrewiseConstant {N M : Scheme.{u}} {p : N ⟶ M} [Flat p] [QuasiCompact p] [QuasiSeparated p] [CompactSpace M] [QuasiSeparatedSpace M]
    (hp : p.IsLocallyZeroAcyclic) (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ M), ConnectedSpace ↥(pullback p s)) (σ : M ⟶ N)
    (hσ : σ ≫ p = 𝟙 M) {F : Sheaf N.smallEtaleTopology (Type u)} (hF : IsFibrewiseConstant p F)
    (hs : Nonempty (((etalePullback σ).obj F).obj.obj (op (Scheme.Etale.top M)))) : Nonempty (F.obj.obj (op (Scheme.Etale.top N))) := by
  have H := isInverseImage_pushMap_of_isLocallyZeroAcyclic hp hconn hF
  let B := (etalePushforward p).obj F
  have H' : SectionMap.IsInverseImage (A := B.obj) (A' := ((etalePullback σ).obj F).obj) ((pushMap p F).comp (SectionMap.unitSheaf σ F) (𝟙 M) hσ) :=
    H.comp (SectionMap.isInverseImage_unitSheaf σ F) (𝟙 M) hσ
  let i : (etalePullback (𝟙 M)).obj B ≅ (etalePullback σ).obj F := asIso H'.isInverseImageMap.toHom
  let i' : (etaleRestrict (𝟙 M)).obj B ≅ (etalePullback σ).obj F := ((Scheme.etalePullbackIsoRestrict (𝟙 M)).app B).symm ≪≫ i
  obtain ⟨x⟩ := hs
  let y : B.obj.obj (op ((Scheme.Etale.map (𝟙 M)).obj (Scheme.Etale.top M))) := i'.inv.hom.app (op (Scheme.Etale.top M)) x
  let z : F.obj.obj (op ((Scheme.Etale.pullback p).obj ((Scheme.Etale.map (𝟙 M)).obj (Scheme.Etale.top M)))) := y
  let l : Scheme.Etale.top N ⟶ (Scheme.Etale.pullback p).obj ((Scheme.Etale.map (𝟙 M)).obj (Scheme.Etale.top M)) := Scheme.Etale.toPullback p (by
    change p ≫ 𝟙 M ≫ 𝟙 M = 𝟙 N ≫ p
    simp)
  exact ⟨F.obj.map l.op z⟩

end Sheaf

section Local

variable {X S X' : Scheme.{u}} {f : X ⟶ S} {P : ObjectProperty Scheme.{u}} [P.IsClosedUnderIsomorphisms]

/-- Local acyclicity passes to the composite with a weakly étale morphism, which does not change the strict localizations. -/
theorem isLocallyAcyclicFor_comp_weaklyEtale (e : X' ⟶ X) [WeaklyEtale e] (h : f.IsLocallyAcyclicFor P) : (e ≫ f).IsLocallyAcyclicFor P := by
  intro Ω _ _ x K _ _ t ht
  have hiso : IsIso (e.strictLocalizationMap x) := Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale e x
  let i : pullback ((e ≫ f).strictLocalizationMap x) t ≅ pullback (f.strictLocalizationMap (x ≫ e))
      (t ≫ (Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc x e f)).inv) :=
    pullback.congrHom (Scheme.Hom.strictLocalizationMap_comp f e x) rfl ≪≫
      asIso (pullback.map _ _ _ _ (e.strictLocalizationMap x) (𝟙 _) (Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc x e f)).inv (by simp) (by simp))
  refine P.prop_of_iso i.symm (h Ω (x ≫ e) K _ ?_)
  exact Scheme.Hom.isAlgebraicPoint_comp_strictLocalizationIsoOfEq (Category.assoc x e f).symm ht

/-- The map between strict localizations is locally acyclic. -/
theorem isLocallyAcyclicFor_strictLocalizationMap (h : f.IsLocallyAcyclicFor P) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    (f.strictLocalizationMap ξ).IsLocallyAcyclicFor P := by
  let σS := (ξ ≫ f).fromSpecStrictLocalization
  let σX := ξ.fromSpecStrictLocalization
  let w : Spec ξ.strictLocalization ⟶ pullback f σS := pullback.lift σX (f.strictLocalizationMap ξ)
    (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ f).symm
  have hw₁ : w ≫ pullback.fst f σS = σX := pullback.lift_fst _ _ _
  have hw₂ : w ≫ pullback.snd f σS = f.strictLocalizationMap ξ := pullback.lift_snd _ _ _
  have hwe : WeaklyEtale w := by
    have h₁ : WeaklyEtale (w ≫ pullback.fst f σS) := by rw [hw₁]; infer_instance
    exact WeaklyEtale.of_comp w (pullback.fst f σS)
  rw [← hw₂]
  exact isLocallyAcyclicFor_comp_weaklyEtale w
    (isLocallyAcyclicFor_of_isPullback h (IsPullback.of_hasPullback f σS) (Scheme.Hom.isLocallyIntegral_of_weaklyEtale σS))

end Local

section Main

variable {X S U XU : Scheme.{u}} {f : X ⟶ S} {i : U ⟶ S} {j : XU ⟶ X} {fU : XU ⟶ U} (hsq : IsPullback fU j i f) {g : S ⟶ X} (hg : g ≫ f = 𝟙 S)
  {gU : U ⟶ XU} (hgU : gU ≫ fU = 𝟙 U) (hgj : gU ≫ j = i ≫ g) {L : Set ℕ}

/-- The map between strict localizations given by a section. -/
lemma exists_strictLocalization_section (hg : g ≫ f = 𝟙 S) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (τ : Spec (.of Ω) ⟶ S) :
    ∃ σ : Spec ((τ ≫ g) ≫ f).strictLocalization ⟶ Spec (τ ≫ g).strictLocalization, σ ≫ f.strictLocalizationMap (τ ≫ g) = 𝟙 _ ∧
      σ ≫ (τ ≫ g).fromSpecStrictLocalization = ((τ ≫ g) ≫ f).fromSpecStrictLocalization ≫ g := by
  have h : (τ ≫ g) ≫ f = τ := by rw [Category.assoc, hg, Category.comp_id]
  let ι := Scheme.Hom.strictLocalizationIsoOfEq h
  have hι₁ : ι.hom ≫ τ.fromSpecStrictLocalization = ((τ ≫ g) ≫ f).fromSpecStrictLocalization :=
    Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization h
  have hι₂ : ((τ ≫ g) ≫ f).toSpecStrictLocalization ≫ ι.hom = τ.toSpecStrictLocalization :=
    Scheme.Hom.toSpecStrictLocalization_strictLocalizationIsoOfEq_hom h
  have hg₁ : g.strictLocalizationMap τ ≫ (τ ≫ g).fromSpecStrictLocalization = τ.fromSpecStrictLocalization ≫ g :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization τ g
  have hg₂ : τ.toSpecStrictLocalization ≫ g.strictLocalizationMap τ = (τ ≫ g).toSpecStrictLocalization :=
    Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap τ g
  have hf₁ : f.strictLocalizationMap (τ ≫ g) ≫ ((τ ≫ g) ≫ f).fromSpecStrictLocalization = (τ ≫ g).fromSpecStrictLocalization ≫ f :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization (τ ≫ g) f
  have hf₂ : (τ ≫ g).toSpecStrictLocalization ≫ f.strictLocalizationMap (τ ≫ g) = ((τ ≫ g) ≫ f).toSpecStrictLocalization :=
    Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap (τ ≫ g) f
  have h₁ : (ι.hom ≫ g.strictLocalizationMap τ) ≫ (τ ≫ g).fromSpecStrictLocalization = ((τ ≫ g) ≫ f).fromSpecStrictLocalization ≫ g :=
    (Category.assoc _ _ _).trans ((congrArg (ι.hom ≫ ·) hg₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hι₁)))
  refine ⟨ι.hom ≫ g.strictLocalizationMap τ, ?_, h₁⟩
  refine Scheme.Hom.eq_id_of_strictLocalization _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf₁).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₁).trans ?_)))
    exact (Category.assoc _ g f).trans ((congrArg (_ ≫ ·) hg).trans (Category.comp_id _))
  · have h₂ : ((τ ≫ g) ≫ f).toSpecStrictLocalization ≫ ι.hom ≫ g.strictLocalizationMap τ = (τ ≫ g).toSpecStrictLocalization :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.strictLocalizationMap τ) hι₂).trans hg₂)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.strictLocalizationMap (τ ≫ g)) h₂).trans hf₂)

include hsq hgU hgj in
/-- The first step of XIII 4.7.4, for a strictly local scheme `Spec A` over `S`, and a scheme `Spec B` over `X` with a section over `Spec A`. -/
theorem hasSections_of_strictlyLocal [ConnectedSpace S] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i]
    (Q : FEt XU) [IsGalois Q] (Z : FEt S) [Nonempty Z.left] (e : (ExposeV.FEt.pullback i).obj Z ⟶ (ExposeV.FEt.pullback gU).obj Q)
    (hQ : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ U) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback fU s)
      (σ : FundamentalGroup a), σ ∈ proLKernel L (FundamentalGroup a) →
        ∀ z : (ExposeV.FEt.fiber Ω a).obj ((ExposeV.FEt.pullback (pullback.fst fU s)).obj Q), σ.hom.app _ z = z)
    {A B : CommRingCat.{u}} [IsStrictlyHenselian A] {σS : Spec A ⟶ S} {σX : Spec B ⟶ X} {f' : Spec B ⟶ Spec A} (hf' : f' ≫ σS = σX ≫ f) [Flat f']
    (hf'a : f'.IsLocallyZeroAcyclic) (hgc : GeometricallyConnected f') (σ' : Spec A ⟶ Spec B) (hσ' : σ' ≫ f' = 𝟙 _) (hσ'X : σ' ≫ σX = σS ≫ g)
    (hL : ∀ (K : Type u) [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec A), t.IsAlgebraicPoint → IsOneAspherical L (pullback f' t)) :
    HasSections (pullback.snd Q.hom (pullback.snd σX j)) := by
  let M₁ := pullback.fst σS i
  let M₂ := pullback.snd σS i
  have hM : M₁ ≫ σS = M₂ ≫ i := pullback.condition
  let q := pullback.fst f' M₁
  let p := pullback.snd f' M₁
  have hqp : q ≫ f' = p ≫ M₁ := pullback.condition
  let c : pullback f' M₁ ⟶ XU := hsq.lift (p ≫ M₂) (q ≫ σX) (by rw [Category.assoc, Category.assoc, ← hM, ← hf', reassoc_of% hqp])
  have hc₁ : c ≫ fU = p ≫ M₂ := hsq.lift_fst _ _ _
  have hc₂ : c ≫ j = q ≫ σX := hsq.lift_snd _ _ _
  have hQe : Etale Q.hom := Q.prop.2
  have hQconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
  have hQs : Surjective Q.hom := ⟨Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ Q)⟩
  have hZe : Etale Z.hom := Z.prop.2
  -- the covering of the base is surjective
  have hZs : Surjective Z.hom := ⟨Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ Z)⟩
  -- properties of the map of strict localizations
  have hpfl : Flat p := inferInstance
  have hpqc : QuasiCompact p := inferInstance
  have hpqs : QuasiSeparated p := inferInstance
  have hMc : CompactSpace ↥(pullback σS i) := QuasiCompact.compactSpace_of_compactSpace M₁
  have hMs : QuasiSeparatedSpace ↥(pullback σS i) := quasiSeparatedSpace_of_quasiSeparated M₁
  have hp : p.IsLocallyZeroAcyclic := isLocallyAcyclicFor_of_isPullback hf'a (IsPullback.of_hasPullback f' M₁) (Scheme.Hom.isLocallyIntegral_of_weaklyEtale M₁)
  have hgcp : GeometricallyConnected p := MorphismProperty.pullback_snd (P := @GeometricallyConnected) f' M₁ hgc
  have hconn (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ pullback σS i) : ConnectedSpace ↥(pullback p s) :=
    GeometricallyConnected.geometrically_connectedSpace (f := p) s _ _ (IsPullback.of_hasPullback p s)
  -- the covering is constant on the geometric fibres
  let F := (etalePullback c).obj ((etaleYoneda XU).obj (fEtObj Q))
  have hF : IsFibrewiseConstant p F := by
    intro K _ _ s
    obtain ⟨K₀, _, _, t₀, r, ht₀, hr⟩ := exists_isAlgebraicPoint_fac (s ≫ M₁)
    have hΦ := hL K₀ t₀ ht₀
    have hrg : Set.range (t₀ ≫ σS) ⊆ Set.range i := by
      rintro _ ⟨y, rfl⟩
      let y₀ : Spec (.of K) := closedPoint K
      have hy : y = r y₀ := Subsingleton.elim (α := ↥(Spec (.of K₀))) _ _
      refine ⟨(s ≫ M₂) y₀, ?_⟩
      rw [hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, reassoc_of% hr, Category.assoc, ← hM]
    let s₀ : Spec (.of K₀) ⟶ U := IsOpenImmersion.lift i (t₀ ≫ σS) hrg
    have hs₀ : s₀ ≫ i = t₀ ≫ σS := IsOpenImmersion.lift_fac _ _ _
    have hrs : r ≫ s₀ = s ≫ M₂ := by
      rw [← cancel_mono i, Category.assoc, hs₀, reassoc_of% hr, Category.assoc, hM]
    have hΦc : pullback.fst f' t₀ ≫ f' = pullback.snd f' t₀ ≫ t₀ := pullback.condition
    let cΦ : pullback f' t₀ ⟶ XU := hsq.lift (pullback.snd f' t₀ ≫ s₀) (pullback.fst f' t₀ ≫ σX) (by
      rw [Category.assoc, Category.assoc, hs₀, ← hf', reassoc_of% hΦc])
    have hcΦ₁ : cΦ ≫ fU = pullback.snd f' t₀ ≫ s₀ := hsq.lift_fst _ _ _
    have hcΦ₂ : cΦ ≫ j = pullback.fst f' t₀ ≫ σX := hsq.lift_snd _ _ _
    let n : pullback f' t₀ ⟶ pullback fU s₀ := pullback.lift cΦ (pullback.snd f' t₀) hcΦ₁
    have hn : n ≫ pullback.fst fU s₀ = cΦ := pullback.lift_fst _ _ _
    let E := (ExposeV.FEt.pullback (pullback.fst fU s₀)).obj Q
    have hEs : Surjective E.hom := MorphismProperty.pullback_snd (P := @Surjective) Q.hom (pullback.fst fU s₀) inferInstance
    obtain ⟨ζ, hζ⟩ := exists_section_of_isOneAspherical hΦ n E fun Ω' _ _ a σ hσ z ↦ hQ K₀ s₀ Ω' a σ hσ z
    have hζ' : (ζ ≫ pullback.fst Q.hom (pullback.fst fU s₀)) ≫ Q.hom = cΦ := by
      have h₁ : ζ ≫ pullback.snd Q.hom (pullback.fst fU s₀) = n := hζ
      rw [Category.assoc, pullback.condition, reassoc_of% h₁, hn]
    have hps : pullback.fst p s ≫ p = pullback.snd p s ≫ s := pullback.condition
    let κ : pullback p s ⟶ pullback f' t₀ := pullback.lift (pullback.fst p s ≫ q) (pullback.snd p s ≫ r) (by
      rw [Category.assoc, hqp, reassoc_of% hps, Category.assoc, hr])
    have hκ₁ : κ ≫ pullback.fst f' t₀ = pullback.fst p s ≫ q := pullback.lift_fst _ _ _
    have hκ₂ : κ ≫ pullback.snd f' t₀ = pullback.snd p s ≫ r := pullback.lift_snd _ _ _
    have hκ : κ ≫ cΦ = pullback.fst p s ≫ c := by
      apply hsq.hom_ext
      · rw [Category.assoc, hcΦ₁, reassoc_of% hκ₂, hrs, Category.assoc, hc₁, reassoc_of% hps]
      · rw [Category.assoc, hcΦ₂, reassoc_of% hκ₁, Category.assoc, hc₂]
    obtain ⟨κ'⟩ := nonempty_constantValue_of_galois_section Q (pullback.fst p s ≫ c) (κ ≫ ζ ≫ pullback.fst Q.hom (pullback.fst fU s₀)) (by
      rw [Category.assoc, hζ', hκ])
    exact ⟨Aut Q, ⟨constantValueOfIso ((Scheme.etalePullbackYonedaIso (pullback.fst p s ≫ c) (fEtObj Q)).symm ≪≫
      ((Scheme.etalePullbackComp (pullback.fst p s) c).app ((etaleYoneda XU).obj (fEtObj Q))).symm) κ'⟩⟩
  -- the section
  let σN : pullback σS i ⟶ pullback f' M₁ := pullback.lift (M₁ ≫ σ') (𝟙 _) (by rw [Category.assoc, hσ', Category.comp_id, Category.id_comp])
  have hσN₁ : σN ≫ q = M₁ ≫ σ' := pullback.lift_fst _ _ _
  have hσN₂ : σN ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have hσNc : σN ≫ c = M₂ ≫ gU := by
    apply hsq.hom_ext
    · rw [Category.assoc, hc₁, reassoc_of% hσN₂, Category.assoc, hgU, Category.comp_id]
    · rw [Category.assoc, hc₂, reassoc_of% hσN₁, Category.assoc, hgj, ← reassoc_of% hM]
      exact congrArg (M₁ ≫ ·) hσ'X
  have hsec : Nonempty (((etalePullback σN).obj F).obj.obj (op (Scheme.Etale.top (pullback σS i)))) := by
    have hZ' : Surjective (pullback.snd Z.hom σS) := MorphismProperty.pullback_snd (P := @Surjective) Z.hom σS inferInstance
    obtain ⟨z₀, hz₀⟩ := exists_section_of_isStrictlyHenselian (pullback.snd Z.hom σS) (hZ'.surj _)
    let z : pullback σS i ⟶ pullback Z.hom i := pullback.lift (M₁ ≫ z₀ ≫ pullback.fst Z.hom σS) M₂ (by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hz₀, hM])
    have hz : z ≫ pullback.snd Z.hom i = M₂ := pullback.lift_snd _ _ _
    have hew : e.left ≫ pullback.snd Q.hom gU = pullback.snd Z.hom i := MorphismProperty.Over.w e
    obtain ⟨x⟩ := (nonempty_sections_etalePullback_yoneda_iff (σN ≫ c) (fEtObj Q)).2 ⟨z ≫ e.left ≫ pullback.fst Q.hom gU, by
      change (z ≫ e.left ≫ pullback.fst Q.hom gU) ≫ Q.hom = σN ≫ c
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hew, reassoc_of% hz, hσNc]⟩
    exact ⟨((Scheme.etalePullbackComp σN c).app ((etaleYoneda XU).obj (fEtObj Q))).inv.hom.app (op (Scheme.Etale.top _)) x⟩
  obtain ⟨y⟩ := nonempty_section_of_isFibrewiseConstant hp hconn σN hσN₂ hF hsec
  obtain ⟨ζN, hζN⟩ := (nonempty_sections_etalePullback_yoneda_iff c (fEtObj Q)).1 ⟨y⟩
  -- the fibre product in the statement
  have hXU : pullback.fst σX j ≫ σX = pullback.snd σX j ≫ j := pullback.condition
  let l₀ : pullback σX j ⟶ pullback σS i := pullback.lift (pullback.fst σX j ≫ f') (pullback.snd σX j ≫ fU) (by
    rw [Category.assoc, Category.assoc, hf', reassoc_of% hXU, hsq.w])
  have hl₁ : l₀ ≫ M₁ = pullback.fst σX j ≫ f' := pullback.lift_fst _ _ _
  have hl₂ : l₀ ≫ M₂ = pullback.snd σX j ≫ fU := pullback.lift_snd _ _ _
  let l : pullback σX j ⟶ pullback f' M₁ := pullback.lift (pullback.fst σX j) l₀ hl₁.symm
  have hlq : l ≫ q = pullback.fst σX j := pullback.lift_fst _ _ _
  have hlp : l ≫ p = l₀ := pullback.lift_snd _ _ _
  have hlc : l ≫ c = pullback.snd σX j := by
    apply hsq.hom_ext
    · rw [Category.assoc, hc₁, reassoc_of% hlp, hl₂]
    · rw [Category.assoc, hc₂, reassoc_of% hlq, hXU]
  exact hasSections_of_galois_section Q (pullback.snd σX j) (l ≫ ζN) (by
    rw [Category.assoc]
    exact (congrArg (l ≫ ·) hζN).trans hlc)

include hsq hg hgU hgj in
/-- **XIII 4.7.4, first step**: let `f : X ⟶ S` be flat and locally `0`-acyclic, with a section `g`, `S` connected, and `U` a retrocompact open part of `S`. Let `Q` be a Galois
covering of `X_U`, such that its inverse image by `g_U` receives a map from a nonempty étale covering of `S` (this is so if it extends to `S`), and such that the kernel of
`π₁(X_s) → π₁^L(X_s)` acts trivially on the fibres of its restriction to each geometric fibre `X_s`, for `s` over `U`. If `f` is locally `1`-aspherical for `L` at a point of
the section, then `Q` is trivial near this point: it has a section through each point over `X_U ×_X Spec 𝒪^{sh}`. (SGA does not suppose that `f` is flat.) -/
theorem hasSections_of_section [ConnectedSpace S] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i] [Flat f] (hf : f.IsLocallyZeroAcyclic)
    (Q : FEt XU) [IsGalois Q] (Z : FEt S) [Nonempty Z.left] (e : (ExposeV.FEt.pullback i).obj Z ⟶ (ExposeV.FEt.pullback gU).obj Q)
    (hQ : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ U) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback fU s)
      (σ : FundamentalGroup a), σ ∈ proLKernel L (FundamentalGroup a) →
        ∀ z : (ExposeV.FEt.fiber Ω a).obj ((ExposeV.FEt.pullback (pullback.fst fU s)).obj Q), σ.hom.app _ z = z)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (τ : Spec (.of Ω) ⟶ S) (hL : IsLocallyOneAsphericalAt L f (τ ≫ g).imagePoint) :
    HasSections (pullback.snd Q.hom (pullback.snd (τ ≫ g).fromSpecStrictLocalization j)) := by
  obtain ⟨σ', hσ', hσ'X⟩ := exists_strictLocalization_section hg τ
  exact hasSections_of_strictlyLocal hsq hgU hgj Q Z e hQ (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization (τ ≫ g) f)
    (isLocallyAcyclicFor_strictLocalizationMap hf (τ ≫ g)) (Scheme.Hom.geometricallyConnected_strictLocalizationMap hf (τ ≫ g)) σ' hσ' hσ'X
    (fun K _ _ t ht ↦ hL Ω (τ ≫ g) rfl K t ht)

end Main

end SGA.SGA1.ExposeXIII
