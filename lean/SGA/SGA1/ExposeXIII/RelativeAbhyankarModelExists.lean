/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.EtaleStalkProperLimit
import SGA.SGA1.ExposeXIII.RelativeAbhyankarCoordinateChart
import SGA.SGA1.ExposeXIII.RelativeAbhyankarModelDescent

/-!
# SGA 1, Exposé XIII, 5.5: every covering has a model

`exists_hasModel`: in the situation of XIII 5.5, over any base `S`, the covering `V₁` of `U₁` has a
model over an affine open `Spec R` of `S`, and hence (`exists_hasModel_fg`) over a finite type
`ℤ`-algebra. The model is an étale neighbourhood of the geometric point `x̄` on which `V₁` is already
defined, with étale coordinates `tᵢ ↦ fᵢ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace Opposite

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The strict localization does not change along an étale neighbourhood. -/
lemma exists_iso_strictLocalization {W : Scheme.{u}} (b : W ⟶ X) [Etale b] (ξ : Spec (.of Ω) ⟶ X)
    (ζ : Spec (.of Ω) ⟶ W) (h : ζ ≫ b = ξ) :
    ∃ j : Spec ξ.strictLocalization ≅ Spec ζ.strictLocalization,
      j.hom ≫ ζ.fromSpecStrictLocalization ≫ b = ξ.fromSpecStrictLocalization := by
  subst h
  exact ⟨(asIso (b.strictLocalizationMap ζ)).symm, by
    rw [← Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Iso.symm_hom, asIso_inv,
      IsIso.inv_hom_id_assoc]⟩

/-- A covering of an open subset of the strict localization is defined on an étale neighbourhood,
together with finitely many functions. -/
theorem exists_etaleNbhd_fEt {W : Scheme.{u}} (ζ : Spec (.of Ω) ⟶ W) (UW : W.Opens)
    [QuasiCompact UW.ι]
    (V : FEt ((ζ.fromSpecStrictLocalization ⁻¹ᵁ UW : (Spec ζ.strictLocalization).Opens) :
      Scheme.{u})) (s : Finset ζ.strictLocalization) :
    ∃ (Y : Scheme.{u}) (_ : IsAffine Y) (e : Y ⟶ W) (_ : Etale e)
      (m : Spec ζ.strictLocalization ⟶ Y) (VY : FEt ((e ⁻¹ᵁ UW : Y.Opens) : Scheme.{u}))
      (w : ((ζ.fromSpecStrictLocalization ⁻¹ᵁ UW : (Spec ζ.strictLocalization).Opens) :
        Scheme.{u}) ⟶ (e ⁻¹ᵁ UW : Y.Opens)),
      m ≫ e = ζ.fromSpecStrictLocalization ∧
      w ≫ (e ⁻¹ᵁ UW).ι = (ζ.fromSpecStrictLocalization ⁻¹ᵁ UW).ι ≫ m ∧
      Nonempty (V ≅ (FEt.pullback w).obj VY) ∧
      ∀ x ∈ s, ∃ y : Γ(Y, ⊤), (Scheme.ΓSpecIso _).hom (m.appTop y) = x := by
  classical
  let F := ζ.fromSpecStrictLocalization
  let U₁ := F ⁻¹ᵁ UW
  -- functions
  have haffD {k k' : ζ.AffineEtaleNbhd} (g : k ⟶ k') : IsAffineHom (ζ.affineEtaleNbhdDiagram.map g) :=
    isAffineHom_of_isAffine _
  have hrep (x : ζ.strictLocalization) : ∃ (k : ζ.AffineEtaleNbhd)
      (y : Γ(ζ.affineEtaleNbhdDiagram.obj k, ⊤)),
      (Scheme.ΓSpecIso _).hom ((ζ.affineEtaleNbhdCone.π.app k).appTop y) = x := by
    obtain ⟨hΓ⟩ := nonempty_isColimit_Γ_mapCocone ζ.affineEtaleNbhdDiagram ζ.affineEtaleNbhdCone
      ζ.isLimitAffineEtaleNbhdCone
    obtain ⟨k, y, hy⟩ := Concrete.isColimit_exists_rep _ hΓ ((Scheme.ΓSpecIso _).inv x)
    refine ⟨k.unop, y, ?_⟩
    have h₁ : (ζ.affineEtaleNbhdCone.π.app k.unop).appTop y = (Scheme.ΓSpecIso _).inv x := hy
    rw [h₁]
    exact congr($((Scheme.ΓSpecIso ζ.strictLocalization).inv_hom_id).hom x)
  choose kx yx hyx using hrep
  -- the covering
  let D := ζ.affineEtaleNbhdPullbackDiagram UW.ι
  let cone := ζ.affineEtaleNbhdPullbackCone UW.ι
  have hcone : IsLimit cone := ζ.isLimitAffineEtaleNbhdPullbackCone UW.ι
  have sqU := isPullback_morphismRestrict F UW
  let δ : (U₁ : Scheme.{u}) ≅ pullback F UW.ι := sqU.flip.isoPullback
  have hδ₁ : δ.hom ≫ pullback.fst F UW.ι = U₁.ι := sqU.flip.isoPullback_hom_fst
  have hδ₂ : δ.hom ≫ pullback.snd F UW.ι = F ∣_ UW := sqU.flip.isoPullback_hom_snd
  let V' : FEt (pullback F UW.ι) := (FEt.pullback δ.inv).obj V
  have eV : V ≅ (FEt.pullback δ.hom).obj V' :=
    ((FEt.pullbackId _).app V).symm ≪≫
      (MorphismProperty.Over.pullbackCongr δ.hom_inv_id.symm).app V ≪≫
      (MorphismProperty.Over.pullbackComp δ.hom δ.inv).app V
  let vh : V'.left ⟶ cone.pt := V'.hom
  have : IsFinite vh := V'.prop.1
  have : Etale vh := V'.prop.2
  obtain ⟨k₀, Vk, qk, ek, _, _, sqk⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_isFinite_of_etale hcone vh
  -- a common étale neighbourhood
  obtain ⟨l, hl⟩ := IsCofiltered.inf_objs_exists (insert k₀ (s.image kx))
  obtain ⟨g₀⟩ := hl (Finset.mem_insert_self _ _)
  let Y : Scheme.{u} := l.nbhd.left
  have hY : IsAffine Y := inferInstanceAs (IsAffine l.nbhd.left)
  let e : Y ⟶ W := l.nbhd.hom
  have he : Etale e := inferInstanceAs (Etale l.nbhd.hom)
  let m : Spec ζ.strictLocalization ⟶ Y := ζ.etaleNbhdHom l.nbhd l.point
  have hm : m ≫ e = F := ζ.etaleNbhdHom_comp_hom _ _
  let Q : Scheme.{u} := pullback e UW.ι
  have sqY := isPullback_morphismRestrict e UW
  let τ : ((e ⁻¹ᵁ UW : Y.Opens) : Scheme.{u}) ⟶ Q := pullback.lift (e ⁻¹ᵁ UW).ι (e ∣_ UW)
    (morphismRestrict_ι e UW).symm
  let w : (U₁ : Scheme.{u}) ⟶ (e ⁻¹ᵁ UW : Y.Opens) := sqY.lift (F ∣_ UW) (U₁.ι ≫ m) (by
    rw [Category.assoc, hm, morphismRestrict_ι])
  have hw₁ : w ≫ (e ∣_ UW) = F ∣_ UW := sqY.lift_fst _ _ _
  have hw₂ : w ≫ (e ⁻¹ᵁ UW).ι = U₁.ι ≫ m := sqY.lift_snd _ _ _
  let Vk' : FEt (D.obj k₀) := MorphismProperty.Over.mk ⊤ qk ⟨‹_›, ‹_›⟩
  let c₀ : pullback F UW.ι ⟶ D.obj k₀ := cone.π.app k₀
  have eVk : V' ≅ (FEt.pullback c₀).obj Vk' :=
    MorphismProperty.Over.isoMk sqk.isoPullback sqk.isoPullback_hom_snd
  let t : Q ⟶ D.obj k₀ := D.map g₀
  let cl : pullback F UW.ι ⟶ Q := cone.π.app l
  have hcl : cl ≫ t = c₀ := cone.w g₀
  have hcl₁ : cl ≫ pullback.fst e UW.ι = pullback.fst F UW.ι ≫ m := pullback.lift_fst _ _ _
  have hcl₂ : cl ≫ pullback.snd e UW.ι = pullback.snd F UW.ι ≫ 𝟙 _ := pullback.lift_snd _ _ _
  have hcomp : δ.hom ≫ c₀ = w ≫ τ ≫ t := by
    rw [← hcl, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hcl₁, reassoc_of% hδ₁, pullback.lift_fst, hw₂]
    · rw [Category.assoc, Category.assoc, hcl₂, Category.comp_id, hδ₂, pullback.lift_snd, hw₁]
  refine ⟨Y, hY, e, he, m, (FEt.pullback (τ ≫ t)).obj Vk', w, hm, hw₂,
    ⟨eV ≪≫ (FEt.pullback δ.hom).mapIso eVk ≪≫
      ((MorphismProperty.Over.pullbackComp δ.hom c₀).app Vk').symm ≪≫
      (MorphismProperty.Over.pullbackCongr hcomp).app Vk' ≪≫
      (MorphismProperty.Over.pullbackComp w (τ ≫ t)).app Vk'⟩, fun x hx ↦ ?_⟩
  obtain ⟨gx⟩ := hl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem kx hx))
  refine ⟨(ζ.affineEtaleNbhdDiagram.map gx).appTop (yx x), ?_⟩
  have h₁ := congrArg Scheme.Hom.appTop (ζ.affineEtaleNbhdCone.w gx)
  rw [Scheme.Hom.comp_appTop] at h₁
  have h₂ := congr($(h₁).hom (yx x))
  refine Eq.trans ?_ (hyx x)
  exact congrArg (Scheme.ΓSpecIso ζ.strictLocalization).hom h₂

/-- The inverse image of `D(∏ tᵢ)` under the coordinate morphism is `D(∏ aᵢ)`. -/
lemma coordSpec_preimage_coordOpen {A : Type u} [CommRing A] {I κ : Type} [Fintype I] (R : Type u)
    [CommRing R] (ρ : R →+* A) (a : I → A) (h : κ → A) :
    coordSpec R ρ a h ⁻¹ᵁ coordOpen R I κ = PrimeSpectrum.basicOpen (∏ i, a i) := by
  let ψ : MvPolynomial (I ⊕ κ) R →+* A := MvPolynomial.eval₂Hom ρ (Sum.elim a h)
  have h₁ (i : I) : ψ (MvPolynomial.X (Sum.inl i)) = a i := MvPolynomial.eval₂Hom_X' _ _ _
  have h₂ : ψ (∏ i : I, MvPolynomial.X (Sum.inl i)) = ∏ i, a i := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ h₁ i
  exact congrArg PrimeSpectrum.basicOpen h₂

/-- Moving an étale covering of an open subset along an isomorphism. -/
lemma exists_transport_fEt {T T' : Scheme.{u}} (j : T ≅ T') (G : T'.Opens) {U : T.Opens}
    (hU : U = j.hom ⁻¹ᵁ G) (V : FEt (U : Scheme.{u})) :
    ∃ (VG : FEt (G : Scheme.{u})) (v' : (U : Scheme.{u}) ⟶ G), v' ≫ G.ι = U.ι ≫ j.hom ∧
      Nonempty (V ≅ (FEt.pullback v').obj VG) := by
  let v' : (U : Scheme.{u}) ⟶ G := IsOpenImmersion.lift G.ι (U.ι ≫ j.hom) (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hz : U.ι z ∈ j.hom ⁻¹ᵁ G := hU ▸ z.2
    exact hz)
  have hv' : v' ≫ G.ι = U.ι ≫ j.hom := IsOpenImmersion.lift_fac _ _ _
  let v : (G : Scheme.{u}) ⟶ U := IsOpenImmersion.lift U.ι (G.ι ≫ j.inv) (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, hU]
    change j.hom ((G.ι ≫ j.inv) z) ∈ G
    rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact z.2)
  have hv : v ≫ U.ι = G.ι ≫ j.inv := IsOpenImmersion.lift_fac _ _ _
  have hvv : v' ≫ v = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, hv, reassoc_of% hv', Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  exact ⟨(FEt.pullback v).obj V, v', hv',
    ⟨((FEt.pullbackId _).app V).symm ≪≫ (MorphismProperty.Over.pullbackCongr hvv.symm).app V ≪≫
      (MorphismProperty.Over.pullbackComp v' v).app V⟩⟩

/-- A model from an étale coordinate chart `W = Spec B` whose strict localization is `Spec A`. -/
theorem hasModel_of_chart {A : CommRingCat.{u}} {I κ : Type} [Fintype I] [Finite κ] {a : I → A}
    {h : κ → A} {R : Type u} [CommRing R] {ρ : R →+* A} {B : CommRingCat.{u}}
    (ζ : Spec (.of Ω) ⟶ Spec B) (qW : Spec B ⟶ Spec (.of (MvPolynomial (I ⊕ κ) R))) [Etale qW]
    (j : Spec A ≅ Spec ζ.strictLocalization) {U₁ : (Spec A).Opens} (V₁ : FEt (U₁ : Scheme.{u}))
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i))
    (hcoord : (j.hom ≫ ζ.fromSpecStrictLocalization) ≫ qW = coordSpec R ρ a h) (s : Finset A) :
    HasModel κ R ρ a V₁ s := by
  classical
  let UW : (Spec B).Opens := qW ⁻¹ᵁ coordOpen R I κ
  have hUW : IsAffineOpen UW := IsAffineOpen.preimage (IsAffineOpen.Spec_basicOpen _) qW
  have : IsAffine (UW : Scheme.{u}) := hUW
  have : IsAffineHom UW.ι := isAffineHom_of_isAffine _
  let G : (Spec ζ.strictLocalization).Opens := ζ.fromSpecStrictLocalization ⁻¹ᵁ UW
  have hU₁ : U₁ = j.hom ⁻¹ᵁ G := by
    have h₁ : j.hom ⁻¹ᵁ G = ((j.hom ≫ ζ.fromSpecStrictLocalization) ≫ qW) ⁻¹ᵁ coordOpen R I κ := rfl
    rw [h₁, hcoord, hU]
    exact (coordSpec_preimage_coordOpen R ρ a h).symm
  obtain ⟨VG, v', hv', ⟨eG⟩⟩ := exists_transport_fEt j G hU₁ V₁
  let J' : A ⟶ ζ.strictLocalization := Spec.preimage j.inv
  let J : ζ.strictLocalization ⟶ A := Spec.preimage j.hom
  have hJ : J' ≫ J = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Iso.hom_inv_id, Spec.map_id]
  obtain ⟨Y, hY, e, he, m, VY, w, hm, hw, ⟨eY⟩, hs⟩ :=
    exists_etaleNbhd_fEt ζ UW VG (s.image J'.hom)
  refine ⟨h, Y, hY, e ≫ qW, inferInstance, j.hom ≫ m, VY, v' ≫ w, ?_, ?_,
    ⟨eG ≪≫ (FEt.pullback v').mapIso eY ≪≫ ((MorphismProperty.Over.pullbackComp v' w).app VY).symm⟩,
    fun x hx ↦ ?_⟩
  · rw [← hcoord, Category.assoc, Category.assoc, reassoc_of% hm]
  · change (v' ≫ w) ≫ (e ⁻¹ᵁ UW).ι = _
    rw [Category.assoc, hw]
    change v' ≫ G.ι ≫ m = _
    rw [reassoc_of% hv']
  · obtain ⟨y, hy⟩ := hs (J'.hom x) (Finset.mem_image_of_mem _ hx)
    refine ⟨y, ?_⟩
    have h₁ : (j.hom ≫ m).appTop ≫ (Scheme.ΓSpecIso A).hom =
        m.appTop ≫ (Scheme.ΓSpecIso ζ.strictLocalization).hom ≫ J := by
      rw [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_naturality, Spec.map_preimage]
    refine (congr($(h₁).hom y)).trans ?_
    change J.hom ((Scheme.ΓSpecIso ζ.strictLocalization).hom (m.appTop y)) = x
    rw [hy]
    exact congr($(hJ).hom x)

/-- The ring homomorphism `𝒪^{sh}_{S,s̄} → 𝒪^{sh}_{X,x̄}`. -/
noncomputable def strictLocalizationHom (p : X ⟶ S) (ξ : Spec (.of Ω) ⟶ X) :
    (ξ ≫ p).strictLocalization ⟶ ξ.strictLocalization :=
  Spec.preimage (p.strictLocalizationMap ξ)

lemma specMap_strictLocalizationHom (p : X ⟶ S) (ξ : Spec (.of Ω) ⟶ X) :
    Spec.map (strictLocalizationHom p ξ) = p.strictLocalizationMap ξ :=
  Spec.map_preimage _

/-- **Every covering has a model over an affine open of `S`.** -/
theorem exists_hasModel (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))
    (hf : IsStrictNormalCrossings p f) (ξ : Spec (.of Ω) ⟶ X)
    (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}]
    (V₁ : FEt (complementOpens ξ f : Scheme.{u})) (s : Finset ξ.strictLocalization) :
    ∃ (R : CommRingCat.{u}) (ρ : R →+* (ξ ≫ p).strictLocalization) (k : ℕ),
      HasModel (Fin k) R ((strictLocalizationHom p ξ).hom.comp ρ)
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) V₁ s := by
  classical
  let A := ξ.strictLocalization
  let a (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) : A := toStrictLocalizationTop ξ (f i)
  obtain ⟨R, bS, _, k, B, b, _, θ, hθ, hxb, hθp, hθX⟩ :=
    exists_etale_coordinates p f hf ξ.imagePoint hξ
  let W : Scheme.{u} := Spec B
  let qW : W ⟶ Spec (.of (MvPolynomial ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} ⊕ Fin k) R)) :=
    Spec.map (CommRingCat.ofHom θ)
  have hqW : Etale qW := HasRingHomProperty.Spec_iff.mpr hθ
  -- the geometric point of `W`
  have hrange : Set.range ξ ⊆ Set.range b := by
    rintro _ ⟨y, rfl⟩
    rw [ξ.apply_eq_imagePoint y]
    exact hxb
  let ζ : Spec (.of Ω) ⟶ W := IsOpenImmersion.lift b ξ hrange
  have hζ : ζ ≫ b = ξ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨j, hj⟩ := exists_iso_strictLocalization b ξ ζ hζ
  let F := ζ.fromSpecStrictLocalization
  let mW : Spec A ⟶ W := j.hom ≫ F
  have hmW : mW ≫ b = ξ.fromSpecStrictLocalization := by rw [Category.assoc, hj]
  let μ : B ⟶ A := Spec.preimage mW
  have hμ : Spec.map μ = mW := Spec.map_preimage _
  have hμa (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
      μ.hom (θ (MvPolynomial.X (Sum.inl i))) = a i := by
    rw [hθX]
    have h₁ : b.appTop ≫ (Scheme.ΓSpecIso B).hom ≫ μ =
        ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso A).hom := by
      rw [← Scheme.ΓSpecIso_naturality, hμ, ← Category.assoc, ← Scheme.Hom.comp_appTop, hmW]
    exact congr($(h₁).hom (f i))
  -- `R → 𝒪^{sh}_{S,s̄}`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R ⟶ (ξ ≫ p).strictLocalization,
      Spec.map ρ ≫ bS = (ξ ≫ p).fromSpecStrictLocalization := by
    have hs : (ξ ≫ p).imagePoint ∈ bS.opensRange := by
      obtain ⟨y, hy⟩ := hxb
      rw [Scheme.Hom.imagePoint_comp, ← hy, ← Scheme.Hom.comp_apply, ← hθp, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    have hr : Set.range (ξ ≫ p).fromSpecStrictLocalization ⊆ Set.range bS := by
      rintro _ ⟨y, rfl⟩
      exact fromSpecStrictLocalization_mem_opens (ξ ≫ p) hs y
    exact ⟨Spec.preimage (IsOpenImmersion.lift bS _ hr), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  have hρα : ρ ≫ strictLocalizationHom p ξ =
      CommRingCat.ofHom (θ.comp MvPolynomial.C) ≫ μ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, specMap_strictLocalizationHom, hμ, ← cancel_mono bS,
      Category.assoc, Category.assoc, hρ, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization,
      hθp, reassoc_of% hmW]
  let h (v : Fin k) : A := μ.hom (θ (MvPolynomial.X (Sum.inr v)))
  have hcoord : mW ≫ qW = coordSpec R ((strictLocalizationHom p ξ).hom.comp ρ.hom) a h := by
    rw [← hμ]
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    refine MvPolynomial.ringHom_ext (fun x ↦ ?_) (fun v ↦ ?_)
    · have h₁ := congr($(hρα).hom x)
      change μ.hom (θ (MvPolynomial.C x)) = MvPolynomial.eval₂Hom _ _ (MvPolynomial.C x)
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      exact h₁.symm
    · change μ.hom (θ (MvPolynomial.X v)) = MvPolynomial.eval₂Hom _ _ (MvPolynomial.X v)
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rcases v with i | v
      · exact hμa i
      · rfl
  exact ⟨R, ρ.hom, k, hasModel_of_chart ζ qW j V₁
    (fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f) hcoord s⟩

/-- **Every covering has a model over a finite type `ℤ`-algebra**, XIII 5.5 over any base. -/
theorem exists_hasModel_fg (p : X ⟶ S) {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))
    (hf : IsStrictNormalCrossings p f) (ξ : Spec (.of Ω) ⟶ X)
    (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    [Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}}]
    (V₁ : FEt (complementOpens ξ f : Scheme.{u})) (s : Finset ξ.strictLocalization) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra.FiniteType ℤ R₀)
      (ρ : R₀ →+* (ξ ≫ p).strictLocalization) (k : ℕ),
      HasModel (Fin k) R₀ ((strictLocalizationHom p ξ).hom.comp ρ)
        (fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)) V₁ s := by
  obtain ⟨R, ρ, k, H⟩ := exists_hasModel p f hf ξ hξ V₁ s
  obtain ⟨R₀, hfg, H₀⟩ := H.exists_fg
  exact ⟨R₀, inferInstance, (Subalgebra.fg_iff_finiteType _).mp hfg,
    ρ.comp R₀.val.toRingHom, k, H₀⟩

end SGA.SGA1.ExposeXIII
