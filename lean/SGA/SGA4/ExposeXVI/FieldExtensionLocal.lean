/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.Foundations.Smooth.GenericSmoothness
import SGA.SGA1.ExposeX.BaseChangeAlgClosed
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth
import SGA.SGA4.ExposeXVI.UnionSmoothConnected

/-!
# SGA 4 XVI 1.5: `Spec K → Spec k` is locally `1`-aspherical

Let `K` be an extension of a perfect field `k`. Then `Spec K → Spec k` is universally locally `1`-aspherical for every set of primes which are invertible in `k`
(`isUniversallyLocallyOneAspherical_of_perfectField`). This is the first half of XVI 1.5, for sets and groups.

The field `K` is the union of smooth `k`-algebras. SGA takes a limit of acyclic morphisms (XV 1.13). Here we look at the rings: each finite subset of a strict localization
of `X_K` lies in the image of a smooth algebra over a strict localization of `X` (`exists_smooth_flat_of_isLimit`). Then the theorem on unions of smooth algebras applies.
-/

universe u

open CategoryTheory Limits Opposite IsLocalRing AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme (Etale)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- As in `SGA.Foundations.StrictLocalizationFunctorial`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

/-- A field is flat over its subrings. -/
lemma flat_of_injective_field (A K : Type u) [CommRing A] [Field K] [Algebra A K] (hA : Function.Injective (algebraMap A K)) : Module.Flat A K := by
  have hdom : IsDomain A := hA.isDomain (algebraMap A K)
  let Q := FractionRing A
  let φ : Q →+* K := IsFractionRing.lift (K := Q) hA
  have hφ : φ.comp (algebraMap A Q) = algebraMap A K := RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap hA x
  have h₁ : (algebraMap A Q).Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat Q (nonZeroDivisors A))
  have h₂ : φ.Flat := by
    let _ : Algebra Q K := φ.toAlgebra
    have h₃ : Module.Flat Q K := Module.Flat.of_free
    exact h₃
  rw [← RingHom.flat_algebraMap_iff, ← hφ]
  exact h₁.comp h₂

/-- If `f ≫ g` is flat and `g` is weakly étale, then `f` is flat. -/
lemma flat_of_comp_weaklyEtale {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [WeaklyEtale g] [Flat (f ≫ g)] : Flat f := by
  have h₁ : pullback.lift f (𝟙 X) (by rw [Category.id_comp]) ≫ pullback.fst g (f ≫ g) = f := pullback.lift_fst _ _ _
  have h₂ : IsPullback f (pullback.lift f (𝟙 X) (by rw [Category.id_comp])) (pullback.diagonal g)
      (pullback.map g (f ≫ g) g g (𝟙 Y) f (𝟙 Z) (by simp) (by simp)) := by
    refine IsPullback.of_bot (h₁₁ := f) (h₂₁ := pullback.map g (f ≫ g) g g (𝟙 Y) f (𝟙 Z) (by simp) (by simp)) (h₃₁ := f) (v₁₁ := pullback.lift f (𝟙 X) (by rw [Category.id_comp]))
      (v₂₁ := pullback.snd g (f ≫ g)) (v₁₂ := pullback.diagonal g) (v₂₂ := pullback.snd g g) ?_ ?_ ?_
    · rw [pullback.lift_snd, pullback.diagonal_snd]
      exact IsPullback.of_vert_isIso ⟨by simp⟩
    · apply pullback.hom_ext <;> simp
      exact (Category.id_comp f).symm
    · have h₃ : IsPullback (pullback.map g (f ≫ g) g g (𝟙 Y) f (𝟙 Z) (by simp) (by simp) ≫ pullback.fst g g) (pullback.snd g (f ≫ g)) g (f ≫ g) := by
        simpa using IsPullback.of_hasPullback g (f ≫ g)
      exact (IsPullback.of_right (h₁₂ := pullback.fst g g) (h₂₂ := g) (h₂₁ := f) (v₁₃ := g) h₃ (by simp) (IsPullback.of_hasPullback g g))
  have h₄ : Flat (pullback.lift f (𝟙 X) (by rw [Category.id_comp]) : X ⟶ pullback g (f ≫ g)) := MorphismProperty.of_isPullback h₂ inferInstance
  rw [← h₁]
  infer_instance

/-- Let `h : X' ⟶ X` be a morphism which is, near a geometric point `ξ` of `X'`, a limit of smooth affine schemes over an affine open subset `V` of `X`, with flat
projections. Every finite subset of the strict localization of `X'` lies in the image of a smooth algebra over the strict localization of `X`, over which it is flat. -/
theorem exists_smooth_flat_of_isLimit {X' X : Scheme.{u}} (h : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X') {V : Scheme.{u}} [IsAffine V]
    (iV : V ⟶ X) [IsOpenImmersion iV] {I : Type u} [SmallCategory I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
    [∀ i, IsAffine (E.obj i)] {c : Cone E} (hc : IsLimit c) (j : c.pt ⟶ X') [Etale j] (t : ∀ i, E.obj i ⟶ V) (htj : ∀ i, c.π.app i ≫ t i ≫ iV = j ≫ h)
    (hflat : ∀ i, Flat (c.π.app i)) (hsm : ∀ i, ∃ (k : I) (_ : k ⟶ i), Smooth (t k)) (ξU : Spec (.of Ω) ⟶ c.pt) (hξU : ξU ≫ j = ξ) (W : Finset ξ.strictLocalization) :
    letI := (strictLocalizationHom h ξ).hom.toAlgebra
    ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra (ξ ≫ h).strictLocalization Y) (_ : Algebra.Smooth (ξ ≫ h).strictLocalization Y)
      (m : Y →ₐ[(ξ ≫ h).strictLocalization] ξ.strictLocalization), (m : Y →+* ξ.strictLocalization).Flat ∧ ∀ w ∈ W, w ∈ Set.range m := by
  classical
  let _ : Algebra (ξ ≫ h).strictLocalization ξ.strictLocalization := (strictLocalizationHom h ξ).hom.toAlgebra
  -- the strict localization of `X` maps to `V`
  let o : Spec (ξ ≫ h).strictLocalization ⟶ X := (ξ ≫ h).fromSpecStrictLocalization
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  have hoV : Set.range o ⊆ Set.range iV := by
    have h1 : o ⁻¹ᵁ iV.opensRange = ⊤ := by
      refine Scheme.preimage_eq_top_of_closedPoint_mem o ?_
      rw [(ξ ≫ h).fromSpecStrictLocalization_closedPoint]
      have h2 : ξ ≫ h = (ξU ≫ c.π.app i₀ ≫ t i₀) ≫ iV := by
        rw [Category.assoc, Category.assoc, htj, ← Category.assoc, hξU]
      rw [← (ξ ≫ h).apply_eq_imagePoint (closedPoint Ω), h2, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rintro _ ⟨z, rfl⟩
    have h2 : z ∈ o ⁻¹ᵁ iV.opensRange := h1 ▸ trivial
    exact h2
  let oV : Spec (ξ ≫ h).strictLocalization ⟶ V := IsOpenImmersion.lift iV o hoV
  have hoV' : oV ≫ iV = o := IsOpenImmersion.lift_fac _ _ _
  -- an étale neighbourhood on which the elements of `W` are defined
  let NU : X'.Etale := Etale.mk j
  obtain ⟨kU, ⟨gU⟩⟩ := ξ.exists_affineEtaleNbhdFunctor_hom ⟨NU, (ξ.pointSmallEtaleFiberEquiv NU).symm ⟨ξU, hξU⟩⟩
  let D := ξ.affineEtaleNbhdDiagram
  let cone := ξ.affineEtaleNbhdCone
  have haff : ∀ k, IsAffine (D.obj k) := fun k => inferInstance
  have haffh : ∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a) := fun a => isAffineHom_of_isAffine _
  obtain ⟨hΓ⟩ := nonempty_isColimit_Γ_mapCocone D cone ξ.isLimitAffineEtaleNbhdCone
  have hrep : ∀ w : ξ.strictLocalization, ∃ (k : ξ.AffineEtaleNbhd) (y : Γ(D.obj k, ⊤)),
      (Scheme.ΓSpecIso ξ.strictLocalization).hom ((cone.π.app k).appTop y) = w := fun w => by
    obtain ⟨k, y, hy⟩ := Concrete.isColimit_exists_rep _ hΓ ((Scheme.ΓSpecIso ξ.strictLocalization).inv w)
    refine ⟨k.unop, y, ?_⟩
    have h1 : (cone.π.app k.unop).appTop y = (Scheme.ΓSpecIso ξ.strictLocalization).inv w := hy
    rw [h1]
    exact congr(($((Scheme.ΓSpecIso ξ.strictLocalization).inv_hom_id)).hom w)
  choose k y hy using hrep
  obtain ⟨l, hl⟩ := IsCofiltered.inf_objs_exists (insert kU (W.image k))
  obtain ⟨gl⟩ := hl (Finset.mem_insert_self kU _)
  have hlw : ∀ w ∈ W, ∃ z : Γ(D.obj l, ⊤), (Scheme.ΓSpecIso ξ.strictLocalization).hom ((cone.π.app l).appTop z) = w := fun w hw => by
    obtain ⟨a⟩ := hl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem k hw))
    refine ⟨(D.map a).appTop (y w), ?_⟩
    have h1 := congrArg Scheme.Hom.appTop (cone.w a)
    rw [Scheme.Hom.comp_appTop] at h1
    have h2 : (cone.π.app l).appTop ((D.map a).appTop (y w)) = (cone.π.app (k w)).appTop (y w) := congr(($h1).hom (y w))
    rw [h2, hy]
  let N : Scheme.{u} := l.nbhd.left
  have hNaff : IsAffine N := haff l
  let a : N ⟶ X' := l.nbhd.hom
  have ha : Etale a := l.nbhd.prop
  let G := ξ.affineEtaleNbhdFunctor.map gl ≫ gU
  let b : N ⟶ c.pt := G.1.left
  have hb : b ≫ j = a := Over.w ((Etale.forget X').map G.1)
  have hbe : Etale b := by
    have : Etale (b ≫ j) := by rw [hb]; exact ha
    exact Etale.of_comp b j
  let cN : Spec ξ.strictLocalization ⟶ N := ξ.etaleNbhdHom l.nbhd l.point
  have hca : cN ≫ a = ξ.fromSpecStrictLocalization := ξ.etaleNbhdHom_comp_hom l.nbhd l.point
  have hwc : WeaklyEtale cN := by
    have : WeaklyEtale (cN ≫ a) := by
      rw [hca]
      exact Scheme.Hom.weaklyEtale_fromSpecStrictLocalization ξ
    exact WeaklyEtale.of_comp cN a
  -- the neighbourhood comes from a finite level
  obtain ⟨i, Ni, q, e, hNi, hq, hpb⟩ :=
    Scheme.exists_isPullback_of_isLimit_of_isAffine_of_hasRingHomProperty (P := @Etale) CommRingCat.colimitDescends_etale hc b hbe
  have hqa : IsAffineHom q := isAffineHom_of_isAffine _
  have hdaff : ∀ k' : Over i, IsAffine ((Scheme.baseChangeDiagramOver E q).obj k') := fun k' => by
    have : IsAffineHom (pullback.snd q (E.map k'.hom)) := inferInstance
    exact isAffine_of_isAffineHom (pullback.snd q (E.map k'.hom))
  have hdc : ∀ k', CompactSpace ((Scheme.baseChangeDiagramOver E q).obj k') := fun k' => inferInstance
  have hdqs : ∀ k', QuasiSeparatedSpace ((Scheme.baseChangeDiagramOver E q).obj k') := fun k' => inferInstance
  obtain ⟨hΓN⟩ := nonempty_isColimit_Γ_mapCocone (Scheme.baseChangeDiagramOver E q) (Scheme.baseChangeConeOver hpb) (Scheme.isLimitBaseChangeConeOver hc hpb)
  have hrepN : ∀ z : Γ(N, ⊤), ∃ (k' : Over i) (y' : Γ((Scheme.baseChangeDiagramOver E q).obj k', ⊤)), ((Scheme.baseChangeConeOver hpb).π.app k').appTop y' = z :=
    fun z => by
      obtain ⟨k', y', hy'⟩ := Concrete.isColimit_exists_rep _ hΓN z
      exact ⟨k'.unop, y', hy'⟩
  choose! z hz using hlw
  choose k' y' hy' using hrepN
  obtain ⟨l', hl'⟩ := IsCofiltered.inf_objs_exists (W.image fun w => k' (z w))
  obtain ⟨s₀, as, hs₀⟩ := hsm l'.left
  let s : Over i := Over.mk (as ≫ l'.hom)
  let bs : s ⟶ l' := Over.homMk as rfl
  have hsw : ∀ w ∈ W, ∃ z' : Γ((Scheme.baseChangeDiagramOver E q).obj s, ⊤), ((Scheme.baseChangeConeOver hpb).π.app s).appTop z' = z w := fun w hw => by
    obtain ⟨d⟩ := hl' (Finset.mem_image_of_mem _ hw)
    refine ⟨((Scheme.baseChangeDiagramOver E q).map (bs ≫ d)).appTop (y' (z w)), ?_⟩
    have h1 := congrArg Scheme.Hom.appTop ((Scheme.baseChangeConeOver hpb).w (bs ≫ d))
    rw [Scheme.Hom.comp_appTop] at h1
    have h2 : ((Scheme.baseChangeConeOver hpb).π.app s).appTop (((Scheme.baseChangeDiagramOver E q).map (bs ≫ d)).appTop (y' (z w))) =
        ((Scheme.baseChangeConeOver hpb).π.app (k' (z w))).appTop (y' (z w)) := congr(($h1).hom (y' (z w)))
    rw [h2, hy']
  let Ns : Scheme.{u} := (Scheme.baseChangeDiagramOver E q).obj s
  have hNsaff : IsAffine Ns := hdaff s
  let πs : N ⟶ Ns := (Scheme.baseChangeConeOver hpb).π.app s
  let qs : Ns ⟶ E.obj s₀ := pullback.snd q (E.map s.hom)
  have hqs : Etale qs := inferInstanceAs (Etale (pullback.snd q (E.map s.hom)))
  have hsq : IsPullback πs b qs (c.π.app s₀) := Scheme.isPullback_baseChangeCone hpb s
  have hπs : Flat πs := MorphismProperty.of_isPullback hsq.flip (hflat s₀)
  let g : Ns ⟶ V := qs ≫ t s₀
  have hgs : Smooth g := inferInstance
  let d : Spec ξ.strictLocalization ⟶ Ns := cN ≫ πs
  have hd : Flat d := inferInstance
  let slm : Spec ξ.strictLocalization ⟶ Spec (ξ ≫ h).strictLocalization := h.strictLocalizationMap ξ
  have hslm : slm ≫ o = ξ.fromSpecStrictLocalization ≫ h := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ h
  have hcomm : d ≫ g = slm ≫ oV := by
    have h1 : πs ≫ qs = b ≫ c.π.app s₀ := hsq.w
    have h2 : (d ≫ g) ≫ iV = ξ.fromSpecStrictLocalization ≫ h := by
      change ((cN ≫ πs) ≫ qs ≫ t s₀) ≫ iV = _
      simp only [Category.assoc]
      rw [reassoc_of% h1, htj, reassoc_of% hb, reassoc_of% hca]
    rw [← cancel_mono iV, h2, Category.assoc, hoV', hslm]
  -- the base change of the neighbourhood
  let Z : Scheme.{u} := pullback g oV
  let hZ : Spec ξ.strictLocalization ⟶ Z := pullback.lift d slm hcomm
  have hZaff : IsAffine Z := inferInstance
  have hfst : hZ ≫ pullback.fst g oV = d := pullback.lift_fst _ _ _
  have hsnd : hZ ≫ pullback.snd g oV = slm := pullback.lift_snd _ _ _
  have hwo : WeaklyEtale oV := by
    have : WeaklyEtale (oV ≫ iV) := by
      rw [hoV']
      exact Scheme.Hom.weaklyEtale_fromSpecStrictLocalization (ξ ≫ h)
    exact WeaklyEtale.of_comp oV iV
  have hwfst : WeaklyEtale (pullback.fst g oV) := inferInstance
  have hZflat : Flat hZ := by
    have : Flat (hZ ≫ pullback.fst g oV) := by rw [hfst]; exact hd
    exact flat_of_comp_weaklyEtale hZ (pullback.fst g oV)
  -- the rings
  let ε : Spec Γ(Z, ⊤) ⟶ Z := Z.isoSpec.inv
  let ψ : (ξ ≫ h).strictLocalization ⟶ Γ(Z, ⊤) := Spec.preimage (ε ≫ pullback.snd g oV)
  have hψ : Spec.map ψ = ε ≫ pullback.snd g oV := Spec.map_preimage _
  let m : Γ(Z, ⊤) ⟶ ξ.strictLocalization := Spec.preimage (hZ ≫ Z.isoSpec.hom)
  have hm : Spec.map m = hZ ≫ Z.isoSpec.hom := Spec.map_preimage _
  have hψm : ψ ≫ m = strictLocalizationHom h ξ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hm, hψ, specMap_strictLocalizationHom, Category.assoc, Iso.hom_inv_id_assoc, hsnd]
  let _ : Algebra (ξ ≫ h).strictLocalization Γ(Z, ⊤) := ψ.hom.toAlgebra
  have hsmooth : Algebra.Smooth (ξ ≫ h).strictLocalization Γ(Z, ⊤) := by
    have h1 : Smooth (Spec.map ψ) := by
      rw [hψ]
      infer_instance
    have h2 : ψ.hom.Smooth := HasRingHomProperty.Spec_iff.mp h1
    exact h2
  let m' : Γ(Z, ⊤) →ₐ[(ξ ≫ h).strictLocalization] ξ.strictLocalization :=
    { m.hom with commutes' := fun r => congr(($hψm).hom r) }
  refine ⟨Γ(Z, ⊤), inferInstance, inferInstance, hsmooth, m', ?_, fun w hw => ?_⟩
  · have h1 : Flat (Spec.map m) := by
      rw [hm]
      infer_instance
    exact Flat.SpecMap_iff.mp h1
  · obtain ⟨z', hz'⟩ := hsw w hw
    refine ⟨(pullback.fst g oV).appTop z', ?_⟩
    have h1 : m = hZ.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom := by
      apply Spec.map_injective
      rw [hm, Spec.map_comp, ← Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom]
    have h2 : hZ.appTop ((pullback.fst g oV).appTop z') = cN.appTop (z w) := by
      have h3 := congrArg Scheme.Hom.appTop hfst
      rw [Scheme.Hom.comp_appTop] at h3
      have h4 : hZ.appTop ((pullback.fst g oV).appTop z') = d.appTop z' := congr(($h3).hom z')
      rw [h4, Scheme.Hom.comp_appTop]
      exact congrArg cN.appTop hz'
    change m ((pullback.fst g oV).appTop z') = w
    rw [h1]
    change (Scheme.ΓSpecIso ξ.strictLocalization).hom (hZ.appTop ((pullback.fst g oV).appTop z')) = w
    rw [h2]
    exact hz w hw

/-- If the strict localization of `X'` at `ξ` is a union of smooth algebras over the strict localization of `X`, as in `exists_smooth_flat_of_isLimit`, then the Milnor
fibres of `h : X' ⟶ X` at `ξ` and at algebraic geometric points are `1`-aspherical. -/
theorem isOneAspherical_milnorFibre_of_smooth_flat {X' X : Scheme.{u}} (h : X' ⟶ X) [Flat h] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X')
    (hU : letI := (strictLocalizationHom h ξ).hom.toAlgebra
      ∀ W : Finset ξ.strictLocalization, ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra (ξ ≫ h).strictLocalization Y)
        (_ : Algebra.Smooth (ξ ≫ h).strictLocalization Y) (m : Y →ₐ[(ξ ≫ h).strictLocalization] ξ.strictLocalization),
          (m : Y →+* ξ.strictLocalization).Flat ∧ ∀ w ∈ W, w ∈ Set.range m)
    {K : Type u} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (ξ ≫ h).strictLocalization) (ht : t.IsAlgebraicPoint) (L : Set ℕ)
    (hL : ∀ ℓ ∈ L, IsUnit (ℓ : (ξ ≫ h).strictLocalization)) : IsOneAspherical L (pullback (h.strictLocalizationMap ξ) t) := by
  obtain ⟨κ, rfl⟩ := Spec.map_surjective t
  let O₀ := (ξ ≫ h).strictLocalization
  let C₀ := ξ.strictLocalization
  let _ : Algebra O₀ C₀ := (strictLocalizationHom h ξ).hom.toAlgebra
  let _ : Algebra O₀ K := κ.hom.toAlgebra
  have hlocal : IsLocalHom (algebraMap O₀ C₀) := isLocalHom_strictLocalizationHom h ξ
  have hflat : Module.Flat O₀ C₀ := by
    have h1 : Flat (Spec.map (strictLocalizationHom h ξ)) := by
      rw [specMap_strictLocalizationHom]
      exact Scheme.Hom.flat_strictLocalizationMap ξ h
    exact Flat.SpecMap_iff.mp h1
  let e : pullback (h.strictLocalizationMap ξ) (Spec.map κ) ≅ Spec (.of (C₀ ⊗[O₀] K)) :=
    pullback.congrHom (specMap_strictLocalizationHom h ξ).symm rfl ≪≫ pullbackSpecIso O₀ C₀ K
  refine ObjectProperty.prop_of_iso (IsOneAspherical L) e.symm ?_
  exact isOneAspherical_spec_tensorProduct_of_smooth hU (fun z => exists_polynomial_of_isAlgebraicPoint κ ht z) L hL

section Field

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {h : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
  (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include hsq

/-- Let `K` be an extension of a perfect field `k`. Every finite subset of a strict localization of `X_K` lies in the image of a smooth algebra over a strict
localization of `X`, over which it is flat. -/
theorem exists_smooth_flat_fieldExtension [PerfectField k] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X') (W : Finset ξ.strictLocalization) :
    letI := (strictLocalizationHom h ξ).hom.toAlgebra
    ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra (ξ ≫ h).strictLocalization Y) (_ : Algebra.Smooth (ξ ≫ h).strictLocalization Y)
      (m : Y →ₐ[(ξ ≫ h).strictLocalization] ξ.strictLocalization), (m : Y →+* ξ.strictLocalization).Flat ∧ ∀ w ∈ W, w ∈ Set.range m := by
  -- an affine open subset of `X`
  obtain ⟨V, hV, hξV⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ (ξ ≫ h).imagePoint ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hV', -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ξ ≫ h).imagePoint) isOpen_univ
    exact ⟨V, hV, hV'⟩
  have hVaff : IsAffine (V : Scheme.{u}) := hV
  let ρ : CommRingCat.of k ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap k K)
  let fV : (V : Scheme.{u}) ⟶ Spec (.of k) := V.ι ≫ f
  let c := Scheme.pullbackSpecCone (ExposeX.fgSubalgebraAlgebraMap k K) fV (c := ExposeX.fgSubalgebraCocone k K) ρ (fun _ ↦ rfl)
  have hc : IsLimit c := Scheme.isLimitPullbackSpecCone _ _ _ _ (ExposeX.isColimitFgSubalgebraCocone k K)
  let j : c.pt ⟶ X' := hsq.lift (pullback.fst fV (Spec.map ρ) ≫ V.ι) (pullback.snd fV (Spec.map ρ)) (by
    rw [Category.assoc]
    exact pullback.condition)
  have hj₁ : j ≫ h = pullback.fst fV (Spec.map ρ) ≫ V.ι := hsq.lift_fst _ _ _
  have hj₂ : j ≫ f' = pullback.snd fV (Spec.map ρ) := hsq.lift_snd _ _ _
  have hpj : IsPullback j (pullback.fst fV (Spec.map ρ)) h V.ι := by
    refine IsPullback.of_right (h₁₂ := f') (h₂₂ := f) (v₁₃ := Spec.map ρ) ?_ hj₁ hsq.flip
    rw [hj₂]
    exact (IsPullback.of_hasPullback fV (Spec.map ρ)).flip
  have hje : AlgebraicGeometry.Etale j := MorphismProperty.of_isPullback hpj.flip inferInstance
  -- the point lies in the open subset
  have hξU : Set.range ξ ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    have h1 : h (ξ z) ∈ V := by
      rw [← Scheme.Hom.comp_apply, (ξ ≫ h).apply_eq_imagePoint]
      exact hξV
    obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := V.ι) (ξ z) ⟨h (ξ z), h1⟩ rfl
    refine ⟨hpj.isoPullback.inv y, ?_⟩
    rw [← Scheme.Hom.comp_apply, hpj.isoPullback_inv_fst, hy]
  have hjo : IsOpenImmersion j := MorphismProperty.of_isPullback hpj.flip inferInstance
  let ξU : Spec (.of Ω) ⟶ c.pt := IsOpenImmersion.lift j ξ hξU
  have hEaff : ∀ i, IsAffine ((Scheme.pullbackSpecDiagram (ExposeX.fgSubalgebraAlgebraMap k K) fV).obj i) := fun i ↦
    inferInstanceAs (IsAffine (pullback fV _))
  have hπ : ∀ i, c.π.app i ≫ pullback.fst fV _ = pullback.fst fV (Spec.map ρ) := fun i ↦ by
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  refine exists_smooth_flat_of_isLimit h ξ V.ι hc j (fun i ↦ pullback.fst fV _) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ξU (IsOpenImmersion.lift_fac _ _ _) W
  · rw [reassoc_of% (hπ i), hj₁]
  · -- `K` is flat over its subalgebras
    let A : Subalgebra k K := i.unop.1
    have hflat : Module.Flat A K := flat_of_injective_field A K Subtype.val_injective
    have h2 : Flat (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := Flat.SpecMap_iff.mpr hflat
    exact MorphismProperty.of_isPullback (Scheme.isPullback_pullbackMap fV _ _ _ (by
      rw [← Spec.map_comp]
      rfl)).flip h2
  · obtain ⟨B, hAB, hB, hsm⟩ := Subalgebra.exists_le_fg_smooth i.unop.1 i.unop.2
    refine ⟨op ⟨B, hB⟩, (homOfLE hAB).op, ?_⟩
    have h1 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hsm)
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback fV (Spec.map (CommRingCat.ofHom (algebraMap k B)))).flip h1

end Field

/-- **XVI.1.5**, first half, for sets and groups: let `K` be an extension of a perfect field `k`. Then `Spec K ⟶ Spec k` is universally locally `1`-aspherical for the set
`L` of the primes which are invertible in `k`. (SGA: any field `k`; it reduces to the perfect case.) The Milnor fibres are taken at algebraic geometric points. -/
theorem isUniversallyLocallyOneAspherical_of_perfectField (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    IsUniversallyLocallyOneAspherical (primesInvertibleOn (Spec (.of k))) (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  intro S X' g g' h hsq
  have hflat : Flat h := MorphismProperty.of_isPullback hsq inferInstance
  intro Ω _ _ ξ K' _ _ t ht
  exact isOneAspherical_milnorFibre_of_smooth_flat h ξ (exists_smooth_flat_fieldExtension hsq.flip ξ) t ht _ fun ℓ hℓ =>
    isUnit_natCast_strictLocalization g (ξ ≫ h) hℓ

/-- If `k` is perfect, `X_K ⟶ X` is locally `0`-acyclic for every `k`-scheme `X`. -/
theorem isLocallyZeroAcyclic_fieldExtension {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {h : X' ⟶ X}
    {f' : X' ⟶ Spec (.of K)} (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) : h.IsLocallyZeroAcyclic :=
  IsLocallyOneAspherical.isLocallyZeroAcyclic (L := primesInvertibleOn (Spec (.of k)))
    (isUniversallyLocallyOneAspherical_of_perfectField k K f f' h hsq.flip)

end SGA.SGA4.ExposeXVI
