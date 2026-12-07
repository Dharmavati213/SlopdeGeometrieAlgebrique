/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth
import SGA.SGA1.ExposeXIII.LocalAsphericitySmoothTensor
import SGA.SGA1.ExposeXIII.RelativeAbhyankarAnyBase
import SGA.Foundations.StrictLocalizationWeaklyEtale

/-!
# SGA 4 XV 2.1 for groups: smooth morphisms are locally `1`-aspherical

A smooth morphism is universally locally `1`-aspherical for the primes invertible on the base (`localAsphericitySmoothStatement`): the Milnor fibres of all its base
changes are nonempty and connected, and have no nontrivial Galois coverings of degree prime to the residue characteristics.

* `exists_smooth_flat_strictLocalization`: every finite subset of the strict localization of a smooth `S`-scheme lies in the image of a smooth algebra over the strict
  localization of `S`, over which it is flat.
* `isOneAspherical_milnorFibre`: the Milnor fibres of a smooth morphism are `1`-aspherical for any set of primes which are invertible on the base.
-/

universe u

open CategoryTheory Limits Opposite IsLocalRing AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme (Etale)

-- As in `SGA.Foundations.StrictLocalizationFunctorial`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- Every finite subset of the strict localization of a smooth `S`-scheme lies in the image of a smooth algebra over the strict localization of `S`, over which it is flat. -/
theorem exists_smooth_flat_strictLocalization {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (W : Finset ξ.strictLocalization) :
    letI := (strictLocalizationHom f ξ).hom.toAlgebra
    ∃ (Y : Type u) (_ : CommRing Y) (_ : Algebra (ξ ≫ f).strictLocalization Y) (_ : Algebra.Smooth (ξ ≫ f).strictLocalization Y)
      (m : Y →ₐ[(ξ ≫ f).strictLocalization] ξ.strictLocalization), (m : Y →+* ξ.strictLocalization).Flat ∧ ∀ w ∈ W, w ∈ Set.range m := by
  classical
  let _ : Algebra (ξ ≫ f).strictLocalization ξ.strictLocalization := (strictLocalizationHom f ξ).hom.toAlgebra
  -- an affine open subset of `S`
  obtain ⟨V, hV, hsV⟩ : ∃ V : S.Opens, IsAffineOpen V ∧ (ξ ≫ f).imagePoint ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ξ ≫ f).imagePoint) isOpen_univ
    exact ⟨V, hV, hsV⟩
  have hVaff : IsAffine (V : Scheme.{u}) := hV
  let o : Spec (ξ ≫ f).strictLocalization ⟶ S := (ξ ≫ f).fromSpecStrictLocalization
  have hoV : Set.range o ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    have h1 : o ⁻¹ᵁ V = ⊤ := by
      refine Scheme.preimage_eq_top_of_closedPoint_mem o ?_
      rw [(ξ ≫ f).fromSpecStrictLocalization_closedPoint]
      exact hsV
    rintro _ ⟨z, rfl⟩
    have h2 : z ∈ o ⁻¹ᵁ V := h1 ▸ trivial
    exact h2
  let oV : Spec (ξ ≫ f).strictLocalization ⟶ V := IsOpenImmersion.lift V.ι o hoV
  have hoV' : oV ≫ V.ι = o := IsOpenImmersion.lift_fac _ _ _
  -- the étale neighbourhood `f⁻¹ V`
  let U : X.Opens := f ⁻¹ᵁ V
  have hξU : Set.range ξ ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change f (ξ z) ∈ V
    rw [← Scheme.Hom.comp_apply, (ξ ≫ f).apply_eq_imagePoint]
    exact hsV
  let ξU : Spec (.of Ω) ⟶ U := IsOpenImmersion.lift U.ι ξ hξU
  have hξU' : ξU ≫ U.ι = ξ := IsOpenImmersion.lift_fac _ _ _
  let NU : X.Etale := Etale.mk U.ι
  obtain ⟨kU, ⟨gU⟩⟩ := ξ.exists_affineEtaleNbhdFunctor_hom ⟨NU, (ξ.pointSmallEtaleFiberEquiv NU).symm ⟨ξU, hξU'⟩⟩
  -- a common étale neighbourhood on which the elements of `W` are defined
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
  let a : l.nbhd.left ⟶ X := l.nbhd.hom
  have ha : Etale a := l.nbhd.prop
  let G := ξ.affineEtaleNbhdFunctor.map gl ≫ gU
  let b : l.nbhd.left ⟶ (U : Scheme.{u}) := G.1.left
  have hb : b ≫ U.ι = a := Over.w ((Etale.forget X).map G.1)
  have hbe : Etale b := by
    have : Etale (b ≫ U.ι) := by rw [hb]; exact ha
    exact Etale.of_comp b U.ι
  let g : l.nbhd.left ⟶ (V : Scheme.{u}) := b ≫ (f ∣_ V)
  have hg : g ≫ V.ι = a ≫ f := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hb]
  have hgs : Smooth g := inferInstance
  let c : Spec ξ.strictLocalization ⟶ l.nbhd.left := ξ.etaleNbhdHom l.nbhd l.point
  have hca : c ≫ a = ξ.fromSpecStrictLocalization := ξ.etaleNbhdHom_comp_hom l.nbhd l.point
  let slm : Spec ξ.strictLocalization ⟶ Spec (ξ ≫ f).strictLocalization := f.strictLocalizationMap ξ
  have hslm : slm ≫ o = ξ.fromSpecStrictLocalization ≫ f := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ f
  have hcomm : c ≫ g = slm ≫ oV := by
    rw [← cancel_mono V.ι, Category.assoc, hg, reassoc_of% hca, Category.assoc, hoV', hslm]
  -- the base change of the neighbourhood
  let Z : Scheme.{u} := pullback g oV
  let h : Spec ξ.strictLocalization ⟶ Z := pullback.lift c slm hcomm
  have hZaff : IsAffine Z := inferInstance
  have hfst : h ≫ pullback.fst g oV = c := pullback.lift_fst _ _ _
  have hsnd : h ≫ pullback.snd g oV = slm := pullback.lift_snd _ _ _
  -- flatness
  have hwo : WeaklyEtale oV := by
    have : WeaklyEtale (oV ≫ V.ι) := by
      rw [hoV']
      exact Scheme.Hom.weaklyEtale_fromSpecStrictLocalization (ξ ≫ f)
    exact WeaklyEtale.of_comp oV V.ι
  have hwc : WeaklyEtale c := by
    have : WeaklyEtale (c ≫ a) := by
      rw [hca]
      exact Scheme.Hom.weaklyEtale_fromSpecStrictLocalization ξ
    exact WeaklyEtale.of_comp c a
  have hwfst : WeaklyEtale (pullback.fst g oV) := inferInstance
  have hwh : WeaklyEtale h := by
    have : WeaklyEtale (h ≫ pullback.fst g oV) := by rw [hfst]; exact hwc
    exact WeaklyEtale.of_comp h (pullback.fst g oV)
  have hflat : Flat h := inferInstance
  -- the rings
  let ε : Spec Γ(Z, ⊤) ⟶ Z := Z.isoSpec.inv
  let ψ : (ξ ≫ f).strictLocalization ⟶ Γ(Z, ⊤) := Spec.preimage (ε ≫ pullback.snd g oV)
  have hψ : Spec.map ψ = ε ≫ pullback.snd g oV := Spec.map_preimage _
  let m : Γ(Z, ⊤) ⟶ ξ.strictLocalization := Spec.preimage (h ≫ Z.isoSpec.hom)
  have hm : Spec.map m = h ≫ Z.isoSpec.hom := Spec.map_preimage _
  have hψm : ψ ≫ m = strictLocalizationHom f ξ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hm, hψ, specMap_strictLocalizationHom, Category.assoc, Iso.hom_inv_id_assoc, hsnd]
  let _ : Algebra (ξ ≫ f).strictLocalization Γ(Z, ⊤) := ψ.hom.toAlgebra
  have hsmooth : Algebra.Smooth (ξ ≫ f).strictLocalization Γ(Z, ⊤) := by
    have h1 : Smooth (Spec.map ψ) := by
      rw [hψ]
      infer_instance
    have h2 : ψ.hom.Smooth := HasRingHomProperty.Spec_iff.mp h1
    exact h2
  let m' : Γ(Z, ⊤) →ₐ[(ξ ≫ f).strictLocalization] ξ.strictLocalization :=
    { m.hom with commutes' := fun r => congr(($hψm).hom r) }
  refine ⟨Γ(Z, ⊤), inferInstance, inferInstance, hsmooth, m', ?_, fun w hw => ?_⟩
  · have h1 : Flat (Spec.map m) := by
      rw [hm]
      infer_instance
    exact Flat.SpecMap_iff.mp h1
  · obtain ⟨z, hz⟩ := hlw w hw
    refine ⟨(pullback.fst g oV).appTop z, ?_⟩
    have h1 : m = h.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom := by
      apply Spec.map_injective
      rw [hm, Spec.map_comp, ← Scheme.isoSpec_hom_naturality, Scheme.isoSpec_Spec_hom]
    have h2 : h.appTop ((pullback.fst g oV).appTop z) = c.appTop z := by
      have h3 := congrArg Scheme.Hom.appTop hfst
      rw [Scheme.Hom.comp_appTop] at h3
      exact congr(($h3).hom z)
    change m ((pullback.fst g oV).appTop z) = w
    rw [h1]
    change (Scheme.ΓSpecIso ξ.strictLocalization).hom (h.appTop ((pullback.fst g oV).appTop z)) = w
    rw [h2]
    exact hz

/-- The field of an algebraic geometric point of the spectrum of a ring is algebraic over the ring. -/
theorem exists_polynomial_of_isAlgebraicPoint {O : CommRingCat.{u}} {K : Type u} [Field K] (κ : O ⟶ .of K) (hκ : (Spec.map κ).IsAlgebraicPoint) (z : K) :
    ∃ p : Polynomial O, p.map κ.hom ≠ 0 ∧ p.eval₂ κ.hom z = 0 := by
  let q : Spec O := (Spec.map κ).imagePoint
  let F := q.asIdeal.ResidueField
  let i : CommRingCat.of F ⟶ CommRingCat.of K := (Scheme.Spec.residueFieldIso O q).inv ≫ (Spec.map κ).residueFieldEmbedding
  have hi : CommRingCat.ofHom (algebraMap O F) ≫ i = κ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    exact (Spec.map κ).fromSpecResidueField_eq
  have hint : i.hom.IsIntegral := by
    intro w
    obtain ⟨p, hp, hpw⟩ := hκ w
    refine ⟨p.map (Scheme.Spec.residueFieldIso O q).hom.hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : i.hom.comp (Scheme.Spec.residueFieldIso O q).hom.hom = (Spec.map κ).residueFieldEmbedding.hom := by
      have h2 : (Scheme.Spec.residueFieldIso O q).hom ≫ i = (Spec.map κ).residueFieldEmbedding := Iso.hom_inv_id_assoc _ _
      exact congrArg CommRingCat.Hom.hom h2
    rw [h1]
    exact hpw
  let A := O ⧸ q.asIdeal
  let _ : Algebra F K := i.hom.toAlgebra
  have hFK : Algebra.IsAlgebraic F K := ⟨fun w => IsIntegral.isAlgebraic (hint w)⟩
  let _ : Algebra A K := (i.hom.comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F K := .of_algebraMap_eq fun _ => rfl
  have hAF : Algebra.IsAlgebraic A F := inferInstance
  have hAK : Algebra.IsAlgebraic A K := Algebra.IsAlgebraic.trans A F K
  have hinjA : Function.Injective (algebraMap A K) := i.hom.injective.comp (IsFractionRing.injective A F)
  obtain ⟨p', hp', hpz⟩ := hAK.isAlgebraic z
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk q.asIdeal) Ideal.Quotient.mk_surjective p'
  have hcomp : (algebraMap A K).comp (Ideal.Quotient.mk q.asIdeal) = κ.hom := by
    have h1 : (algebraMap A F).comp (Ideal.Quotient.mk q.asIdeal) = algebraMap O F := (IsScalarTower.algebraMap_eq O A F).symm
    have h2 : (algebraMap A K).comp (Ideal.Quotient.mk q.asIdeal) = i.hom.comp ((algebraMap A F).comp (Ideal.Quotient.mk q.asIdeal)) := rfl
    rw [h2, h1]
    exact congrArg CommRingCat.Hom.hom hi
  refine ⟨p, fun h0 => hp' ?_, ?_⟩
  · refine Polynomial.map_injective _ hinjA ?_
    rw [Polynomial.map_map, hcomp, h0, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hpz
    exact hpz

/-- SGA 4 XV 2.1 for groups: the Milnor fibres of a smooth morphism `f : X ⟶ S`, at algebraic geometric points, are `1`-aspherical for every set of primes which are
invertible in the strict localizations of `S`. -/
theorem isOneAspherical_milnorFibre {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {K : Type u} [Field K]
    [IsSepClosed K] (t : Spec (.of K) ⟶ Spec (ξ ≫ f).strictLocalization) (ht : t.IsAlgebraicPoint) (L : Set ℕ)
    (hL : ∀ ℓ ∈ L, IsUnit (ℓ : (ξ ≫ f).strictLocalization)) : IsOneAspherical L (pullback (f.strictLocalizationMap ξ) t) := by
  have hconn : ConnectedSpace ↥(pullback (f.strictLocalizationMap ξ) t : Scheme.{u}) :=
    (isUniversallyLocallyZeroAcyclic_of_smooth f).isLocallyAcyclicFor Ω ξ K t ht
  obtain ⟨κ, rfl⟩ := Spec.map_surjective t
  let O₀ := (ξ ≫ f).strictLocalization
  let C₀ := ξ.strictLocalization
  let _ : Algebra O₀ C₀ := (strictLocalizationHom f ξ).hom.toAlgebra
  let _ : Algebra O₀ K := κ.hom.toAlgebra
  have hlocal : IsLocalHom (algebraMap O₀ C₀) := isLocalHom_strictLocalizationHom f ξ
  have hflat : Module.Flat O₀ C₀ := by
    have h1 : Flat (Spec.map (strictLocalizationHom f ξ)) := by
      rw [specMap_strictLocalizationHom]
      exact Scheme.Hom.flat_strictLocalizationMap ξ f
    exact Flat.SpecMap_iff.mp h1
  let e : pullback (f.strictLocalizationMap ξ) (Spec.map κ) ≅ Spec (.of (C₀ ⊗[O₀] K)) :=
    pullback.congrHom (specMap_strictLocalizationHom f ξ).symm rfl ≪≫ pullbackSpecIso O₀ C₀ K
  have hconn' : ConnectedSpace (PrimeSpectrum (C₀ ⊗[O₀] K)) := by
    have h1 : ConnectedSpace ↥(Spec (.of (C₀ ⊗[O₀] K)) : Scheme.{u}) :=
      ObjectProperty.prop_of_iso (fun Z : Scheme.{u} => ConnectedSpace Z) e hconn
    exact h1
  refine ObjectProperty.prop_of_iso (IsOneAspherical L) e.symm ?_
  exact isOneAspherical_spec_tensorProduct (exists_smooth_flat_strictLocalization f ξ) (fun z => exists_polynomial_of_isAlgebraicPoint κ ht z) hconn' L hL

/-- A prime which is invertible on `S₀` is invertible in the strict localizations of the `S₀`-schemes. -/
theorem isUnit_natCast_strictLocalization {S S₀ : Scheme.{u}} (g : S ⟶ S₀) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {ℓ : ℕ}
    (hℓ : ℓ ∈ primesInvertibleOn S₀) : IsUnit (ℓ : s.strictLocalization) := by
  by_contra hno
  let k := ResidueField s.strictLocalization
  have h0 : (ℓ : k) = 0 := by
    rw [← map_natCast (residue s.strictLocalization)]
    exact (residue_eq_zero_iff _).2 hno
  let p : Spec (.of k) ⟶ S₀ := Spec.map (CommRingCat.ofHom (residue s.strictLocalization)) ≫ s.fromSpecStrictLocalization ≫ g
  let F := S₀.residueField p.imagePoint
  have h1 : (ℓ : F) = 0 := by
    refine (p.residueFieldEmbedding.hom).injective ?_
    rw [map_natCast, map_zero]
    exact h0
  have h2 : ringChar F ∣ ℓ := (ringChar.spec F ℓ).1 h1
  rcases (Nat.dvd_prime hℓ.1).1 h2 with h3 | h3
  · have h4 : ((1 : ℕ) : F) = 0 := by rw [← h3]; exact ringChar.Nat.cast_ringChar
    rw [Nat.cast_one] at h4
    exact one_ne_zero h4
  · exact hℓ.2 _ h3

/-- **SGA 4 XV 2.1 in degrees `≤ 1`, for sets and groups**: a smooth morphism `f : X ⟶ S` is universally locally `1`-aspherical for the set of the primes which are
invertible on `S`. SGA takes the primes which are not residue characteristics of `X`, and does not say "universally"; the Milnor fibres are taken at algebraic geometric
points, as in SGA 4 XV 1.17. -/
theorem localAsphericitySmoothStatement : LocalAsphericitySmoothStatement.{u} := by
  intro X S f _ S' X' g g' f' hsq
  have hf' : Smooth f' := MorphismProperty.of_isPullback hsq ‹_›
  intro Ω _ _ ξ K _ _ t ht
  exact isOneAspherical_milnorFibre f' ξ t ht _ fun ℓ hℓ => isUnit_natCast_strictLocalization g (ξ ≫ f') hℓ

end SGA.SGA1.ExposeXIII
