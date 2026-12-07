/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.StrictLocalizationWeaklyEtale
import SGA.SGA4.ExposeXV.FlatMorphisms

/-!
# SGA 4, Exposé XV, 1.14: universally open morphisms

* `generalizingMap_comap_of_isOpenMap`, `generalizingMap_of_isOpenMap`: an open map to an affine scheme has the going-down property. This means: let `y'` be
  a point whose closure contains the image of `x`. Then `y'` is the image of a point whose closure contains `x`.
* `isUniversallyLocallyAcyclicFor_nonempty_of_universallyOpen`: XV 1.14. A universally open morphism is universally locally `(-1)`-acyclic. This means that
  its Milnor fibres are not empty.

SGA says this for morphisms which are locally of finite presentation, over a locally noetherian scheme; these hypotheses are not needed here. SGA also says the
converse (locally `(-1)`-acyclic implies universally open). It is not proved here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA4.ExposeXV

section Algebra

/-- If the map of spectra is open, it has the going-down property. -/
theorem generalizingMap_comap_of_isOpenMap {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h : IsOpenMap (PrimeSpectrum.comap (algebraMap A B))) : GeneralizingMap (PrimeSpectrum.comap (algebraMap A B)) := by
  intro q p' hp'
  let K := p'.asIdeal.ResidueField
  let C := B ⊗[A] K
  let S : Submonoid C := q.asIdeal.primeCompl.map (algebraMap B C)
  -- zero is not in `S`
  have h0 : (0 : C) ∉ S := by
    rintro ⟨g, hg, hg0⟩
    have hgq : g ∉ q.asIdeal := hg
    have hopen := h _ (PrimeSpectrum.isOpen_basicOpen (a := g))
    obtain ⟨q₁, hq₁, e⟩ := hp'.mem_open hopen ⟨q, hgq, rfl⟩
    let L := q₁.asIdeal.ResidueField
    have hle : p'.asIdeal = q₁.asIdeal.comap (algebraMap A B) := by rw [← e]; rfl
    let φ : K →+* L := Ideal.ResidueField.map p'.asIdeal q₁.asIdeal (algebraMap A B) hle
    let α : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
    let β : K →ₐ[A] L := { φ with
      commutes' := fun a ↦ by
        change φ (algebraMap A K a) = algebraMap A L a
        rw [IsScalarTower.algebraMap_apply A B L]
        exact Ideal.ResidueField.map_algebraMap _ _ _ _ a }
    have h₁ := congrArg (Algebra.TensorProduct.lift α β fun _ _ ↦ Commute.all _ _) hg0
    have h₂ : Algebra.TensorProduct.lift α β (fun _ _ ↦ Commute.all _ _) (algebraMap B C g) = algebraMap B L g := by
      change Algebra.TensorProduct.lift α β _ (g ⊗ₜ[A] (1 : K)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    rw [h₂, map_zero] at h₁
    exact hq₁ ((Ideal.algebraMap_residueField_eq_zero).1 h₁)
  have hdisj : Disjoint ((⊥ : Ideal C) : Set C) (S : Set C) := by
    rw [Set.disjoint_left]
    rintro x (rfl : x = 0) hx
    exact h0 hx
  obtain ⟨r, hr, -, hrS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdisj
  let q' : PrimeSpectrum B := PrimeSpectrum.comap (algebraMap B C) ⟨r, hr⟩
  refine ⟨q', ?_, ?_⟩
  · change q' ⤳ q
    rw [← PrimeSpectrum.le_iff_specializes]
    intro b hb
    by_contra hbq
    exact Set.disjoint_left.1 hrS hb ⟨b, hbq, rfl⟩
  · have h₁ : (algebraMap B C).comp (algebraMap A B) = (Algebra.TensorProduct.includeRight : K →ₐ[A] C).toRingHom.comp (algebraMap A K) := by
      ext a
      exact (IsScalarTower.algebraMap_apply A B C a).symm.trans ((Algebra.TensorProduct.includeRight : K →ₐ[A] C).commutes a).symm
    have h₂ : PrimeSpectrum.comap (algebraMap A B) q' =
        PrimeSpectrum.comap (algebraMap A K) (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : K →ₐ[A] C).toRingHom ⟨r, hr⟩) := by
      refine (PrimeSpectrum.comap_comp_apply (algebraMap A B) (algebraMap B C) ⟨r, hr⟩).symm.trans ?_
      refine (congrArg (fun g : A →+* C ↦ PrimeSpectrum.comap g ⟨r, hr⟩) h₁).trans ?_
      exact PrimeSpectrum.comap_comp_apply (algebraMap A K) _ ⟨r, hr⟩
    rw [h₂]
    refine PrimeSpectrum.ext ?_
    have h₃ : (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : K →ₐ[A] C).toRingHom ⟨r, hr⟩) = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
    rw [h₃]
    exact p'.asIdeal.ker_algebraMap_residueField

/-- An open morphism from a scheme to an affine scheme has the going-down property at each point. -/
theorem generalizingMap_of_isOpenMap {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) (h : IsOpenMap f) : GeneralizingMap f := by
  change topologically GeneralizingMap f
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := topologically GeneralizingMap) X.affineOpenCover.openCover]
  intro i
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.affineOpenCover.f i ≫ f ≫ Y.isoSpec.hom)
  have h₁ : IsOpenMap (Spec.map φ) := by
    rw [hφ, Scheme.Hom.comp_base, Scheme.Hom.comp_base]
    have hi : IsOpenImmersion (X.affineOpenCover.f i) := inferInstanceAs (IsOpenImmersion (X.affineOpenCover.openCover.f i))
    exact (Y.isoSpec.hom.isOpenEmbedding.isOpenMap.comp h).comp hi.base_open.isOpenMap
  have h₂ : topologically GeneralizingMap (Spec.map φ) := by
    let _ : Algebra Γ(Y, ⊤) (X.affineOpenCover.X i) := φ.hom.toAlgebra
    exact generalizingMap_comap_of_isOpenMap (A := Γ(Y, ⊤)) (B := X.affineOpenCover.X i) h₁
  rw [hφ, ← Category.assoc, MorphismProperty.cancel_right_of_respectsIso (P := topologically GeneralizingMap)] at h₂
  exact h₂

end Algebra

section Acyclic

variable {X S : Scheme.{u}}

/-- The map of strict localizations given by a universally open morphism is surjective. -/
theorem surjective_strictLocalizationMap_of_universallyOpen (f : X ⟶ S) [UniversallyOpen f] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ X) :
    Surjective (f.strictLocalizationMap x) := by
  refine ⟨fun y ↦ ?_⟩
  let φ := f.strictLocalizationMap x
  let p := pullback.snd f (x ≫ f).fromSpecStrictLocalization
  let s : Spec x.strictLocalization ⟶ pullback f (x ≫ f).fromSpecStrictLocalization :=
    pullback.lift x.fromSpecStrictLocalization φ (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization x f).symm
  have hsp : s ≫ p = φ := pullback.lift_snd _ _ _
  have hsq : s ≫ pullback.fst f (x ≫ f).fromSpecStrictLocalization = x.fromSpecStrictLocalization := pullback.lift_fst _ _ _
  -- `s` is weakly étale, so it is flat
  have hs : WeaklyEtale s := by
    have h₁ : WeaklyEtale (s ≫ pullback.fst f (x ≫ f).fromSpecStrictLocalization) := by
      rw [hsq]
      infer_instance
    exact WeaklyEtale.of_comp s (pullback.fst f (x ≫ f).fromSpecStrictLocalization)
  have hsf : Flat s := hs.flat
  have hp : GeneralizingMap p := generalizingMap_of_isOpenMap p p.isOpenMap
  let z : Spec (.of Ω) := closedPoint Ω
  have h : x.toSpecStrictLocalization ≫ φ = (x ≫ f).toSpecStrictLocalization := Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap x f
  have hz : φ (x.toSpecStrictLocalization z) = closedPoint (x ≫ f).strictLocalization := by
    rw [← Scheme.Hom.comp_apply, h]
    exact Scheme.Hom.toSpecStrictLocalization_apply (x ≫ f) z
  have hy : y ⤳ p (s (x.toSpecStrictLocalization z)) := by
    rw [← Scheme.Hom.comp_apply, hsp, hz]
    exact specializes_closedPoint y
  obtain ⟨x', hx', rfl⟩ := hp hy
  obtain ⟨y', -, rfl⟩ := Flat.generalizingMap s hx'
  exact ⟨y', (congrArg (fun m ↦ m y') hsp).symm.trans (Scheme.Hom.comp_apply s p y')⟩

/-- XV.1.14: a universally open morphism is locally `(-1)`-acyclic: its Milnor fibres are not empty. -/
theorem isLocallyAcyclicFor_nonempty_of_universallyOpen (f : X ⟶ S) [UniversallyOpen f] : f.IsLocallyAcyclicFor fun Z => Nonempty Z := by
  intro Ω _ _ x K _ _ t _
  have := surjective_strictLocalizationMap_of_universallyOpen f x
  have : Surjective (pullback.snd (f.strictLocalizationMap x) t) := inferInstance
  obtain ⟨y, -⟩ := (pullback.snd (f.strictLocalizationMap x) t).surjective (closedPoint K)
  exact ⟨y⟩

/-- XV.1.14: a universally open morphism is universally locally `(-1)`-acyclic. -/
theorem isUniversallyLocallyAcyclicFor_nonempty_of_universallyOpen (f : X ⟶ S) [UniversallyOpen f] :
    f.IsUniversallyLocallyAcyclicFor fun Z => Nonempty Z := by
  intro S' X' g g' f' h
  have : UniversallyOpen f' := MorphismProperty.of_isPullback h inferInstance
  exact isLocallyAcyclicFor_nonempty_of_universallyOpen f'

end Acyclic

end SGA.SGA4.ExposeXV
