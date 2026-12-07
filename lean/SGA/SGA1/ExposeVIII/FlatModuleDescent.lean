/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.FullFlatModule
import SGA.SGA1.ExposeVIII.QuasiCoherentDescent
import SGA.SGA1.ExposeVIII.TopologicalDescentModule

/-!
# SGA 1, VIII.4.10: descent along a morphism with a flat module of full support

VIII.4.10 replaces "`g : Y' ⟶ Y` is flat" by "there is a module `F` of finite type on `Y'`, with
support `Y'`, which is flat over `Y`" (`HasFullFlatModule g`). `TopologicalDescentModule` does
VIII.4.1–4.6. Here:

* `LocallyFullFlat g`: `g` is locally of the form `Spec S ⟶ Spec R`, with a finite `S`-module of
  support `Spec S` which is flat over `R`. It follows from `HasFullFlatModule g`, it is stable under
  base change, and generizations lift along such a `g`. So generizations lift along every base
  change of a `g` as in VIII.4.10 (`HasFullFlatModule.universally_generalizingMap`).
* VIII.4.7: universally open, universally closed, universal homeomorphisms (into) descend.
* VIII.4.8: separated and proper morphisms descend.
* VIII.1.10, the first two assertions: quasi-coherent modules of finite type (presentation) descend.
* VIII.3.3: quasi-compact morphisms and morphisms of finite type descend. VIII.3.5: quasi-finite
  morphisms descend.

With `TopologicalDescentModule` this is all that VIII.4.10 claims.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty AlgebraicGeometry
  Topology TensorProduct Opposite

namespace SGA.SGA1.ExposeVIII

/-- The ring map `φ : R → S` has a finite `S`-module, with support `Spec S`, flat over `R`. -/
def RingHomFullFlat {R S : CommRingCat.{u}} (φ : R ⟶ S) : Prop :=
  letI := φ.hom.toAlgebra
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module S M)
    (_ : IsScalarTower R S M), Module.FullFlat R S M

/-- VIII.4.10, local form: `g` is locally on `Y'` and `Y` of the form `Spec S ⟶ Spec R`, and there
is a finite `S`-module, with support `Spec S`, which is flat over `R`. -/
def LocallyFullFlat : MorphismProperty Scheme.{u} := fun Y' Y g ↦
  ∀ y' : Y', ∃ (R S : CommRingCat.{u}) (φ : R ⟶ S) (j : Spec R ⟶ Y) (i : Spec S ⟶ Y'),
    IsOpenImmersion j ∧ IsOpenImmersion i ∧ y' ∈ Set.range i ∧ i ≫ g = Spec.map φ ≫ j ∧
      RingHomFullFlat φ

section Local

variable {X X' Y Y' : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.4.10: the condition of VIII.4.10 implies its local form. -/
theorem HasFullFlatModule.locallyFullFlat {g : Y' ⟶ Y} (h : HasFullFlatModule g) :
    LocallyFullFlat g := by
  obtain ⟨F, hqc, hft, hfl, hne⟩ := h
  intro y'
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y')) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (show y' ∈ g ⁻¹ᵁ U from hyU) (g ⁻¹ᵁ U).2
  have hVU' : V ≤ g ⁻¹ᵁ U := hVU
  refine ⟨Γ(Y, U), Γ(Y', V), g.appLE U V hVU', hU.fromSpec, hV.fromSpec,
    hU.isOpenImmersion_fromSpec, hV.isOpenImmersion_fromSpec, ?_, ?_, ?_⟩
  · rw [hV.range_fromSpec]
    exact hyV
  · exact (hU.SpecMap_appLE_fromSpec g hV hVU').symm
  · let := (g.appLE U V hVU').hom.toAlgebra
    let : Module Γ(Y, U) Γ(F, V) := Module.compHom _ (algebraMap Γ(Y, U) Γ(Y', V))
    have : IsScalarTower Γ(Y, U) Γ(Y', V) Γ(F, V) := IsScalarTower.of_compHom _ _ _
    refine ⟨Γ(F, V), inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨F.finite_sections hV, ?_, ?_⟩⟩
    · refine Module.flat_of_isLocalized_maximal (S := Γ(Y', V)) Γ(F, V)
        (fun P _ ↦ LocalizedModule P.primeCompl Γ(F, V))
        (fun P _ ↦ LocalizedModule.mkLinearMap _ _) fun P hP ↦ ?_
      let p : PrimeSpectrum Γ(Y', V) := ⟨P, hP.isPrime⟩
      have hpV : hV.fromSpec p ∈ V := by
        have : hV.fromSpec p ∈ Set.range hV.fromSpec := ⟨p, rfl⟩
        rwa [hV.range_fromSpec] at this
      have e : hV.primeIdealOf ⟨_, hpV⟩ = p := 
        hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hpV⟩)
      have := (F.flatAt_iff g hU hV hVU' ⟨_, hpV⟩).1 (hfl _)
      rwa [e] at this
    · rw [Set.eq_univ_iff_forall]
      intro p
      have hpV : hV.fromSpec p ∈ V := by
        have : hV.fromSpec p ∈ Set.range hV.fromSpec := ⟨p, rfl⟩
        rwa [hV.range_fromSpec] at this
      have e : hV.primeIdealOf ⟨_, hpV⟩ = p :=
        hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hpV⟩)
      have := hne (hV.fromSpec p)
      rw [Module.mem_support_iff, ← e]
      exact (F.stalkLinearEquiv hV ⟨_, hpV⟩).symm.toEquiv.nontrivial

lemma RingHomFullFlat.of_fullFlat {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (h : Module.FullFlat R S M) :
    RingHomFullFlat (CommRingCat.ofHom (algebraMap R S)) := by
  have e : (CommRingCat.ofHom (algebraMap R S)).hom.toAlgebra = ‹Algebra R S› :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  unfold RingHomFullFlat
  rw [e]
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, h⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The condition on ring maps is stable under base change. -/
lemma RingHomFullFlat.baseChange {R S R' : CommRingCat.{u}} {φ : R ⟶ S} (h : RingHomFullFlat φ)
    (ψ : R ⟶ R') :
    letI := φ.hom.toAlgebra
    letI := ψ.hom.toAlgebra
    RingHomFullFlat (CommRingCat.ofHom (algebraMap R' (R' ⊗[R] S))) := by
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  obtain ⟨M, _, _, _, _, hM⟩ := h
  let _ : Algebra S (R' ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  exact .of_fullFlat (hM.baseChange R' (R' ⊗[R] S))

/-- Generizations lift along `Spec S ⟶ Spec R`, under this condition. -/
lemma RingHomFullFlat.generalizingMap {R S : CommRingCat.{u}} {φ : R ⟶ S}
    (h : RingHomFullFlat φ) : GeneralizingMap (Spec.map φ) := by
  let := φ.hom.toAlgebra
  obtain ⟨M, _, _, _, _, hM⟩ := h
  intro q p hp
  obtain ⟨q₁, hq₁, e⟩ := hM.exists_le_comap_eq q p ((PrimeSpectrum.le_iff_specializes _ _).2 hp)
  exact ⟨q₁, (PrimeSpectrum.le_iff_specializes _ _).1 hq₁, e⟩

/-- VIII.4.10: under the local form of the condition, generizations lift along `g`. -/
theorem LocallyFullFlat.generalizingMap {g : Y' ⟶ Y} (h : LocallyFullFlat g) :
    GeneralizingMap g := by
  intro y' y₁ hy₁
  obtain ⟨R, S, φ, j, i, _, _, ⟨q, rfl⟩, e, hφ⟩ := h y'
  have e' (q : Spec S) : g (i q) = j (Spec.map φ q) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  rw [e'] at hy₁
  obtain ⟨p₁, hp₁, rfl⟩ := j.isOpenEmbedding.generalizingMap hy₁
  obtain ⟨q₁, hq₁, rfl⟩ := hφ.generalizingMap hp₁
  exact ⟨i q₁, hq₁.map i.continuous, e' q₁⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.4.10: the local form of the condition is stable under base change. -/
instance : LocallyFullFlat.{u}.IsStableUnderBaseChange := by
  have hiso : LocallyFullFlat.{u}.RespectsIso := by
    refine .mk _ (fun {X Y Z} e f hf x ↦ ?_) fun {X Y Z} e f hf x ↦ ?_
    · obtain ⟨R, S, φ, j, i, _, _, ⟨q, hq⟩, h, hφ⟩ := hf (e.hom x)
      exact ⟨R, S, φ, j, i ≫ e.inv, inferInstance, inferInstance, ⟨q, by
        rw [Scheme.Hom.comp_apply, hq, ← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl⟩, by
        simpa using h, hφ⟩
    · obtain ⟨R, S, φ, j, i, _, _, hq, h, hφ⟩ := hf x
      exact ⟨R, S, φ, j ≫ e.hom, i, inferInstance, inferInstance, hq, by
        rw [reassoc_of% h], hφ⟩
  refine .mk' fun X Y S f g _ hg x' ↦ ?_
  obtain ⟨R, T, φ, j, i, _, _, hq, e, hφ⟩ := hg (pullback.snd f g x')
  -- an affine neighbourhood of the image of `x'` in `X`, mapping into `Spec R`
  have hx : f (pullback.fst f g x') ∈ j.opensRange := by
    obtain ⟨q, hq⟩ := hq
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, ← hq,
      ← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWj⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show pullback.fst f g x' ∈ f ⁻¹ᵁ j.opensRange from hx) (f ⁻¹ᵁ j.opensRange).2
  have hrange : Set.range (hW.fromSpec ≫ f) ⊆ Set.range j := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hW.range_fromSpec]
    rintro _ ⟨w, hw, rfl⟩
    exact hWj hw
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift j (hW.fromSpec ≫ f) hrange)
  have hψ' : Spec.map ψ ≫ j = hW.fromSpec ≫ f := by
    rw [hψ, IsOpenImmersion.lift_fac]
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  have := hW.isOpenImmersion_fromSpec
  let m : pullback (Spec.map ψ) (Spec.map φ) ⟶ pullback f g :=
    pullback.map _ _ _ _ hW.fromSpec i j hψ' e.symm
  have hm : IsOpenImmersion m := inferInstance
  let a : Spec (.of (Γ(X, W) ⊗[R] T)) ≅ pullback (Spec.map ψ) (Spec.map φ) :=
    (pullbackSpecIso R Γ(X, W) T).symm
  refine ⟨Γ(X, W), .of (Γ(X, W) ⊗[R] T), CommRingCat.ofHom (algebraMap _ _), hW.fromSpec,
    a.hom ≫ m, inferInstance, inferInstance, ?_, ?_, hφ.baseChange ψ⟩
  · have hx' : x' ∈ Set.range m := by
      rw [Scheme.Pullback.range_map]
      refine ⟨?_, hq⟩
      change pullback.fst f g x' ∈ Set.range hW.fromSpec
      rw [hW.range_fromSpec]
      exact hxW
    obtain ⟨z, rfl⟩ := hx'
    refine ⟨a.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
  · have h₁ : m ≫ pullback.fst f g = pullback.fst _ _ ≫ hW.fromSpec := pullback.lift_fst _ _ _
    rw [Category.assoc, h₁]
    exact pullbackSpecIso_inv_fst_assoc R Γ(X, W) T _

/-- VIII.4.10: generizations lift along every base change of `g`. -/
theorem HasFullFlatModule.universally_generalizingMap {g : Y' ⟶ Y} (h : HasFullFlatModule g) :
    (topologically @GeneralizingMap).universally g := fun _ _ _ _ _ sq ↦
  LocallyFullFlat.generalizingMap (MorphismProperty.of_isPullback sq.flip h.locallyFullFlat)

end Local

section Charts

variable {X Y Y' : Scheme.{u}}

/-- The morphisms of VIII.4.10: surjective, quasi-compact, and (locally) with a flat module of full
support. -/
def fullFlatCover : MorphismProperty Scheme.{u} := @Surjective ⊓ @QuasiCompact ⊓ LocallyFullFlat

instance : fullFlatCover.{u}.IsStableUnderBaseChange where
  of_isPullback sq h :=
    ⟨⟨of_isPullback (P := @Surjective) sq h.1.1, of_isPullback (P := @QuasiCompact) sq h.1.2⟩,
      of_isPullback (P := LocallyFullFlat) sq h.2⟩

/-- VIII.4.10: a surjective quasi-compact morphism that has a flat module of full support. -/
lemma HasFullFlatModule.fullFlatCover {g : Y' ⟶ Y} (h : HasFullFlatModule g) [Surjective g]
    [QuasiCompact g] : fullFlatCover g :=
  ⟨⟨‹_›, ‹_›⟩, h.locallyFullFlat⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The reduction to rings: a quasi-compact `X` over `Spec R` that satisfies the condition has a
surjective map from a `Spec S`, where `S` has a finite module of full support which is flat over
`R`. -/
theorem LocallyFullFlat.exists_affine {R : CommRingCat.{u}} [CompactSpace X] {f : X ⟶ Spec R}
    (h : LocallyFullFlat f) :
    ∃ (S : CommRingCat.{u}) (φ : R ⟶ S) (π : Spec S ⟶ X), Surjective π ∧ π ≫ f = Spec.map φ ∧
      RingHomFullFlat φ := by
  choose R' S φ j i hj hi hx e hφ using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (i x))
    (fun x ↦ (i x).isOpenEmbedding.isOpen_range) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩
  let ψ (x : t) : R ⟶ S x := Spec.preimage (i x ≫ f)
  have hψ (x : t) : Spec.map (ψ x) = i x ≫ f := Spec.map_preimage _
  -- over `R`, the module of `S x` is still flat
  have hfull (x : t) : RingHomFullFlat (ψ x) := by
    obtain ⟨θ, hθ⟩ := Spec.map_surjective (j x)
    have hflat : θ.hom.Flat := by
      rw [← HasRingHomProperty.Spec_iff (P := @Flat), hθ]
      infer_instance
    have hc : ψ x = θ ≫ φ x := Spec.map_injective (by rw [hψ, Spec.map_comp, hθ, e])
    let := (φ x).hom.toAlgebra
    let := θ.hom.toAlgebra
    let := (ψ x).hom.toAlgebra
    obtain ⟨M, _, _, _, _, hM⟩ := hφ x
    let : Module R M := Module.compHom M θ.hom
    have : IsScalarTower R (R' x) M := IsScalarTower.of_compHom _ _ _
    have : IsScalarTower R (S x) M := ⟨fun r s m ↦ by
      change ((ψ x).hom r * s) • m = (θ.hom r) • s • m
      rw [hc, mul_smul]
      exact algebraMap_smul (S x) (θ.hom r) (s • m)⟩
    have : Module.Flat R (R' x) := hflat
    have := hM.flat
    exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨hM.finite, Module.Flat.trans R (R' x) M, hM.support⟩⟩
  let T : CommRingCat.{u} := .of (∀ x : t, S x)
  let ψT : R ⟶ T := CommRingCat.ofHom (RingHom.pi fun x ↦ (ψ x).hom)
  let σ : (∐ fun x : t ↦ Spec (S x)) ⟶ Spec T := sigmaSpec (fun x : t ↦ S x)
  let d : (∐ fun x : t ↦ Spec (S x)) ⟶ X := Sigma.desc fun x ↦ i x
  have hσ : IsIso σ := inferInstanceAs (IsIso (sigmaSpec (fun x : t ↦ S x)))
  refine ⟨T, ψT, inv σ ≫ d, ?_, ?_, ?_⟩
  · have hd : Surjective d := ⟨fun x ↦ by
      obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
      obtain ⟨hyt, z, rfl⟩ := Set.mem_iUnion.1 hy
      refine ⟨Sigma.ι (fun x : t ↦ Spec (S x)) ⟨y, hyt⟩ z, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congr($(Sigma.ι_desc (fun x : t ↦ i x) ⟨y, hyt⟩) z)⟩
    infer_instance
  · rw [Category.assoc, IsIso.inv_comp_eq]
    refine Sigma.hom_ext _ _ fun x ↦ ?_
    have h₁ : Sigma.ι (fun x : t ↦ Spec (S x)) x ≫ d = i x := Sigma.ι_desc _ _
    have h₂ : Sigma.ι (fun x : t ↦ Spec (S x)) x ≫ σ =
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun x : t ↦ S x) x)) := ι_sigmaSpec _ _
    rw [reassoc_of% h₁, reassoc_of% h₂, ← hψ, ← Spec.map_comp]
    rfl
  · let _ (x : t) := (ψ x).hom.toAlgebra
    choose M _ _ _ _ hM using hfull
    exact .of_fullFlat (Module.FullFlat.pi hM)

/-- A property which is local on the base descends along the morphisms of VIII.4.10 if it descends
along `Spec S ⟶ Spec R`. -/
theorem descendsAlong_fullFlatCover (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange]
    (H : ∀ {R S : CommRingCat.{u}} {Y : Scheme.{u}} (φ : R ⟶ S) (g : Y ⟶ Spec R),
      RingHomFullFlat φ → Surjective (Spec.map φ) → P (pullback.fst (Spec.map φ) g) → P g) :
    P.DescendsAlong fullFlatCover := by
  refine IsZariskiLocalAtTarget.descendsAlong _ _ fun {R X Y} f g hf h ↦ ?_
  have : Surjective f := hf.1.1
  have : QuasiCompact f := hf.1.2
  have : CompactSpace X := by simpa [← quasiCompact_iff_compactSpace f] using hf.1.2
  obtain ⟨S, φ, π, hπ, e, hφ⟩ := LocallyFullFlat.exists_affine hf.2
  refine H φ g hφ (e ▸ inferInstance) ?_
  rw [← e, ← pullbackRightPullbackFstIso_inv_fst f g π, P.cancel_left_of_respectsIso]
  exact P.pullback_fst _ _ h

end Charts

section Properties

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.3.3 for VIII.4.10 (quasi-compact); only "surjective and quasi-compact" is used. -/
instance quasiCompact_descendsAlong_fullFlatCover :
    DescendsAlong @QuasiCompact fullFlatCover.{u} :=
  .of_le (Q := @Surjective ⊓ @QuasiCompact) fun _ _ _ h ↦ h.1

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.3.3 for VIII.4.10 (locally of finite type). -/
instance locallyOfFiniteType_descendsAlong_fullFlatCover :
    DescendsAlong @LocallyOfFiniteType fullFlatCover.{u} := by
  refine descendsAlong_fullFlatCover _ fun {R S Y} φ g hφ hs h ↦ ?_
  wlog hY : ∃ T, Y = Spec T generalizing Y
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) Y.affineCover]
    intro i
    have heq : pullback.fst (Spec.map φ) (Y.affineCover.f i ≫ g) =
        pullback.map _ _ _ _ (𝟙 _) (Y.affineCover.f i) (𝟙 _) (by simp) (by simp) ≫
          pullback.fst (Spec.map φ) g := (pullback.lift_fst _ _ _).symm
    exact this _ (heq ▸ IsZariskiLocalAtSource.comp h _) ⟨_, rfl⟩
  obtain ⟨T, rfl⟩ := hY
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  obtain ⟨M, _, _, _, _, hM⟩ := hφ
  have h' : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] T)))) := by
    have := pullbackSpecIso_inv_fst R S T
    rw [← this]
    have : LocallyOfFiniteType (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R T)))) := h
    infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h' ⊢
  have : Algebra.FiniteType S (S ⊗[R] T) := (RingHom.finiteType_algebraMap).1 h'
  have := hM.finiteType_of_tensorProduct hs.surj (C := T)
  exact (RingHom.finiteType_algebraMap).2 this

/-- VIII.3.3 for VIII.4.10 (finite type). -/
instance finiteType_descendsAlong_fullFlatCover :
    DescendsAlong (@LocallyOfFiniteType ⊓ @QuasiCompact) fullFlatCover.{u} :=
  DescendsAlong.inf

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.3.5 for VIII.4.10: quasi-finite morphisms (of finite type with finite fibres) descend. -/
instance quasiFinite_descendsAlong_fullFlatCover :
    DescendsAlong (@LocallyOfFiniteType ⊓ @QuasiCompact ⊓ @LocallyQuasiFinite)
      fullFlatCover.{u} where
  of_isPullback {A X Y Z fst snd f g} h hf hfst := by
    have hg : (@LocallyOfFiniteType ⊓ @QuasiCompact) g :=
      finiteType_descendsAlong_fullFlatCover.of_isPullback h hf hfst.1
    have : LocallyOfFiniteType g := hg.1
    have : QuasiCompact g := hg.2
    have : Surjective f := hf.1.1
    have : LocallyOfFiniteType fst := hfst.1.1
    have : QuasiCompact fst := hfst.1.2
    have : LocallyQuasiFinite fst := hfst.2
    refine ⟨hg, (locallyQuasiFinite_iff_finite_preimage_singleton (f := g)).mpr ?_⟩
    exact finite_preimage_singleton_of_isPullback h fst.finite_preimage_singleton

set_option backward.isDefEq.respectTransparency.types false in
instance isOpenMap_descendsAlong_fullFlatCover :
    DescendsAlong (topologically IsOpenMap) fullFlatCover.{u} where
  of_isPullback h hf hfst :=
    have : Surjective _ := hf.1.1
    have : QuasiCompact _ := hf.1.2
    isOpenMap_of_generalizingMap h (LocallyFullFlat.generalizingMap hf.2) hfst

set_option backward.isDefEq.respectTransparency.types false in
instance isClosedMap_descendsAlong_fullFlatCover :
    DescendsAlong (topologically IsClosedMap) fullFlatCover.{u} where
  of_isPullback h hf hfst :=
    have : Surjective _ := hf.1.1
    have : QuasiCompact _ := hf.1.2
    isClosedMap_of_generalizingMap h (LocallyFullFlat.generalizingMap hf.2) hfst

set_option backward.isDefEq.respectTransparency.types false in
instance isEmbedding_descendsAlong_fullFlatCover :
    DescendsAlong (topologically IsEmbedding ⊓ @QuasiCompact) fullFlatCover.{u} where
  of_isPullback h hf hfst :=
    have : Surjective _ := hf.1.1
    have hg : QuasiCompact _ :=
      of_isPullback_of_descendsAlong (P := @QuasiCompact) h hf hfst.2
    ⟨isEmbedding_of_generalizingMap h (LocallyFullFlat.generalizingMap hf.2) hfst.1, hg⟩

set_option backward.isDefEq.respectTransparency.types false in
instance isHomeomorph_descendsAlong_fullFlatCover :
    DescendsAlong (topologically IsHomeomorph) fullFlatCover.{u} where
  of_isPullback h hf hfst :=
    have : Surjective _ := hf.1.1
    have : QuasiCompact _ := hf.1.2
    isHomeomorph_of_generalizingMap h (LocallyFullFlat.generalizingMap hf.2) hfst

/-- VIII.4.7 for VIII.4.10 (universally open). -/
instance universallyOpen_descendsAlong_fullFlatCover :
    DescendsAlong @UniversallyOpen fullFlatCover.{u} := by
  have : @UniversallyOpen = (topologically IsOpenMap).universally := by
    ext X Y f
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩
  rw [this]
  exact universally_descendsAlong _ _

/-- VIII.4.7 for VIII.4.10 (universally closed). -/
instance universallyClosed_descendsAlong_fullFlatCover :
    DescendsAlong @UniversallyClosed fullFlatCover.{u} := by
  rw [universallyClosed_eq]
  exact universally_descendsAlong _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.4.7 for VIII.4.10 (universal homeomorphisms into). -/
instance universally_isEmbedding_descendsAlong_fullFlatCover :
    DescendsAlong (topologically IsEmbedding ⊓ @QuasiCompact).universally fullFlatCover.{u} :=
  universally_descendsAlong _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.4.7 for VIII.4.10 (universal homeomorphisms). -/
instance universally_isHomeomorph_descendsAlong_fullFlatCover :
    DescendsAlong (topologically IsHomeomorph).universally fullFlatCover.{u} :=
  universally_descendsAlong _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.4.8 for VIII.4.10 (separated). -/
instance isSeparated_descendsAlong_fullFlatCover :
    DescendsAlong @IsSeparated fullFlatCover.{u} := by
  have : @IsSeparated = (topologically IsClosedMap).diagonal := by
    ext X Y f
    exact isSeparated_iff_diagonal_isClosedMap f
  rw [this]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.4.8 for VIII.4.10 (proper). -/
instance isProper_descendsAlong_fullFlatCover : DescendsAlong @IsProper fullFlatCover.{u} where
  of_isPullback h hf hfst := by
    have : IsProper _ := hfst
    have : IsSeparated _ := of_isPullback_of_descendsAlong h hf
      (show IsSeparated _ from inferInstance)
    have : UniversallyClosed _ := of_isPullback_of_descendsAlong h hf
      (show UniversallyClosed _ from inferInstance)
    have : LocallyOfFiniteType _ := of_isPullback_of_descendsAlong h hf
      (show LocallyOfFiniteType _ from inferInstance)
    exact ⟨⟩

end Properties

section Modules

set_option backward.isDefEq.respectTransparency.types false in
/-- The reduction of VIII.1.10 to rings, for the morphisms of VIII.4.10. See
`prop_of_prop_pullback_of_flat` for the conditions on `P` and `Q`. -/
theorem prop_of_prop_pullback_of_fullFlat
    (P : ∀ {X : Scheme.{u}}, X.Modules → Prop)
    (Q : ∀ {A : CommRingCat.{u}}, ModuleCat.{u} A → Prop)
    (hP_iso : ∀ {X : Scheme.{u}} {M N : X.Modules}, (M ≅ N) → P M → P N)
    (hP_pullback : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules), P M →
      P ((Scheme.Modules.pullback f).obj M))
    (hP_local : ∀ {X : Scheme.{u}} (M : X.Modules) {ι : Type u} {V : ι → Scheme.{u}}
      (g : ∀ i, V i ⟶ X), (∀ i, IsOpenImmersion (g i)) → (∀ x, ∃ i, x ∈ Set.range (g i)) →
      (∀ i, P ((Scheme.Modules.pullback (g i)).obj M)) → P M)
    (hPQ : ∀ {A : CommRingCat.{u}} (M : ModuleCat.{u} A), P (tilde M) ↔ Q M)
    (hQ : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B), RingHomFullFlat φ → Surjective (Spec.map φ) →
      ∀ M : ModuleCat.{u} A, Q ((ModuleCat.extendScalars φ.hom).obj M) → Q M)
    {S S' : Scheme.{u}} {g : S' ⟶ S} (hg : fullFlatCover g)
    (F : S.Modules) [F.IsQuasicoherent] (h : P ((Scheme.Modules.pullback g).obj F)) : P F := by
  refine hP_local F (fun V : S.affineOpens ↦ V.2.fromSpec)
    (fun V ↦ IsAffineOpen.isOpenImmersion_fromSpec V.2) (fun x ↦ ?_) fun V ↦ ?_
  · obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top S).ge (Set.mem_univ x))
    exact ⟨V, by rwa [V.2.range_fromSpec]⟩
  -- the affine base `Spec A`, `A = Γ(S, V)`
  set j := V.2.fromSpec
  let FA := (Scheme.Modules.pullback j).obj F
  let gA := pullback.snd g j
  have hgA : fullFlatCover gA := MorphismProperty.pullback_snd g j hg
  have : Surjective gA := hgA.1.1
  have : QuasiCompact gA := hgA.1.2
  have hA : P ((Scheme.Modules.pullback gA).obj FA) :=
    hP_iso ((Scheme.Modules.pullbackComp (pullback.fst g j) g).app F ≪≫
      (Scheme.Modules.pullbackCongr pullback.condition).app F ≪≫
      ((Scheme.Modules.pullbackComp gA j).app F).symm) (hP_pullback _ _ h)
  have : CompactSpace ↥(Limits.pullback g j) := QuasiCompact.compactSpace_of_compactSpace gA
  obtain ⟨T, φ, π, hπ, hφ, hfull⟩ := LocallyFullFlat.exists_affine hgA.2
  have hsurj : Surjective (Spec.map φ) := by
    rw [← hφ]
    infer_instance
  -- `F_A = M^~`
  have : FA.IsQuasicoherent := inferInstance
  have : IsIso FA.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent FA
  let M := (modulesSpecToSheaf.obj FA).presheaf.obj (op ⊤)
  let e : tilde M ≅ FA := asIso (Scheme.Modules.fromTildeΓ FA)
  have h₁ : P ((Scheme.Modules.pullback (Spec.map φ)).obj (tilde M)) := by
    refine hP_iso ((Scheme.Modules.pullbackComp π gA).app FA ≪≫
      (Scheme.Modules.pullbackCongr hφ).app FA ≪≫
      (Scheme.Modules.pullback (Spec.map φ)).mapIso e.symm) (hP_pullback π _ hA)
  have h₂ := (hPQ _).mp (hP_iso (pullbackSpecMapTildeIso φ _) h₁)
  exact hP_iso e ((hPQ _).mpr (hQ φ hfull hsurj _ h₂))

open Scheme.Modules in
/-- VIII.1.10 for VIII.4.10, finite type: if `g` is surjective and quasi-compact, and there is a
module of finite type on `S'` with support `S'` which is flat over `S`, then a quasi-coherent module
`F` on `S` is of finite type if and only if `g^* F` is. -/
theorem isFiniteType_pullback_iff_of_fullFlat {S S' : Scheme.{u}} {g : S' ⟶ S}
    (hg : HasFullFlatModule g) [Surjective g] [QuasiCompact g] (F : S.Modules)
    [F.IsQuasicoherent] :
    ((Scheme.Modules.pullback g).obj F).IsFiniteType ↔ F.IsFiniteType := by
  refine ⟨fun h ↦ prop_of_prop_pullback_of_fullFlat
    (fun M ↦ SheafOfModules.IsFiniteType.{u, u, u} M) (fun M ↦ Module.Finite _ M)
    (fun e _ ↦ isFiniteType_of_iso e) (fun _ _ _ ↦ inferInstance)
    (fun {_} _ {_} {_} g _ hcov h ↦ isFiniteType_of_forall_pullback g hcov h)
    (fun M ↦ isFiniteType_tilde_iff M) (fun {A B} φ hφ hs M h ↦ ?_) hg.fullFlatCover F h,
    fun _ ↦ inferInstance⟩
  algebraize [φ.hom]
  obtain ⟨N, _, _, _, _, hN⟩ := hφ
  have : Module.Finite B (B ⊗[A] M) := h
  exact hN.finite_of_tensorProduct hs.surj

open Scheme.Modules in
/-- VIII.1.10 for VIII.4.10, finite presentation: if `g` is surjective and quasi-compact, and there
is a module of finite type on `S'` with support `S'` which is flat over `S`, then a quasi-coherent
module `F` on `S` is of finite presentation if and only if `g^* F` is. -/
theorem isFinitePresentation_pullback_iff_of_fullFlat {S S' : Scheme.{u}} {g : S' ⟶ S}
    (hg : HasFullFlatModule g) [Surjective g] [QuasiCompact g] (F : S.Modules)
    [F.IsQuasicoherent] :
    ((Scheme.Modules.pullback g).obj F).IsFinitePresentation ↔ F.IsFinitePresentation := by
  refine ⟨fun h ↦ prop_of_prop_pullback_of_fullFlat
    (fun M ↦ SheafOfModules.IsFinitePresentation.{u, u, u} M)
    (fun M ↦ Module.FinitePresentation _ M)
    (fun e _ ↦ isFinitePresentation_of_iso e) (fun _ _ _ ↦ inferInstance)
    (fun {_} _ {_} {_} g _ hcov h ↦ isFinitePresentation_of_forall_pullback g hcov h)
    (fun M ↦ isFinitePresentation_tilde_iff M) (fun {A B} φ hφ hs M h ↦ ?_)
    hg.fullFlatCover F h, fun _ ↦ inferInstance⟩
  algebraize [φ.hom]
  obtain ⟨N, _, _, _, _, hN⟩ := hφ
  have : Module.FinitePresentation B (B ⊗[A] M) := h
  exact hN.finitePresentation_of_tensorProduct hs.surj

end Modules

end SGA.SGA1.ExposeVIII
