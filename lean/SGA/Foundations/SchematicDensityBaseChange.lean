/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Fiber
import SGA.Foundations.SchematicDensity

/-!
# Schematically dense families and base change

Let `p : X ⟶ S` be a morphism of schemes and `f i : Z i ⟶ X` a family of morphisms.

* `IsSchematicallyDense.of_isNilpotent`: if `S = Spec A`, the family is schematically dense as soon as it is so over `A / I`, where `I` is
  a nilpotent ideal with projective graded pieces and the `Z i` are flat over `A`.
* `IsSchematicallyDense.of_fibres`: if `X` is locally noetherian and the `Z i` are flat over `S`, the family is schematically dense as soon
  as it is so in all fibres. `baseChange_of_fibres`: then it is so after every base change.
* `IsSchematicallyDense.baseChange_field`: over a field, the property is stable under extensions of the field.
* `IsSchematicallyDense.of_covering`: it descends along morphisms `X' ⟶ X` which are injective on functions, for example faithfully flat
  ones.

## References

* EGA IV 11.9, 11.10.
* SGA 3, Exposé IX, 4.1–4.5.
-/

universe w u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open RingHom.IsSeparatingFamily (baseChangeHom)

namespace AlgebraicGeometry

namespace SchematicDensity

/-- The base change of `g : Y ⟶ X` along `k : T ⟶ S`, for an `S`-scheme `X`. -/
noncomputable def baseChangeMap {S X T Y : Scheme.{u}} (p : X ⟶ S) (k : T ⟶ S) (g : Y ⟶ X) : pullback (g ≫ p) k ⟶ pullback p k :=
  pullback.map _ _ _ _ g (𝟙 T) (𝟙 S) (by simp) (by simp)

@[reassoc (attr := simp)]
lemma baseChangeMap_fst {S X T Y : Scheme.{u}} (p : X ⟶ S) (k : T ⟶ S) (g : Y ⟶ X) :
    baseChangeMap p k g ≫ pullback.fst p k = pullback.fst (g ≫ p) k ≫ g := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma baseChangeMap_snd {S X T Y : Scheme.{u}} (p : X ⟶ S) (k : T ⟶ S) (g : Y ⟶ X) :
    baseChangeMap p k g ≫ pullback.snd p k = pullback.snd (g ≫ p) k := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

section TensorChart

variable {S T X Y : Scheme.{u}} {p : X ⟶ S} {k : T ⟶ S} {A A' D E : Type u} [CommRing A] [CommRing A'] [CommRing D] [CommRing E]
  [Algebra A A'] [Algebra A D] [Algebra A E] {o : Spec (.of A) ⟶ S} {o' : Spec (.of A') ⟶ T}

/-- The structural morphism of an algebra. -/
noncomputable abbrev specAlg (A D : Type u) [CommRing A] [CommRing D] [Algebra A D] : Spec (.of D) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A D))

/-- The chart `Spec (A' ⊗ D)` of a fibre product. -/
noncomputable def tensorChart (ho : o' ≫ k = specAlg A A' ≫ o) (j : Spec (.of D) ⟶ X) (hj : j ≫ p = specAlg A D ≫ o) :
    Spec (.of (A' ⊗[A] D)) ⟶ pullback p k :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A A' D)).flip.isoPullback.hom ≫
    pullback.map (specAlg A D) (specAlg A A') p k j o' o hj.symm ho.symm

instance isOpenImmersion_tensorChart (ho : o' ≫ k = specAlg A A' ≫ o) (j : Spec (.of D) ⟶ X) (hj : j ≫ p = specAlg A D ≫ o)
    [IsOpenImmersion j] [IsOpenImmersion o'] [Mono o] : IsOpenImmersion (tensorChart ho j hj) := by
  delta tensorChart
  infer_instance

lemma range_tensorChart (ho : o' ≫ k = specAlg A A' ≫ o) (j : Spec (.of D) ⟶ X) (hj : j ≫ p = specAlg A D ≫ o) [Mono o] :
    Set.range (tensorChart ho j hj) = pullback.fst p k ⁻¹' Set.range j ∩ pullback.snd p k ⁻¹' Set.range o' := by
  rw [← Scheme.Pullback.range_map (f := specAlg A D) (g := specAlg A A') p k j o' o hj.symm ho.symm]
  delta tensorChart
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr (Scheme.Hom.surjective _), Set.image_univ]

lemma tensorChart_comp (ho : o' ≫ k = specAlg A A' ≫ o) (j : Spec (.of D) ⟶ X) (hj : j ≫ p = specAlg A D ≫ o) (g : Y ⟶ X)
    (v : Spec (.of E) ⟶ Y) (hv : v ≫ g ≫ p = specAlg A E ≫ o) (ψ : D →ₐ[A] E)
    (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j = v ≫ g) :
    Spec.map (CommRingCat.ofHom (baseChangeHom A' ψ).toRingHom) ≫ tensorChart ho j hj = tensorChart ho v hv ≫ baseChangeMap p k g := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, baseChangeMap_fst]
    delta tensorChart
    rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc,
      IsPullback.isoPullback_hom_fst_assoc, ← hψ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
  · rw [Category.assoc, Category.assoc, baseChangeMap_snd]
    delta tensorChart
    rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd_assoc, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    change baseChangeHom A' ψ (x ⊗ₜ 1) = x ⊗ₜ 1
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl

end TensorChart

/-- An affine chart of a family `f i : Z i ⟶ X` over an affine chart `o : Spec A ⟶ S` of the base: an affine open subset `Spec D` of `X`,
and a covering of its inverse images by affine open subsets `Spec (C i a)` of the `Z i`. -/
structure Chart {S X : Scheme.{u}} (p : X ⟶ S) {I : Type w} {Z : I → Scheme.{u}} (f : ∀ i, Z i ⟶ X) {A : Type u} [CommRing A]
    (o : Spec (.of A) ⟶ S) where
  D : Type u
  [ringD : CommRing D]
  [algD : Algebra A D]
  j : Spec (.of D) ⟶ X
  [openj : IsOpenImmersion j]
  hj : j ≫ p = specAlg A D ≫ o
  J : I → Type u
  C : ∀ i, J i → Type u
  [ringC : ∀ i a, CommRing (C i a)]
  [algC : ∀ i a, Algebra A (C i a)]
  φ : ∀ i a, D →ₐ[A] C i a
  v : ∀ i a, Spec (.of (C i a)) ⟶ Z i
  [openv : ∀ i a, IsOpenImmersion (v i a)]
  comm : ∀ i a, Spec.map (CommRingCat.ofHom (φ i a).toRingHom) ≫ j = v i a ≫ f i
  cover : ∀ i z, f i z ∈ Set.range j → ∃ a, z ∈ Set.range (v i a)

attribute [instance] Chart.ringD Chart.algD Chart.openj Chart.ringC Chart.algC Chart.openv

section Charts

variable {S X : Scheme.{u}} {p : X ⟶ S} {I : Type w} {Z : I → Scheme.{u}} {f : ∀ i, Z i ⟶ X} {A : Type u} [CommRing A]
  {o : Spec (.of A) ⟶ S}

/-- Charts exist near every point. -/
theorem exists_chart (p : X ⟶ S) (f : ∀ i, Z i ⟶ X) (o : Spec (.of A) ⟶ S) [IsOpenImmersion o] (x : X) (hx : p x ∈ Set.range o) :
    ∃ c : Chart p f o, x ∈ Set.range c.j := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVo⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((p ⁻¹ᵁ o.opensRange : X.Opens) : Set X) from hx) (p ⁻¹ᵁ o.opensRange).2
  let j : Spec (.of Γ(X, V)) ⟶ X := IsAffineOpen.fromSpec hV
  have hjo : Set.range (j ≫ p) ⊆ Set.range o := by
    rintro _ ⟨y, rfl⟩
    refine hVo ?_
    rw [← hV.range_fromSpec]
    exact ⟨y, rfl⟩
  let α : CommRingCat.of A ⟶ CommRingCat.of Γ(X, V) := Spec.preimage (IsOpenImmersion.lift o (j ≫ p) hjo)
  have hα : Spec.map α ≫ o = j ≫ p := by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let _ : Algebra A Γ(X, V) := α.hom.toAlgebra
  have hJo : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  let J (i : I) : Type u := {W : (Z i).affineOpens // (W : (Z i).Opens) ≤ f i ⁻¹ᵁ j.opensRange}
  let v (i : I) (a : J i) : Spec (.of Γ(Z i, a.1)) ⟶ Z i := a.1.2.fromSpec
  have hvo (i : I) (a : J i) : IsOpenImmersion (v i a) := a.1.2.isOpenImmersion_fromSpec
  have hvj (i : I) (a : J i) : Set.range (v i a ≫ f i) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    refine a.2 ?_
    change v i a y ∈ ((a.1 : (Z i).Opens) : Set (Z i))
    rw [← a.1.2.range_fromSpec]
    exact ⟨y, rfl⟩
  let ψ (i : I) (a : J i) : CommRingCat.of Γ(X, V) ⟶ CommRingCat.of Γ(Z i, a.1) :=
    Spec.preimage (IsOpenImmersion.lift j (v i a ≫ f i) (hvj i a))
  have hψ (i : I) (a : J i) : Spec.map (ψ i a) ≫ j = v i a ≫ f i := by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let _ (i : I) (a : J i) : Algebra A Γ(Z i, a.1) := ((ψ i a).hom.comp α.hom).toAlgebra
  refine ⟨⟨Γ(X, V), j, hα.symm, J, fun i a ↦ Γ(Z i, a.1), fun i a ↦ ⟨(ψ i a).hom, fun _ ↦ rfl⟩, v, hψ, fun i z hz ↦ ?_⟩, ?_⟩
  · obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ := (Z i).isBasis_affineOpens.exists_subset_of_mem_open
      (show z ∈ ((f i ⁻¹ᵁ j.opensRange : (Z i).Opens) : Set (Z i)) from hz) (f i ⁻¹ᵁ j.opensRange).2
    refine ⟨⟨⟨W, hW⟩, hWV⟩, ?_⟩
    change z ∈ Set.range hW.fromSpec
    rw [hW.range_fromSpec]
    exact hzW
  · change x ∈ Set.range hV.fromSpec
    rw [hV.range_fromSpec]
    exact hxV

variable (c : Chart p f o)

lemma Chart.hv (i : I) (a : c.J i) : c.v i a ≫ f i ≫ p = specAlg A (c.C i a) ≫ o := by
  rw [← Category.assoc, ← c.comm, Category.assoc, c.hj, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact (c.φ i a).commutes x

lemma Chart.flat [IsOpenImmersion o] (i : I) [Flat (f i ≫ p)] (a : c.J i) : Module.Flat A (c.C i a) := by
  have h1 : Flat (specAlg A (c.C i a) ≫ o) := by
    rw [← c.hv]
    infer_instance
  have h2 : Flat (specAlg A (c.C i a)) := by
    have h3 : IsPullback (specAlg A (c.C i a)) (𝟙 _) o (specAlg A (c.C i a) ≫ o) :=
      IsPullback.of_isLimit' ⟨by rw [Category.id_comp]⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.snd) (fun s ↦ by
        rw [← cancel_mono o, Category.assoc, s.condition]) (fun s ↦ Category.comp_id _) fun s m _ h ↦ by
        rw [← h, Category.comp_id])
    exact MorphismProperty.of_isPullback (P := @Flat) h3.flip h1
  exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h2)

lemma Chart.isNoetherianRing [IsLocallyNoetherian X] : IsNoetherianRing c.D := by
  have := isLocallyNoetherian_of_isOpenImmersion c.j
  exact isLocallyNoetherian_Spec.mp this

/-- If a family is schematically dense after a base change, its charts are separating after the base change. -/
theorem Chart.separating {T : Scheme.{u}} {k : T ⟶ S} (h : IsSchematicallyDense fun i ↦ baseChangeMap p k (f i)) {A' : Type u}
    [CommRing A'] [Algebra A A'] {o' : Spec (.of A') ⟶ T} [IsOpenImmersion o'] [Mono o] (ho : o' ≫ k = specAlg A A' ≫ o) :
    RingHom.IsSeparatingFamily fun a : Σ i, c.J i ↦ (baseChangeHom A' (c.φ a.1 a.2)).toRingHom := by
  refine separating_of_dense h (tensorChart ho c.j c.hj) (fun i a ↦ tensorChart ho (c.v i a) (c.hv i a))
    (fun i a ↦ CommRingCat.ofHom (baseChangeHom A' (c.φ i a)).toRingHom)
    (fun i a ↦ tensorChart_comp ho c.j c.hj (f i) (c.v i a) (c.hv i a) (c.φ i a) (c.comm i a)) fun i z hz ↦ ?_
  rw [range_tensorChart] at hz
  obtain ⟨⟨y, hy⟩, t, ht⟩ := hz
  have h1 : pullback.fst p k (baseChangeMap p k (f i) z) = f i (pullback.fst (f i ≫ p) k z) := congr($(baseChangeMap_fst p k (f i)) z)
  have h2 : pullback.snd p k (baseChangeMap p k (f i) z) = pullback.snd (f i ≫ p) k z := congr($(baseChangeMap_snd p k (f i)) z)
  obtain ⟨a, ha⟩ := c.cover i (pullback.fst (f i ≫ p) k z) ⟨y, by rw [hy, h1]⟩
  refine ⟨a, ?_⟩
  rw [range_tensorChart]
  exact ⟨ha, t, by rw [ht, h2]⟩

/-- A family is schematically dense after a base change if its charts are separating after the base change. -/
theorem dense_baseChange {T : Scheme.{u}} (k : T ⟶ S)
    (h : ∀ x : X, ∃ (A : Type u) (_ : CommRing A) (o : Spec (.of A) ⟶ S) (_ : IsOpenImmersion o) (c : Chart p f o), x ∈ Set.range c.j ∧
      ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (o' : Spec (.of A') ⟶ T) [IsOpenImmersion o'], o' ≫ k = specAlg A A' ≫ o →
        RingHom.IsSeparatingFamily fun a : Σ i, c.J i ↦ (baseChangeHom A' (c.φ a.1 a.2)).toRingHom) :
    IsSchematicallyDense fun i ↦ baseChangeMap p k (f i) := by
  refine dense_of_separating fun x' ↦ ?_
  obtain ⟨A, _, o, ho, c, ⟨y, hy⟩, hc⟩ := h (pullback.fst p k x')
  let t : T := pullback.snd p k x'
  have ht : k t ∈ o.opensRange := by
    have h1 : k t = p (pullback.fst p k x') := congr($((pullback.condition (f := p) (g := k)).symm) x')
    have h2 : p (c.j y) = o (specAlg A c.D y) := congr($(c.hj) y)
    rw [h1, ← hy, h2]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, htW, hWo⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show t ∈ ((k ⁻¹ᵁ o.opensRange : T.Opens) : Set T) from ht) (k ⁻¹ᵁ o.opensRange).2
  let o' : Spec (.of Γ(T, W)) ⟶ T := IsAffineOpen.fromSpec hW
  have ho' : Set.range (o' ≫ k) ⊆ Set.range o := by
    rintro _ ⟨z, rfl⟩
    refine hWo ?_
    rw [← hW.range_fromSpec]
    exact ⟨z, rfl⟩
  let β : CommRingCat.of A ⟶ CommRingCat.of Γ(T, W) := Spec.preimage (IsOpenImmersion.lift o (o' ≫ k) ho')
  have hβ : Spec.map β ≫ o = o' ≫ k := by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let _ : Algebra A Γ(T, W) := β.hom.toAlgebra
  have hoo : IsOpenImmersion o' := hW.isOpenImmersion_fromSpec
  refine ⟨.of (Γ(T, W) ⊗[A] c.D), tensorChart hβ.symm c.j c.hj, inferInstance, Σ i, c.J i,
    fun a ↦ .of (Γ(T, W) ⊗[A] c.C a.1 a.2), fun a ↦ CommRingCat.ofHom (baseChangeHom Γ(T, W) (c.φ a.1 a.2)).toRingHom, fun a ↦ a.1,
    fun a ↦ tensorChart hβ.symm (c.v a.1 a.2) (c.hv a.1 a.2), ?_, fun a ↦ tensorChart_comp hβ.symm c.j c.hj (f a.1) (c.v a.1 a.2)
      (c.hv a.1 a.2) (c.φ a.1 a.2) (c.comm a.1 a.2), hc _ o' hβ.symm⟩
  rw [range_tensorChart]
  refine ⟨⟨y, hy⟩, ?_⟩
  change t ∈ Set.range hW.fromSpec
  rw [hW.range_fromSpec]
  exact htW

/-- The family itself, with charts. -/
theorem dense_of_charts (h : ∀ x : X, ∃ (A : Type u) (_ : CommRing A) (o : Spec (.of A) ⟶ S) (_ : IsOpenImmersion o) (c : Chart p f o),
    x ∈ Set.range c.j ∧ RingHom.IsSeparatingFamily fun a : Σ i, c.J i ↦ (c.φ a.1 a.2).toRingHom) : IsSchematicallyDense f := by
  refine dense_of_separating fun x ↦ ?_
  obtain ⟨A, _, o, ho, c, hx, hc⟩ := h x
  exact ⟨.of c.D, c.j, inferInstance, Σ i, c.J i, fun a ↦ .of (c.C a.1 a.2), fun a ↦ CommRingCat.ofHom (c.φ a.1 a.2).toRingHom,
    fun a ↦ a.1, fun a ↦ c.v a.1 a.2, hx, fun a ↦ c.comm a.1 a.2, hc⟩

/-- The charts of a schematically dense family are separating. -/
theorem Chart.separating_self (h : IsSchematicallyDense f) :
    RingHom.IsSeparatingFamily fun a : Σ i, c.J i ↦ (c.φ a.1 a.2).toRingHom :=
  separating_of_dense (B := .of c.D) (C := fun i a ↦ .of (c.C i a)) h c.j c.v
    (fun i a ↦ CommRingCat.ofHom (c.φ i a).toRingHom) c.comm c.cover

end Charts

end SchematicDensity

open SchematicDensity

namespace IsSchematicallyDense

variable {S X : Scheme.{u}} {p : X ⟶ S} {I : Type w} {Z : I → Scheme.{u}} {f : ∀ i, Z i ⟶ X}

/-- Over an affine base `Spec A`: let `I` be a nilpotent ideal of `A` such that the modules `Iⁿ / Iⁿ⁺¹` are projective over `A / I`, and let
the `Z i` be flat over `A`. If the family is schematically dense over `A / I`, it is schematically dense. -/
theorem of_isNilpotent {A : Type u} [CommRing A] {p : X ⟶ Spec (.of A)} (N : Ideal A) (hN : IsNilpotent N)
    [∀ n, Module.Projective (A ⧸ N) (↥(N ^ n) ⧸ (N • ⊤ : Submodule A ↥(N ^ n)))] [∀ i, Flat (f i ≫ p)]
    (h : IsSchematicallyDense fun i ↦ baseChangeMap p (specAlg A (A ⧸ N)) (f i)) : IsSchematicallyDense f := by
  refine dense_of_charts (p := p) fun x ↦ ?_
  obtain ⟨c, hc⟩ := exists_chart p f (𝟙 _) x ⟨p x, rfl⟩
  refine ⟨A, inferInstance, 𝟙 _, inferInstance, c, hc, ?_⟩
  have h1 (a : Σ i, c.J i) : Module.Flat A (c.C a.1 a.2) := c.flat a.1 a.2
  exact RingHom.IsSeparatingFamily.of_isNilpotent N hN
    (c.separating h (A' := A ⧸ N) (o' := 𝟙 _) (by rw [Category.id_comp, Category.comp_id]))

/-- The charts of a family which is schematically dense in all fibres are separating over all residue fields of the base. -/
private lemma chart_residueField (h : ∀ s : S, IsSchematicallyDense fun i ↦ baseChangeMap p (S.fromSpecResidueField s) (f i)) {A : Type u}
    [CommRing A] {o : Spec (.of A) ⟶ S} [IsOpenImmersion o] (c : Chart p f o) (q : Ideal A) [hq : q.IsPrime] :
    RingHom.IsSeparatingFamily fun a : Σ i, c.J i ↦ (baseChangeHom q.ResidueField (c.φ a.1 a.2)).toRingHom := by
  let s' : Spec (.of A) := (⟨q, hq⟩ : PrimeSpectrum A)
  let s : S := o s'
  let K := S.residueField s
  have hlift : Set.range (S.fromSpecResidueField s) ⊆ Set.range o := by
    rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
    exact ⟨s', rfl⟩
  let α : CommRingCat.of A ⟶ CommRingCat.of K := Spec.preimage (IsOpenImmersion.lift o (S.fromSpecResidueField s) hlift)
  have hα : Spec.map α ≫ o = S.fromSpecResidueField s := by rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  let _ : Algebra A K := α.hom.toAlgebra
  have h1 := c.separating (h s) (A' := K) (o' := 𝟙 _) (by rw [Category.id_comp]; exact hα.symm)
  -- the kernel of `A → κ(s)` is `q`
  let z : Spec (.of K) := (⊥ : PrimeSpectrum K)
  have hz : Spec.map α z = s' := by
    refine o.isOpenEmbedding.injective ?_
    have h2 : o (Spec.map α z) = S.fromSpecResidueField s z := congr($hα z)
    rw [h2, Scheme.fromSpecResidueField_apply]
  have hker : RingHom.ker (algebraMap A K) = q := congrArg PrimeSpectrum.asIdeal hz
  let g : q.ResidueField →ₐ[A] K := Ideal.ResidueField.liftₐ q (Algebra.ofId A K) hker.ge fun a ha ↦
    (IsUnit.mk0 (algebraMap A K a) fun h0 ↦ ha (hker.le h0) : _)
  have hg : Function.Injective g := g.toRingHom.injective
  refine h1.of_injective (Algebra.TensorProduct.map g (AlgHom.id A c.D)).toRingHom ?_
    (fun a ↦ (Algebra.TensorProduct.map g (AlgHom.id A (c.C a.1 a.2))).toRingHom) fun a x ↦ ?_
  · let _ : Algebra q.ResidueField K := g.toRingHom.toAlgebra
    have htower : IsScalarTower A q.ResidueField K := IsScalarTower.of_algebraMap_eq fun a ↦ (g.commutes a).symm
    have hx (x : q.ResidueField ⊗[A] c.D) : Algebra.TensorProduct.map g (AlgHom.id A c.D) x =
        Algebra.TensorProduct.cancelBaseChange A q.ResidueField K K c.D (1 ⊗ₜ x) := by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, TensorProduct.tmul_zero, map_zero]
      | tmul y z =>
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
        rfl
      | add y z hy hz => rw [map_add, TensorProduct.tmul_add, map_add, hy, hz]
    intro x y hxy
    have h2 : Algebra.TensorProduct.map g (AlgHom.id A c.D) x = Algebra.TensorProduct.map g (AlgHom.id A c.D) y := hxy
    rw [hx, hx] at h2
    exact Algebra.TensorProduct.includeRight_injective (R := q.ResidueField) (A := K) (B := q.ResidueField ⊗[A] c.D)
      (algebraMap q.ResidueField K).injective
      ((Algebra.TensorProduct.cancelBaseChange A q.ResidueField K K c.D).injective h2)
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y z => rfl
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

/-- Let `X` be a locally noetherian `S`-scheme and `f i : Z i ⟶ X` a family of `S`-morphisms, with `Z i` flat over `S`. If the family is
schematically dense in all fibres, then it is schematically dense. (EGA IV 11.10.9; `X` need not be flat over `S`.) -/
theorem of_fibres [IsLocallyNoetherian X] [∀ i, Flat (f i ≫ p)]
    (h : ∀ s : S, IsSchematicallyDense fun i ↦ baseChangeMap p (S.fromSpecResidueField s) (f i)) : IsSchematicallyDense f := by
  refine dense_of_charts (p := p) fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p x)) isOpen_univ
  let o : Spec (.of Γ(S, U)) ⟶ S := IsAffineOpen.fromSpec hU
  have ho : IsOpenImmersion o := hU.isOpenImmersion_fromSpec
  obtain ⟨c, hc⟩ := exists_chart p f o x (by rw [hU.range_fromSpec]; exact hxU)
  have h1 (a : Σ i, c.J i) : Module.Flat Γ(S, U) (c.C a.1 a.2) := c.flat a.1 a.2
  have h2 := c.isNoetherianRing
  exact ⟨Γ(S, U), inferInstance, o, ho, c, hc, RingHom.IsSeparatingFamily.of_residueField fun q _ ↦ chart_residueField h c q⟩

/-- Let `X` be a locally noetherian `S`-scheme and `f i : Z i ⟶ X` a family of `S`-morphisms, with `Z i` flat over `S`. If the family is
schematically dense in all fibres, then it is schematically dense after every base change `T ⟶ S`. (EGA IV 11.10.9; `S` need not be
locally noetherian.) -/
theorem baseChange_of_fibres [IsLocallyNoetherian X] [∀ i, Flat (f i ≫ p)]
    (h : ∀ s : S, IsSchematicallyDense fun i ↦ baseChangeMap p (S.fromSpecResidueField s) (f i)) {T : Scheme.{u}} (k : T ⟶ S) :
    IsSchematicallyDense fun i ↦ baseChangeMap p k (f i) := by
  refine dense_baseChange k fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p x)) isOpen_univ
  let o : Spec (.of Γ(S, U)) ⟶ S := IsAffineOpen.fromSpec hU
  have ho : IsOpenImmersion o := hU.isOpenImmersion_fromSpec
  obtain ⟨c, hc⟩ := exists_chart p f o x (by rw [hU.range_fromSpec]; exact hxU)
  have h1 (a : Σ i, c.J i) : Module.Flat Γ(S, U) (c.C a.1 a.2) := c.flat a.1 a.2
  have h2 := c.isNoetherianRing
  exact ⟨Γ(S, U), inferInstance, o, ho, c, hc, fun A' _ _ _ _ _ ↦
    RingHom.IsSeparatingFamily.tensor_of_residueField (fun q _ ↦ chart_residueField h c q) A'⟩

/-- Over a field `k`, a schematically dense family stays schematically dense over every extension of `k`. (EGA IV 11.10.6; no finiteness
condition.) -/
theorem baseChange_field {k K : Type u} [Field k] [Field K] [Algebra k K] {p : X ⟶ Spec (.of k)} (h : IsSchematicallyDense f) :
    IsSchematicallyDense fun i ↦ baseChangeMap p (specAlg k K) (f i) := by
  refine dense_baseChange (specAlg k K) fun x ↦ ?_
  obtain ⟨c, hc⟩ := exists_chart p f (𝟙 _) x ⟨p x, rfl⟩
  refine ⟨k, inferInstance, 𝟙 _, inferInstance, c, hc, fun A' _ _ o' _ ho' ↦ ?_⟩
  -- an affine open subset of `Spec K` is a localization of `K`, so it is `Spec K` or empty
  by_cases hA' : Subsingleton A'
  · intro g t _
    have : Subsingleton (A' ⊗[k] c.D) := ⟨fun a b ↦ by
      rw [← one_mul a, ← one_mul b, show (1 : A' ⊗[k] c.D) = (1 : A') ⊗ₜ 1 from rfl, Subsingleton.elim (1 : A') 0,
        TensorProduct.zero_tmul, zero_mul, zero_mul]⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hne : Nontrivial A' := not_subsingleton_iff_nontrivial.mp hA'
    have hne' : Nonempty (Spec (.of A')) := inferInstanceAs (Nonempty (PrimeSpectrum A'))
    have hsurj : Surjective o' := by
      have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      exact ⟨fun y ↦ ⟨hne'.some, Subsingleton.elim _ _⟩⟩
    have hiso : IsIso o' := (isIso_iff_isOpenImmersion_and_epi_base o').mpr ⟨inferInstance, by
      rw [TopCat.epi_iff_surjective]
      exact hsurj.surj⟩
    let e : CommRingCat.of K ⟶ CommRingCat.of A' := Spec.preimage o'
    have he : Spec.map e = o' := Spec.map_preimage o'
    have hebij : Function.Bijective e := by
      have h1 : IsIso (Spec.map e) := by rwa [he]
      exact isIso_SpecMap_iff.mp h1
    have hcomm (a : k) : e (algebraMap k K a) = algebraMap k A' a := by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap k K) ≫ e) = Spec.map (CommRingCat.ofHom (algebraMap k A')) := by
        rw [Spec.map_comp, he]
        exact ho'.trans (Category.comp_id _)
      exact congr($(Spec.map_injective h1) a)
    let E : K ≃ₐ[k] A' := AlgEquiv.ofBijective (⟨e.hom, hcomm⟩ : K →ₐ[k] A') hebij
    refine (RingHom.IsSeparatingFamily.tensor_field K (c.separating_self h)).of_injective
      (Algebra.TensorProduct.map E.symm.toAlgHom (AlgHom.id k c.D)).toRingHom ?_
      (fun a ↦ (Algebra.TensorProduct.map E.symm.toAlgHom (AlgHom.id k (c.C a.1 a.2))).toRingHom) fun a x ↦ ?_
    · exact (Algebra.TensorProduct.congr E.symm (AlgEquiv.refl (R := k) (A₁ := c.D))).injective
    · induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul y z => rfl
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

/-- Descent: suppose that a function on an open subset of `X` is zero if its inverse image under `q : X' ⟶ X` is zero, and that every `f' i`
maps to `f i`. If the family of the `f' i : Z' i ⟶ X'` is schematically dense, then the family of the `f i` is so too. -/
theorem of_covering {X' : Scheme.{u}} (q : X' ⟶ X) (hq : ∀ U : X.Opens, Function.Injective (q.app U)) {Z' : I → Scheme.{u}}
    {f' : ∀ i, Z' i ⟶ X'} (g : ∀ i, Z' i ⟶ Z i) (hg : ∀ i, g i ≫ f i = f' i ≫ q) (h : IsSchematicallyDense f') :
    IsSchematicallyDense f := by
  intro U s hs
  refine hq U ?_
  rw [map_zero]
  refine h (q ⁻¹ᵁ U) _ fun i ↦ ?_
  have h1 : (f' i ≫ q).app U s = (f' i).app (q ⁻¹ᵁ U) (q.app U s) := by
    rw [Scheme.Hom.comp_app]
    rfl
  have h2 : (g i ≫ f i).app U s = 0 := by
    rw [Scheme.Hom.comp_app]
    change (g i).app (f i ⁻¹ᵁ U) ((f i).app U s) = 0
    rw [hs, map_zero]
  have h3 : ∀ {l : Z' i ⟶ X} (_ : g i ≫ f i = l), l.app U s = 0 := by
    rintro _ rfl
    exact h2
  rw [← h1]
  exact h3 (hg i)

/-- If the inverse image of a function under a flat morphism is zero, then the function is zero near the image of the morphism. -/
lemma germ_eq_zero_of_flat {X' : Scheme.{u}} (q : X' ⟶ X) [Flat q] {U : X.Opens} (s : Γ(X, U)) (hs : q.app U s = 0) (x' : X')
    (hx : q x' ∈ U) : X.presheaf.germ U (q x') hx s = 0 := by
  have hinj : Function.Injective (q.stalkMap x') := by
    algebraize [(q.stalkMap x').hom]
    have : Module.FaithfullyFlat (X.presheaf.stalk (q x')) (X'.presheaf.stalk x') :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap q x') (q.toLRSHom.prop x')
    exact ‹RingHom.FaithfullyFlat _›.injective
  refine hinj ?_
  rw [map_zero, Scheme.Hom.germ_stalkMap_apply, hs, map_zero]

/-- A faithfully flat morphism is injective on functions. -/
lemma app_injective_of_flat {X' : Scheme.{u}} (q : X' ⟶ X) [Flat q] [Surjective q] (U : X.Opens) : Function.Injective (q.app U) := by
  refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ eq_zero_of_germ s fun x hx ↦ ?_
  obtain ⟨x', rfl⟩ := q.surjective x
  exact germ_eq_zero_of_flat q s hs x' hx

/-- Local descent: it is enough to check schematic density after flat morphisms `q : X' ⟶ X` whose images cover `X`. -/
theorem of_local_covering (h : ∀ x : X, ∃ (X' : Scheme.{u}) (q : X' ⟶ X) (_ : Flat q) (Z' : I → Scheme.{u}) (f' : ∀ i, Z' i ⟶ X')
    (g : ∀ i, Z' i ⟶ Z i), x ∈ Set.range q ∧ (∀ i, g i ≫ f i = f' i ≫ q) ∧ IsSchematicallyDense f') : IsSchematicallyDense f := by
  intro U s hs
  refine eq_zero_of_germ s fun x hx ↦ ?_
  obtain ⟨X', q, hq, Z', f', g, ⟨x', rfl⟩, hg, hf'⟩ := h x
  refine germ_eq_zero_of_flat q s (hf' (q ⁻¹ᵁ U) _ fun i ↦ ?_) x' hx
  have h1 : (f' i ≫ q).app U s = (f' i).app (q ⁻¹ᵁ U) (q.app U s) := by
    rw [Scheme.Hom.comp_app]
    rfl
  have h2 : (g i ≫ f i).app U s = 0 := by
    rw [Scheme.Hom.comp_app]
    change (g i).app (f i ⁻¹ᵁ U) ((f i).app U s) = 0
    rw [hs, map_zero]
  have h3 : ∀ {l : Z' i ⟶ X} (_ : g i ≫ f i = l), l.app U s = 0 := by
    rintro _ rfl
    exact h2
  rw [← h1]
  exact h3 (hg i)

/-- Schematic density descends along faithfully flat morphisms: if the base change of the family along a faithfully flat morphism
`S' ⟶ S` is schematically dense, the family is so. (EGA IV 11.10.5 (i)) -/
theorem of_baseChange_flat {S' : Scheme.{u}} (k : S' ⟶ S) [Flat k] [Surjective k]
    (h : IsSchematicallyDense fun i ↦ baseChangeMap p k (f i)) : IsSchematicallyDense f :=
  of_covering (pullback.fst p k) (app_injective_of_flat _) (fun i ↦ pullback.fst (f i ≫ p) k)
    (fun i ↦ (baseChangeMap_fst p k (f i)).symm) h

end IsSchematicallyDense

end AlgebraicGeometry
