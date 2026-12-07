/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import SGA.Foundations.CommAlg.SeparatingFamilyFlat

/-!
# Schematically dense families

A family of morphisms `f i : Z i ⟶ X` is schematically dense (`AlgebraicGeometry.IsSchematicallyDense`) if a function on an open subset of
`X` is zero as soon as its restrictions to all `Z i` are zero (EGA IV 11.10.2; SGA 3 IX 4.1 for families of subschemes).

* `dense_of_separating`, `separating_of_dense`: the translation into separating families of ring homomorphisms, with affine charts.

Base change is in `SGA.Foundations.SchematicDensityBaseChange`.

## References

* EGA IV 11.9, 11.10.
* SGA 3, Exposé IX, 4.1–4.5.
-/

universe w u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

namespace AlgebraicGeometry

/-- A family of morphisms `f i : Z i ⟶ X` is schematically dense if every function on an open subset of `X` whose restrictions to all `Z i`
are zero is zero. -/
def IsSchematicallyDense {X : Scheme.{u}} {I : Type w} {Z : I → Scheme.{u}} (f : ∀ i, Z i ⟶ X) : Prop :=
  ∀ (U : X.Opens) (s : Γ(X, U)), (∀ i, (f i).app U s = 0) → s = 0

namespace SchematicDensity

section Points

variable {X Y : Scheme.{u}} {R R' : CommRingCat.{u}}

/-- The value of a function at a point with values in a ring. -/
noncomputable def value (k : Spec R ⟶ X) {U : X.Opens} (e : ⊤ ≤ k ⁻¹ᵁ U) : Γ(X, U) ⟶ R :=
  k.appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom

lemma value_specMap (ψ : R ⟶ R') (k : Spec R ⟶ X) {U : X.Opens} (e : ⊤ ≤ k ⁻¹ᵁ U) (e' : ⊤ ≤ (Spec.map ψ ≫ k) ⁻¹ᵁ U) :
    value (Spec.map ψ ≫ k) e' = value k e ≫ ψ := by
  rw [value, value, Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Scheme.Hom.appLE_comp_appLE _ k U ⊤ ⊤ e le_top,
    Category.assoc, Category.assoc]
  congr 2

lemma value_comp (w : Spec R ⟶ Y) (f : Y ⟶ X) {U : X.Opens} (e : ⊤ ≤ (w ≫ f) ⁻¹ᵁ U) (e' : ⊤ ≤ w ⁻¹ᵁ (f ⁻¹ᵁ U)) :
    value (w ≫ f) e = f.app U ≫ value w e' := by
  rw [value, value, Scheme.Hom.comp_appLE, Category.assoc]

lemma value_congr {k k' : Spec R ⟶ X} (h : k = k') {U : X.Opens} (e : ⊤ ≤ k ⁻¹ᵁ U) (e' : ⊤ ≤ k' ⁻¹ᵁ U) :
    value k e = value k' e' := by
  subst h
  rfl

/-- A function is zero if all its germs are zero. -/
lemma eq_zero_of_germ {U : X.Opens} (s : Γ(X, U)) (h : ∀ (x : X) (hx : x ∈ U), X.presheaf.germ U x hx s = 0) : s = 0 :=
  TopCat.Presheaf.section_ext X.sheaf U s 0 fun x hx ↦ (h x hx).trans (map_zero _).symm

/-- A function which is zero at an open chart is zero near its points. -/
lemma germ_eq_zero (k : Spec R ⟶ X) [IsOpenImmersion k] {U : X.Opens} (e : ⊤ ≤ k ⁻¹ᵁ U) (s : Γ(X, U)) (hs : value k e s = 0)
    (y : Spec R) (x : X) (hyx : k y = x) (hx : x ∈ U) : X.presheaf.germ U x hx s = 0 := by
  subst hyx
  have hV : k ''ᵁ ⊤ ≤ U := by
    rintro _ ⟨z, -, rfl⟩
    exact e trivial
  have h1 : k.appLE U ⊤ e s = 0 := by
    have : Function.Injective (Scheme.ΓSpecIso R).hom := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
    exact this (by rw [map_zero]; exact hs)
  have h2 : X.presheaf.map (homOfLE hV).op ≫ (k.appIso ⊤).hom = k.appLE U ⊤ e := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  have h3 : X.presheaf.map (homOfLE hV).op s = 0 := by
    have : Function.Injective (k.appIso ⊤).hom := (ConcreteCategory.bijective_of_isIso (k.appIso ⊤).hom).1
    refine this ?_
    rw [map_zero, ← CommRingCat.comp_apply, h2, h1]
  rw [← X.presheaf.germ_res_apply (homOfLE hV) (k y) ⟨y, trivial, rfl⟩, h3, map_zero]

/-- Every element of `R` is the value of a function on the open subset given by an open chart. -/
lemma exists_value_eq (k : Spec R ⟶ X) [IsOpenImmersion k] (r : R) : ∃ s : Γ(X, k ''ᵁ ⊤), value k (by simp) s = r := by
  refine ⟨(k.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r), ?_⟩
  have h : (Scheme.ΓSpecIso R).inv ≫ (k.appIso ⊤).inv ≫ value k (U := k ''ᵁ ⊤) (by simp) = 𝟙 R := by
    rw [value, ← Scheme.Hom.appIso_hom', Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  exact congr($h r)

end Points

section Charts

variable {X : Scheme.{u}} {I : Type w} {Z : I → Scheme.{u}} {f : ∀ i, Z i ⟶ X}

/-- The open chart `Spec B_g` of an open chart `Spec B`. -/
noncomputable abbrev awayMap {B : CommRingCat.{u}} (g : B) : Spec (.of (Localization.Away g)) ⟶ Spec B :=
  Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))

lemma mem_range_awayMap {B : CommRingCat.{u}} (g : B) (y : Spec B) : y ∈ Set.range (awayMap g) ↔ g ∉ PrimeSpectrum.asIdeal (R := B) y := by
  have h : Set.range (awayMap g) = ((PrimeSpectrum.basicOpen (R := B) g).1 : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range _ g
  rw [h]
  exact Iff.rfl

/-- The map `B_g ⟶ C_(φ g)`. -/
noncomputable abbrev awayHom {B C : CommRingCat.{u}} (φ : B ⟶ C) (g : B) :
    CommRingCat.of (Localization.Away g) ⟶ CommRingCat.of (Localization.Away (φ.hom g)) :=
  CommRingCat.ofHom (Localization.awayMap φ.hom g)

lemma awayHom_comp {B C : CommRingCat.{u}} (φ : B ⟶ C) (g : B) : CommRingCat.ofHom (algebraMap B (Localization.Away g)) ≫ awayHom φ g =
    φ ≫ CommRingCat.ofHom (algebraMap C (Localization.Away (φ.hom g))) := by
  ext x
  exact IsLocalization.map_eq (M := Submonoid.powers g) (S := Localization.Away g) (T := Submonoid.powers (φ.hom g))
    (Q := Localization.Away (φ.hom g)) (g := φ.hom) (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, (map_pow φ.hom g n).symm⟩) x

/-- A family is schematically dense if `X` is covered by affine charts with separating families of ring homomorphisms. -/
theorem dense_of_separating (h : ∀ x : X, ∃ (B : CommRingCat.{u}) (j : Spec B ⟶ X) (_ : IsOpenImmersion j) (J : Type*)
    (C : J → CommRingCat.{u}) (φ : ∀ a, B ⟶ C a) (i : J → I) (w : ∀ a, Spec (C a) ⟶ Z (i a)), x ∈ Set.range j ∧
      (∀ a, Spec.map (φ a) ≫ j = w a ≫ f (i a)) ∧ RingHom.IsSeparatingFamily fun a ↦ (φ a).hom) : IsSchematicallyDense f := by
  intro U s hs
  refine eq_zero_of_germ s fun x hx ↦ ?_
  obtain ⟨B, j, hj, J, C, φ, i, w, ⟨y, rfl⟩, hcomm, hsep⟩ := h x
  obtain ⟨_, ⟨g, rfl⟩, hyg, hgU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show y ∈ ((j ⁻¹ᵁ U : (Spec B).Opens) : Set (Spec B)) from hx) (j ⁻¹ᵁ U).2
  let k : Spec (.of (Localization.Away g)) ⟶ X := awayMap g ≫ j
  have hk : IsOpenImmersion k := inferInstance
  obtain ⟨y', hy'⟩ : y ∈ Set.range (awayMap g) := (mem_range_awayMap g y).mpr hyg
  have e : ⊤ ≤ k ⁻¹ᵁ U := fun z _ ↦ hgU ((mem_range_awayMap g _).mp ⟨z, rfl⟩)
  have hxk : j y = k y' := by
    rw [← hy']
    rfl
  suffices hval : value k e s = 0 from germ_eq_zero k e s hval y' _ hxk.symm hx
  -- the value of `s` in `B_g`
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, htσ⟩ := IsLocalization.surj (Submonoid.powers g) (value k e s)
  have hgu : IsUnit (algebraMap B (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have htσ' : value k e s * algebraMap B (Localization.Away g) (g ^ n) = algebraMap B (Localization.Away g) t := htσ
  obtain ⟨m, hm⟩ := hsep g t fun a ↦ by
    have h1 : (w a ≫ f (i a)) = Spec.map (φ a) ≫ j := (hcomm a).symm
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap (C a) (Localization.Away ((φ a).hom g)))) ≫ w a ≫ f (i a) =
        Spec.map (awayHom (φ a) g) ≫ k := by
      rw [h1, ← Category.assoc, ← Spec.map_comp, ← awayHom_comp, Spec.map_comp, Category.assoc]
    have e1 : ⊤ ≤ (Spec.map (awayHom (φ a) g) ≫ k) ⁻¹ᵁ U := fun z _ ↦ e (x := Spec.map (awayHom (φ a) g) z) trivial
    have e2 : ⊤ ≤ ((Spec.map (CommRingCat.ofHom (algebraMap (C a) (Localization.Away ((φ a).hom g)))) ≫ w a) ≫ f (i a)) ⁻¹ᵁ U := by
      rw [Category.assoc, h2]
      exact e1
    have h3 : awayHom (φ a) g (value k e s) = 0 := by
      rw [← CommRingCat.comp_apply, ← value_specMap (awayHom (φ a) g) k e e1,
        value_congr (h2.symm.trans (Category.assoc _ _ _).symm) e1 e2, value_comp _ (f (i a)) e2 e2, CommRingCat.comp_apply, hs, map_zero]
    have h4 : algebraMap (C a) (Localization.Away ((φ a).hom g)) ((φ a).hom t) = 0 := by
      have h5 := congr($(awayHom_comp (φ a) g) t)
      have h6 := congrArg (awayHom (φ a) g) htσ'
      rw [map_mul, h3, zero_mul] at h6
      exact (h6.trans h5).symm
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers ((φ a).hom g)) _ _).mp h4
    exact ⟨m, by rw [map_mul, map_pow]; exact hm⟩
  have h7 : algebraMap B (Localization.Away g) t = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).mpr ⟨⟨_, m, rfl⟩, hm⟩
  rw [h7, map_pow] at htσ'
  exact (hgu.pow n).mul_left_eq_zero.mp htσ'

/-- On an affine chart, a schematically dense family gives a separating family of ring homomorphisms: cover the inverse image of the chart
by affine charts. -/
theorem separating_of_dense (hf : IsSchematicallyDense f) {B : CommRingCat.{u}} (j : Spec B ⟶ X) [IsOpenImmersion j] {J : I → Type*}
    {C : ∀ i, J i → CommRingCat.{u}} (w : ∀ i a, Spec (C i a) ⟶ Z i) [∀ i a, IsOpenImmersion (w i a)] (φ : ∀ i a, B ⟶ C i a)
    (hcomm : ∀ i a, Spec.map (φ i a) ≫ j = w i a ≫ f i) (hcover : ∀ i z, f i z ∈ Set.range j → ∃ a, z ∈ Set.range (w i a)) :
    RingHom.IsSeparatingFamily fun a : Σ i, J i ↦ (φ a.1 a.2).hom := by
  intro g t hgt
  let k : Spec (.of (Localization.Away g)) ⟶ X := awayMap g ≫ j
  have hk : IsOpenImmersion k := inferInstance
  obtain ⟨s, hs⟩ := exists_value_eq k (algebraMap B (Localization.Away g) t)
  have hs0 : s = 0 := by
    refine hf _ s fun i ↦ ?_
    refine eq_zero_of_germ _ fun z hz ↦ ?_
    have hz0 : f i z ∈ k ''ᵁ ⊤ := hz
    obtain ⟨y, -, hy⟩ := hz0
    obtain ⟨a, z', rfl⟩ := hcover i z ⟨awayMap g y, hy⟩
    obtain ⟨n, hn⟩ := hgt ⟨i, a⟩
    have hz' : Spec.map (φ i a) z' = awayMap g y := by
      refine j.isOpenEmbedding.injective ?_
      have h1 : j (Spec.map (φ i a) z') = f i (w i a z') := congr($(hcomm i a) z')
      rw [h1, ← hy]
      rfl
    obtain ⟨z'', rfl⟩ : z' ∈ Set.range (awayMap ((φ i a).hom g)) := by
      rw [mem_range_awayMap]
      exact (mem_range_awayMap g (Spec.map (φ i a) z')).mp ⟨y, hz'.symm⟩
    let k' : Spec (.of (Localization.Away ((φ i a).hom g))) ⟶ Z i := awayMap ((φ i a).hom g) ≫ w i a
    have hk' : IsOpenImmersion k' := inferInstance
    have h3 : k' ≫ f i = Spec.map (awayHom (φ i a) g) ≫ k := by
      rw [Category.assoc, ← hcomm, ← Category.assoc, ← Spec.map_comp, ← awayHom_comp, Spec.map_comp, Category.assoc]
    have e : ⊤ ≤ k ⁻¹ᵁ (k ''ᵁ ⊤) := by simp
    have e1 : ⊤ ≤ (Spec.map (awayHom (φ i a) g) ≫ k) ⁻¹ᵁ (k ''ᵁ ⊤) := fun z _ ↦ e (x := Spec.map (awayHom (φ i a) g) z) trivial
    have e2 : ⊤ ≤ (k' ≫ f i) ⁻¹ᵁ (k ''ᵁ ⊤) := by
      rw [h3]
      exact e1
    refine germ_eq_zero k' (U := f i ⁻¹ᵁ (k ''ᵁ ⊤)) e2 _ ?_ z'' _ rfl hz
    rw [← CommRingCat.comp_apply, ← value_comp k' (f i) e2 e2, value_congr h3 e2 e1, value_specMap _ k e e1, CommRingCat.comp_apply, hs]
    have h5 := congr($(awayHom_comp (φ i a) g) t)
    refine Eq.trans h5 ?_
    change algebraMap (C i a) (Localization.Away ((φ i a).hom g)) ((φ i a).hom t) = 0
    have hn' : (φ i a).hom g ^ n * (φ i a).hom t = 0 := by
      rw [← map_pow, ← map_mul]
      exact hn
    exact (IsLocalization.map_eq_zero_iff (Submonoid.powers ((φ i a).hom g)) _ _).mpr ⟨⟨_, n, rfl⟩, hn'⟩
  rw [hs0, map_zero] at hs
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) (Localization.Away g) t).mp hs.symm
  exact ⟨m, hm⟩

end Charts

end SchematicDensity

end AlgebraicGeometry
