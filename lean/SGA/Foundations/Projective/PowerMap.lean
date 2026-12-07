/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Picard.Basic
import SGA.Foundations.Projective.AwayTwist
import SGA.Foundations.Projective.ProjBaseChange
import SGA.Foundations.Projective.Segre

/-!
# Maps between projective spectra that multiply the degree

Let `A` and `S` be graded rings, and let `x i` be elements of degree `1` of `S` whose open sets `D₊(x i)`
cover `Proj S`. A ring homomorphism `ψ : A → S` that sends elements of degree `d` to elements of degree
`d e`, for a fixed `e`, defines a morphism `Proj S ⟶ Proj A`, if the images of the homogeneous elements
of positive degree have no common zero (`AlgebraicGeometry.Proj.powMap`).

Example: three forms of degree `e` in two variables, without a common zero, define a map from the line
to the plane.

* `powMap_preimage_basicOpen`: the inverse image of `D₊(t)` is `D₊(ψ t)`.
* `awayι_powMap`: the map on the chart `D₊(x i)`, if `x i ^ e` is in the image of the elements of degree
  `1`.
* `fieldPoint`: a ring homomorphism from `A` to a field `K` that is not zero on some element of degree `1`
  defines a point of `Proj A` with values in `K`. Every such point has this form
  (`exists_eq_fieldPoint`), and `powMap` sends the point of `Φ` to the point of `Φ ∘ ψ`
  (`fieldPoint_powMap`).
-/

universe u

open CategoryTheory TopologicalSpace HomogeneousLocalization

noncomputable section

namespace AlgebraicGeometry.Proj

variable {k l A S : Type u} [CommRing k] [CommRing l] [CommRing A] [Algebra k A] [CommRing S]
  [Algebra l S] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (ℬ : ℕ → Submodule l S) [GradedAlgebra ℬ]

lemma isUnit_of_eq_one' {M : Type*} [Monoid M] {a : M} (h : a = 1) : IsUnit a := h ▸ isUnit_one

/-- If `Φ(r) = 1`, the homomorphism `S_(r) → D` sends `s / rᵈ` to `Φ(s)`. -/
lemma awayLift_awayFrac_of_eq_one {D : Type*} [CommRing D] {r : A} (hr : r ∈ 𝒜 1) (Φ : A →+* D)
    (hu : IsUnit (Φ r)) (h1 : Φ r = 1) {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    awayLift Φ hu (awayFrac 𝒜 hr a ha) = Φ a := by
  have h := awayLift_awayFrac_mul 𝒜 hr Φ hu ha
  generalize awayLift Φ hu (awayFrac 𝒜 hr a ha) = z at h ⊢
  rw [h1, one_pow, mul_one] at h
  exact h

/-- The constants of `S_(r)`. -/
lemma algebraMap_eq_awayFrac {r : A} (hr : r ∈ 𝒜 1) (c : k) :
    algebraMap k (Away 𝒜 r) c =
      awayFrac 𝒜 hr (algebraMap k A c) (SetLike.algebraMap_mem_graded 𝒜 c) := by
  apply val_injective
  rw [Algebra.algebraMap_eq_smul_one, val_smul, val_one, ← Algebra.algebraMap_eq_smul_one,
    val_awayFrac, IsScalarTower.algebraMap_apply k A (Localization.Away r),
    ← Localization.mk_one_eq_algebraMap]
  congr 1
  exact Subtype.ext (pow_zero r).symm

section Map

variable {ι : Type u} (x : ι → S) (hx : ∀ i, x i ∈ ℬ 1)
  (hcov : ⨆ i, basicOpen ℬ (x i) = ⊤) {e : ℕ} (ψ : A →+* S)
  (hψ : ∀ d, ∀ a ∈ 𝒜 d, ψ a ∈ ℬ (d * e))

/-- Division by a power of `r`: the homomorphism `S → S_(r)`, `s ↦ s / rᵈ` for `s` of degree `d`. -/
def dehomAway {r : S} (hr : r ∈ ℬ 1) : S →+* Away ℬ r := awayTwist ℬ hr (RingHom.id _) 1

lemma dehomAway_apply {r : S} (hr : r ∈ ℬ 1) {d : ℕ} {s : S} (hs : s ∈ ℬ d) :
    dehomAway ℬ hr s = awayFrac ℬ hr s hs := by
  rw [dehomAway, awayTwist_apply ℬ hr _ _ hs, one_pow, mul_one, RingHom.id_apply]

lemma dehomAway_self {r : S} (hr : r ∈ ℬ 1) : dehomAway ℬ hr r = 1 := by
  rw [dehomAway_apply ℬ hr hr, awayFrac_self]

lemma awayToSection_dehomAway {r : S} (hr : r ∈ ℬ 1) {d : ℕ} {s : S} (hs : s ∈ ℬ d) :
    awayToSection ℬ r (dehomAway ℬ hr s) = fracSection ℬ hs (pow_mem_of_mem_one ℬ hr d)
      (basicOpen ℬ r) (basicOpen_le_basicOpen_pow ℬ _ _) := by
  rw [dehomAway_apply ℬ hr hs, awayFrac, awayToSection_mk]
  exact fracSection_eq _ _ _ _ _ _ _ rfl

/-- The functions that define `powMap`. -/
def powGradedHom : ((twistingSheaf ℬ x hx hcov).pow e).GradedHom 𝒜 where
  app (i : ι) := ((awayToSection ℬ (x i)).hom.comp (dehomAway ℬ (hx i))).comp ψ
  app_mem (i j : ι) d P hP := by
    have h := twistingSheaf.homogeneousSection_compat x hx (hψ d P hP) i j
    have h1 (n : ℕ) (u : Γ(Proj ℬ, basicOpen ℬ (x i) ⊓ basicOpen ℬ (x j))ˣ) :
        ((u ^ (e : ℤ) : Γ(Proj ℬ, basicOpen ℬ (x i) ⊓ basicOpen ℬ (x j))ˣ) :
          Γ(Proj ℬ, basicOpen ℬ (x i) ⊓ basicOpen ℬ (x j))) ^ n = u.val ^ (n * e) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
    have h2 := awayToSection_dehomAway ℬ (hx i) (hψ d P hP)
    have h3 := awayToSection_dehomAway ℬ (hx j) (hψ d P hP)
    refine (congrArg ((Proj ℬ).presheaf.map (homOfLE (inf_le_left :
      basicOpen ℬ (x i) ⊓ basicOpen ℬ (x j) ≤ _)).op) h2).trans (h.trans ?_)
    exact congrArg₂ (· * ·) (h1 d (twistingUnit ℬ x hx i j)).symm
      (congrArg ((Proj ℬ).presheaf.map (homOfLE (inf_le_right :
        basicOpen ℬ (x i) ⊓ basicOpen ℬ (x j) ≤ _)).op) h3).symm

omit [GradedAlgebra 𝒜] in
lemma powGradedHom_app (i : ι) (a : A) :
    (powGradedHom 𝒜 ℬ x hx hcov ψ hψ).app i a =
      awayToSection ℬ (x i) (dehomAway ℬ (hx i) (ψ a)) := rfl

omit [GradedAlgebra 𝒜] in
lemma nonvanishingLocus_powGradedHom {d : ℕ} {t : A} (ht : t ∈ 𝒜 d) :
    ((twistingSheaf ℬ x hx hcov).pow e).nonvanishingLocus
      ((powGradedHom 𝒜 ℬ x hx hcov ψ hψ).sec ht) = basicOpen ℬ (ψ t) := by
  change ⨆ i : ι, (Proj ℬ).basicOpen (awayToSection ℬ (x i) (dehomAway ℬ (hx i) (ψ t))) = _
  simp only [awayToSection_dehomAway ℬ (hx _) (hψ d t ht), basicOpen_fracSection, ← iSup_inf_eq,
    hcov, top_inf_eq]

variable (h : ∀ p : Proj ℬ, ∃ (d : ℕ) (t : A) (_ : 0 < d) (_ : t ∈ 𝒜 d), p ∈ basicOpen ℬ (ψ t))

include h in
omit [GradedAlgebra 𝒜] in
lemma exists_mem_nonvanishingLocus (p : Proj ℬ) : ∃ (d : ℕ) (t : A) (_ : 0 < d) (ht : t ∈ 𝒜 d),
    p ∈ ((twistingSheaf ℬ x hx hcov).pow e).nonvanishingLocus
      ((powGradedHom 𝒜 ℬ x hx hcov ψ hψ).sec ht) := by
  obtain ⟨d, t, hd, ht, hp⟩ := h p
  exact ⟨d, t, hd, ht, by rwa [nonvanishingLocus_powGradedHom]⟩

/-- The morphism `Proj S ⟶ Proj A` defined by a homomorphism that multiplies the degree by `e`. -/
def powMap : Proj ℬ ⟶ Proj 𝒜 :=
  (powGradedHom 𝒜 ℬ x hx hcov ψ hψ).toProj (exists_mem_nonvanishingLocus 𝒜 ℬ x hx hcov ψ hψ h)

/-- The inverse image of `D₊(t)` is `D₊(ψ t)`. -/
lemma powMap_preimage_basicOpen {d : ℕ} {t : A} (ht : t ∈ 𝒜 d) (hd : 0 < d) :
    powMap 𝒜 ℬ x hx hcov ψ hψ h ⁻¹ᵁ basicOpen 𝒜 t = basicOpen ℬ (ψ t) := by
  rw [powMap, Scheme.LineBundle.GradedHom.toProj_preimage_basicOpen _ _ ht hd,
    nonvanishingLocus_powGradedHom]

lemma isUnit_dehomAway {i : ι} {t : A} (hi : ψ t = x i ^ e) :
    IsUnit (((dehomAway ℬ (hx i)).comp ψ) t) := by
  rw [RingHom.comp_apply, hi, map_pow, dehomAway_self, one_pow]
  exact isUnit_one

/-- The map on the chart `D₊(x i)`, if `x i ^ e` is the image of `t`. -/
@[reassoc]
lemma awayι_powMap {i : ι} {t : A} (ht : t ∈ 𝒜 1) (hi : ψ t = x i ^ e) :
    awayι ℬ (x i) (hx i) one_pos ≫ powMap 𝒜 ℬ x hx hcov ψ hψ h =
      Spec.map (CommRingCat.ofHom (awayLift ((dehomAway ℬ (hx i)).comp ψ)
        (isUnit_dehomAway ℬ x hx ψ hi))) ≫ awayι 𝒜 t ht one_pos := by
  let φ := powGradedHom 𝒜 ℬ x hx hcov ψ hψ
  let θ : A →+* Γ(Proj ℬ, basicOpen ℬ (x i)) :=
    ((awayToSection ℬ (x i)).hom.comp (dehomAway ℬ (hx i))).comp ψ
  have hθt : θ t = 1 := by
    change awayToSection ℬ (x i) (dehomAway ℬ (hx i) (ψ t)) = 1
    rw [hi, map_pow, dehomAway_self, one_pow, map_one]
  have hle : basicOpen ℬ (x i) ≤ (Proj ℬ).basicOpen (θ t) := by
    rw [hθt, Scheme.basicOpen_of_isUnit _ isUnit_one]
  let j : Scheme.LineBundle.GradedHom.ChartIndex (L := (twistingSheaf ℬ x hx hcov).pow e) (𝒜 := 𝒜) :=
    ⟨i, 1, t, one_pos, ht⟩
  have h1 : (Proj ℬ).homOfLE hle ≫ ((Proj ℬ).basicOpen (θ t)).ι ≫ powMap 𝒜 ℬ x hx hcov ψ hψ h =
      (Proj ℬ).homOfLE hle ≫ chartHom (𝒜 := 𝒜) θ ht one_pos :=
    congrArg ((Proj ℬ).homOfLE hle ≫ ·) (φ.ι_toProj _ j)
  rw [← Category.assoc, (Proj ℬ).homOfLE_ι] at h1
  rw [← basicOpenIsoSpec_inv_ι ℬ (x i) (hx i) one_pos, Category.assoc, h1, Iso.inv_comp_eq,
    basicOpenIsoSpec_hom, chartHom, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    basicOpenToSpec, Category.assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 3
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  obtain ⟨d, a, ha, rfl⟩ := awayFrac_surjective 𝒜 ht z
  have h3 : ((dehomAway ℬ (hx i)).comp ψ) t = 1 := by
    rw [RingHom.comp_apply, hi, map_pow, dehomAway_self, one_pow]
  have h2 := awayLift_awayFrac_of_eq_one 𝒜 ht ((dehomAway ℬ (hx i)).comp ψ)
    (isUnit_dehomAway ℬ x hx ψ hi) h3 ha
  have h4 := awayToSections_mk θ ht d a (by simpa using ha)
  have h5 : resBasicOpen θ t t = 1 := by
    rw [resBasicOpen_apply, hθt, map_one]
  rw [h5, one_pow, mul_one] at h4
  change (Proj ℬ).presheaf.map (homOfLE hle).op (awayToSections 𝒜 θ t (awayFrac 𝒜 ht a ha)) =
    awayToSection ℬ (x i) (awayLift ((dehomAway ℬ (hx i)).comp ψ) _ (awayFrac 𝒜 ht a ha))
  rw [h2, awayFrac, h4, resBasicOpen_apply, Scheme.presheaf_map_map_apply' (k := 𝟙 _)]
  exact congrArg (fun w ↦ (Proj ℬ).presheaf.map (𝟙 _).op w) rfl |>.trans (by simp; rfl)

/-- If the homomorphism is linear over `k`, the morphism is a morphism over `k`. -/
lemma powMap_toSpecBase {k A S : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing S]
    [Algebra k S] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (ℬ : ℕ → Submodule k S) [GradedAlgebra ℬ]
    {ι : Type u} (x : ι → S) (hx : ∀ i, x i ∈ ℬ 1) (hcov : ⨆ i, basicOpen ℬ (x i) = ⊤) {e : ℕ}
    (ψ : A →ₐ[k] S) (hψ : ∀ d, ∀ a ∈ 𝒜 d, (ψ : A →+* S) a ∈ ℬ (d * e))
    (h : ∀ p : Proj ℬ, ∃ (d : ℕ) (t : A) (_ : 0 < d) (_ : t ∈ 𝒜 d),
      p ∈ basicOpen ℬ ((ψ : A →+* S) t))
    (H : ∀ i, ∃ t ∈ 𝒜 1, ψ t = x i ^ e) :
    powMap 𝒜 ℬ x hx hcov (ψ : A →+* S) hψ h ≫ toSpecBase 𝒜 = toSpecBase ℬ := by
  refine ((Proj ℬ).openCoverOfIsOpenCover (fun i ↦ basicOpen ℬ (x i)) hcov).hom_ext _ _
    fun i : ι ↦ ?_
  obtain ⟨t, ht, hi⟩ := H i
  have h1 : (basicOpen ℬ (x i)).ι =
      (basicOpenIsoSpec ℬ (x i) (hx i) one_pos).hom ≫ awayι ℬ (x i) (hx i) one_pos := by
    rw [← basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  change (basicOpen ℬ (x i)).ι ≫ _ = (basicOpen ℬ (x i)).ι ≫ _
  rw [h1, Category.assoc, Category.assoc, awayι_toSpecBase,
    awayι_powMap_assoc 𝒜 ℬ x hx hcov (ψ : A →+* S) hψ h ht hi, awayι_toSpecBase, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  have h3 : ((dehomAway ℬ (hx i)).comp (ψ : A →+* S)) t = 1 := by
    rw [RingHom.comp_apply]
    exact (congrArg (dehomAway ℬ (hx i)) hi).trans (by rw [map_pow, dehomAway_self, one_pow])
  have h4 : awayLift ((dehomAway ℬ (hx i)).comp (ψ : A →+* S)) (isUnit_dehomAway ℬ x hx _ hi)
      (algebraMap k (Away 𝒜 t) r) = algebraMap k (Away ℬ (x i)) r := by
    rw [algebraMap_eq_awayFrac 𝒜 ht, awayLift_awayFrac_of_eq_one 𝒜 ht _ _ h3, RingHom.comp_apply,
      algebraMap_eq_awayFrac ℬ (hx i), ← dehomAway_apply ℬ (hx i)]
    exact congrArg _ (ψ.commutes r)
  exact h4

end Map

section Points

variable {K : Type u} [Field K]

/-- The point of `Proj A` with values in `K` defined by a homomorphism `Φ : A → K` and an element `r` of
degree `1` with `Φ(r) ≠ 0`. -/
def fieldPoint (Φ : A →+* K) {r : A} (hr : r ∈ 𝒜 1) (hu : IsUnit (Φ r)) : Spec (.of K) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (awayLift Φ hu)) ≫ awayι 𝒜 r hr one_pos

/-- Every point with values in `K` that lies in `D₊(r)` is the point of a homomorphism `Φ` with
`Φ(r) = 1`. -/
lemma exists_eq_fieldPoint (p : Spec (.of K) ⟶ Proj 𝒜) {r : A} (hr : r ∈ 𝒜 1)
    (hp : p default ∈ basicOpen 𝒜 r) :
    ∃ (Φ : A →+* K) (h1 : Φ r = 1), p = fieldPoint 𝒜 Φ hr (isUnit_of_eq_one' h1) := by
  have hrange : Set.range p ⊆ Set.range (awayι 𝒜 r hr one_pos) := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    have : p default ∈ (awayι 𝒜 r hr one_pos).opensRange := by rwa [opensRange_awayι]
    exact this
  obtain ⟨κ, hκ⟩ := Spec.map_surjective (IsOpenImmersion.lift (awayι 𝒜 r hr one_pos) p hrange)
  have h1 : awayTwist 𝒜 hr κ.hom 1 r = 1 := awayTwist_self 𝒜 hr _ _
  refine ⟨awayTwist 𝒜 hr κ.hom 1, h1, ?_⟩
  rw [fieldPoint, ← IsOpenImmersion.lift_fac (awayι 𝒜 r hr one_pos) p hrange, ← hκ]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  obtain ⟨d, a, ha, rfl⟩ := awayFrac_surjective 𝒜 hr z
  have h2 := awayLift_awayFrac_of_eq_one 𝒜 hr _ (isUnit_of_eq_one' h1) h1 ha
  rw [awayTwist_apply 𝒜 hr _ _ ha, one_pow, mul_one] at h2
  exact h2.symm

/-- The homomorphism `Φ` with `Φ(r) = 1` is determined by the point. -/
lemma fieldPoint_injective {Φ Φ' : A →+* K} {r : A} (hr : r ∈ 𝒜 1) (h1 : Φ r = 1) (h1' : Φ' r = 1)
    (hu : IsUnit (Φ r)) (hu' : IsUnit (Φ' r))
    (h : fieldPoint 𝒜 Φ hr hu = fieldPoint 𝒜 Φ' hr hu') : Φ = Φ' := by
  rw [fieldPoint, fieldPoint, cancel_mono] at h
  have h2 := Spec.map_injective h
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ |> RingHom.ext
  · rw [map_zero, map_zero]
  · rintro d ⟨a, ha⟩
    have e1 := awayLift_awayFrac_of_eq_one 𝒜 hr Φ hu h1 ha
    have e2 := awayLift_awayFrac_of_eq_one 𝒜 hr Φ' hu' h1' ha
    change Φ a = Φ' a
    rw [← e1, ← e2]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h2) _
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

/-- The image of the point of `Φ` under `powMap` is the point of `Φ ∘ ψ`. -/
lemma fieldPoint_powMap {ι : Type u} (x : ι → S) (hx : ∀ i, x i ∈ ℬ 1)
    (hcov : ⨆ i, basicOpen ℬ (x i) = ⊤) {e : ℕ} (ψ : A →+* S)
    (hψ : ∀ d, ∀ a ∈ 𝒜 d, ψ a ∈ ℬ (d * e))
    (h : ∀ p : Proj ℬ, ∃ (d : ℕ) (t : A) (_ : 0 < d) (_ : t ∈ 𝒜 d), p ∈ basicOpen ℬ (ψ t))
    {i : ι} {t : A} (ht : t ∈ 𝒜 1) (hi : ψ t = x i ^ e) (Φ : S →+* K) (h1 : Φ (x i) = 1) :
    fieldPoint ℬ Φ (hx i) (isUnit_of_eq_one' h1) ≫ powMap 𝒜 ℬ x hx hcov ψ hψ h =
      fieldPoint 𝒜 (Φ.comp ψ) ht (isUnit_of_eq_one' (by
        rw [RingHom.comp_apply, hi, map_pow, h1, one_pow])) := by
  rw [fieldPoint, Category.assoc, awayι_powMap 𝒜 ℬ x hx hcov ψ hψ h ht hi, ← Spec.map_comp_assoc,
    fieldPoint]
  congr 3
  have h3 : ((dehomAway ℬ (hx i)).comp ψ) t = 1 := by
    rw [RingHom.comp_apply, hi, map_pow, dehomAway_self, one_pow]
  have h4 : (Φ.comp ψ) t = 1 := by rw [RingHom.comp_apply, hi, map_pow, h1, one_pow]
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  obtain ⟨d, a, ha, rfl⟩ := awayFrac_surjective 𝒜 ht z
  have e1 := awayLift_awayFrac_of_eq_one 𝒜 ht ((dehomAway ℬ (hx i)).comp ψ)
    (isUnit_dehomAway ℬ x hx ψ hi) h3 ha
  rw [RingHom.comp_apply, dehomAway_apply ℬ (hx i) (hψ d a ha)] at e1
  have e2 := awayLift_awayFrac_of_eq_one 𝒜 ht (Φ.comp ψ) (isUnit_of_eq_one' h4) h4 ha
  have e3 := awayLift_awayFrac_of_eq_one ℬ (hx i) Φ (isUnit_of_eq_one' h1) h1 (hψ d a ha)
  exact ((congrArg (awayLift Φ (isUnit_of_eq_one' h1)) e1).trans e3).trans e2.symm

/-- Where a homogeneous element does not vanish at the point of `Φ`. -/
lemma mem_basicOpen_fieldPoint (Φ : A →+* K) {r : A} (hr : r ∈ 𝒜 1) (hu : IsUnit (Φ r)) (h1 : Φ r = 1)
    {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) (hd : 0 < d) :
    fieldPoint 𝒜 Φ hr hu default ∈ basicOpen 𝒜 a ↔ Φ a ≠ 0 := by
  have h2 : awayLift Φ hu (Away.isLocalizationElem hr ha) = Φ a := by
    have h3 := awayLift_awayFrac_of_eq_one 𝒜 hr Φ hu h1 (a := a ^ 1) (d := d) (by rwa [pow_one])
    refine Eq.trans (congrArg (awayLift Φ hu) ?_) (h3.trans (by rw [pow_one]))
    rfl
  have h4 : fieldPoint 𝒜 Φ hr hu default ∈ basicOpen 𝒜 a ↔
      Spec.map (CommRingCat.ofHom (awayLift Φ hu)) default ∈
        awayι 𝒜 r hr one_pos ⁻¹ᵁ basicOpen 𝒜 a := Iff.rfl
  rw [h4, awayι_preimage_basicOpen 𝒜 hr one_pos ha hd]
  have h5 : Spec.map (CommRingCat.ofHom (awayLift Φ hu)) default ∈
      PrimeSpectrum.basicOpen (Away.isLocalizationElem hr ha) ↔
      ¬ awayLift Φ hu (Away.isLocalizationElem hr ha) ∈
        (show PrimeSpectrum K from (default : Spec (.of K))).asIdeal := by
    rfl
  refine h5.trans ?_
  rw [h2]
  have h6 : (show PrimeSpectrum K from (default : Spec (.of K))).asIdeal = ⊥ := by
    rw [Subsingleton.elim (show PrimeSpectrum K from (default : Spec (.of K))) ⊥]
    rfl
  rw [h6, Ideal.mem_bot]

/-- The image of the point of `Φ` under the map of a graded homomorphism `ψ` is the point of `Φ ∘ ψ`. -/
lemma fieldPoint_map (ψ : 𝒜 →+*ᵍ ℬ)
    (hirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ) (Φ : S →+* K) {r : A}
    (hr : r ∈ 𝒜 1) (hu : IsUnit (Φ (ψ r))) :
    fieldPoint ℬ Φ (ψ.map_mem hr) hu ≫ Proj.map ψ hirr =
      fieldPoint 𝒜 (Φ.comp ψ.toRingHom) hr hu := by
  have h0 : fieldPoint ℬ Φ (ψ.map_mem hr) hu ≫ Proj.map ψ hirr =
      Spec.map (CommRingCat.ofHom (awayLift Φ hu)) ≫
        Spec.map (CommRingCat.ofHom (Away.map ψ r)) ≫ awayι 𝒜 r hr one_pos :=
    congrArg (Spec.map (CommRingCat.ofHom (awayLift Φ hu)) ≫ ·) (awayι_comp_map ψ hirr one_pos r hr)
  rw [h0, ← Spec.map_comp_assoc, fieldPoint]
  congr 3
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  obtain ⟨d, a, ha, rfl⟩ := awayFrac_surjective 𝒜 hr z
  have h1 := awayLift_awayFrac_mul ℬ (ψ.map_mem hr) Φ hu (ψ.map_mem ha)
  have h2 := awayLift_awayFrac_mul 𝒜 hr (Φ.comp ψ.toRingHom) hu ha
  have h3 : awayLift Φ hu (awayFrac ℬ (ψ.map_mem hr) (ψ a) (ψ.map_mem ha)) =
      awayLift (Φ.comp ψ.toRingHom) hu (awayFrac 𝒜 hr a ha) :=
    (hu.pow d).mul_right_cancel (h1.trans h2.symm)
  refine Eq.trans ?_ h3
  exact congrArg (awayLift Φ hu) (awayMap_awayFrac 𝒜 hr ψ ha)

/-- An extension of the field, for the point of `Φ`. -/
lemma SpecMap_fieldPoint {L : Type u} [Field L] (i : K →+* L) (Φ : A →+* K) {r : A} (hr : r ∈ 𝒜 1)
    (hu : IsUnit (Φ r)) : Spec.map (CommRingCat.ofHom i) ≫ fieldPoint 𝒜 Φ hr hu =
      fieldPoint 𝒜 (i.comp Φ) hr (hu.map i) := by
  rw [fieldPoint, ← Spec.map_comp_assoc, fieldPoint]
  congr 3
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  obtain ⟨d, a, ha, rfl⟩ := awayFrac_surjective 𝒜 hr z
  have h1 := congrArg i (awayLift_awayFrac_mul 𝒜 hr Φ hu ha)
  have h2 := awayLift_awayFrac_mul 𝒜 hr (i.comp Φ) (hu.map i) ha
  rw [map_mul, map_pow] at h1
  exact ((hu.map i).pow d).mul_right_cancel (h1.trans h2.symm)

end Points

end AlgebraicGeometry.Proj
