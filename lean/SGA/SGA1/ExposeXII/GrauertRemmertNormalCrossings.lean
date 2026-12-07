/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.RiemannSurfacePunctures
import SGA.Foundations.Topology.FiniteCoveringBaseChange
import SGA.SGA1.ExposeXII.AffineSpaceAnalytic
import SGA.SGA1.ExposeXII.NormalExtensionRestrict

/-!
# SGA 1, XII.5.4: regular spaces and normal crossings

Let `X` be a Hausdorff analytic space over `ℂ`, and let `Y` be a closed analytic subset with dense complement `U`. Assume that every point
of `Y` has a chart in which `X` is an open subset of `ℂⁿ` and `Y` is given by the vanishing of some of the coordinates. Then every finite
étale covering `U'` of `U` extends to a normal finite covering of `X` (`nonempty_normalExtension_of_normalCrossings`).

## Proof

The problem is local, so we look at a small polydisc `Δ` in a chart. There is a retraction of the complement of the coordinate hyperplanes
in `ℂⁿ` to the complement in a closed polydisc: shorten the coordinates that are too long. The inverse image of `U'` by the retraction is a
finite covering of the complement of the hyperplanes in `ℂⁿ`, and it agrees with `U'` in `Δ`. It extends to a normal finite covering of
`ℂⁿ`, because `ℂⁿ` is the analytic space of a scheme (`nonempty_normalExtension_of_scheme`). SGA uses Kummer coverings and their quotients.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section Retraction

variable {n : ℕ} (c : Fin n → ℂ) (R : ℝ)

/-- The retraction of `ℂⁿ` to the closed polydisc with centre `c` and radius `R`: it shortens the coordinates that are too long. -/
def retract (z : Fin n → ℂ) : Fin n → ℂ := fun i ↦ c i + ((R / max R ‖z i - c i‖ : ℝ) : ℂ) * (z i - c i)

variable {R}

lemma continuous_retract (hR : 0 < R) : Continuous (retract c R) := by
  refine continuous_pi fun i ↦ ?_
  have h1 : Continuous fun z : Fin n → ℂ ↦ z i - c i := (continuous_apply i).sub continuous_const
  have h2 : Continuous fun z : Fin n → ℂ ↦ R / max R ‖z i - c i‖ :=
    continuous_const.div (continuous_const.max h1.norm) fun z ↦ (lt_of_lt_of_le hR (le_max_left _ _)).ne'
  exact continuous_const.add ((Complex.continuous_ofReal.comp h2).mul h1)

lemma retract_of_le (hR : 0 < R) {z : Fin n → ℂ} (hz : ∀ i, ‖z i - c i‖ ≤ R) : retract c R z = z := by
  funext i
  rw [retract, max_eq_left (hz i), div_self hR.ne', Complex.ofReal_one, one_mul, add_sub_cancel]

lemma norm_retract_sub_le (hR : 0 < R) (z : Fin n → ℂ) (i : Fin n) : ‖retract c R z i - c i‖ ≤ R := by
  have hm : 0 < max R ‖z i - c i‖ := lt_of_lt_of_le hR (le_max_left _ _)
  rw [retract, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR hm), div_mul_eq_mul_div,
    div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

lemma retract_eq_iff (hR : 0 < R) (z : Fin n → ℂ) (i : Fin n) : retract c R z i = c i ↔ z i = c i := by
  have hm : 0 < max R ‖z i - c i‖ := lt_of_lt_of_le hR (le_max_left _ _)
  have h1 : ((R / max R ‖z i - c i‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hR hm).ne'
  rw [retract, add_eq_left, mul_eq_zero, or_iff_right h1, sub_eq_zero]

end Retraction

section Hyperplanes

open AnalyticGluing

variable {n : ℕ} (c : Fin n → ℂ) (P : Finset (Fin n))

/-- The polynomial `∏ (xᵢ - cᵢ)`, over the indices in `P`. -/
def hyperplaneEqn : AffineSpace.Poly n := ∏ i ∈ P, (MvPolynomial.X i - MvPolynomial.C (c i))

lemma eval_hyperplaneEqn (z : Fin n → ℂ) : MvPolynomial.eval z (hyperplaneEqn c P) = ∏ i ∈ P, (z i - c i) := by
  rw [hyperplaneEqn, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- The complement of the hyperplanes `xᵢ = cᵢ`, for the indices in `P`. -/
def hyperplaneCompl : (AffineSpace.space n).Opens := PrimeSpectrum.basicOpen (hyperplaneEqn c P)

lemma mem_analyticCompl_hyperplaneCompl (z : Fin n → ℂ) :
    (AffineSpace.iso n).hom.base (AffineSpace.point z) ∈ analyticCompl (AffineSpace.space n) (hyperplaneCompl c P) ↔
      ∃ i ∈ P, z i = c i := by
  have h1 := AffineSpace.mem_basicOpen_iff z (hyperplaneEqn c P)
  rw [eval_hyperplaneEqn, Finset.prod_ne_zero_iff] at h1
  refine (not_congr h1).trans ?_
  push Not
  simp only [sub_eq_zero]

/-- The coordinates of a point of the analytic space of affine space. -/
def coords (x : analyticSpace (AffineSpace.space n)) : Fin n → ℂ :=
  ((AffineSpace.iso n).inv.base x : (AffineSpace.model n).zeroSet).1

lemma continuous_coords : Continuous (coords (n := n)) :=
  continuous_subtype_val.comp (AffineSpace.iso n).inv.base.hom.continuous

lemma coords_iso (z : (AffineSpace.model n).zeroSet) : coords ((AffineSpace.iso n).hom.base z) = z.1 :=
  congrArg Subtype.val (base_congr (AffineSpace.iso n).hom_inv_id z)

lemma iso_point_coords (x : analyticSpace (AffineSpace.space n)) :
    (AffineSpace.iso n).hom.base (AffineSpace.point (coords x)) = x :=
  base_congr (AffineSpace.iso n).inv_hom_id x

lemma mem_analyticCompl_iff_coords (x : analyticSpace (AffineSpace.space n)) :
    x ∈ analyticCompl (AffineSpace.space n) (hyperplaneCompl c P) ↔ ∃ i ∈ P, coords x i = c i := by
  rw [← mem_analyticCompl_hyperplaneCompl c P (coords x), iso_point_coords]

/-- The complement of the hyperplanes is dense. -/
lemma interior_analyticCompl_hyperplaneCompl :
    interior (analyticCompl (AffineSpace.space n) (hyperplaneCompl c P)) = ∅ := by
  refine interior_analyticCompl _ _ ((hyperplaneCompl c P).isOpen.dense ?_)
  refine ⟨(toScheme (AffineSpace.space n)).base ((AffineSpace.iso n).hom.base (AffineSpace.point fun i ↦ c i + 1)), ?_⟩
  refine (AffineSpace.mem_basicOpen_iff (fun i ↦ c i + 1) (hyperplaneEqn c P)).mpr ?_
  rw [eval_hyperplaneEqn, Finset.prod_ne_zero_iff]
  intro i _
  rw [add_sub_cancel_left]
  exact one_ne_zero

end Hyperplanes

section Coverings

/-- A morphism whose composite with an open immersion is a local isomorphism is a local isomorphism. -/
lemma isLocalIsomorphism_of_comp {A B C : LocallyRingedSpace.{0}} (q : A ⟶ B) (ω : B ⟶ C) [hω : LocallyRingedSpace.IsOpenImmersion ω]
    (h : IsLocalIsomorphism (q ≫ ω)) : IsLocalIsomorphism q := by
  obtain ⟨h1, h2⟩ := (isLocalIsomorphism_iff _).mp h
  refine (isLocalIsomorphism_iff q).mpr ⟨?_, fun a ↦ ?_⟩
  · have hωl : IsLocalHomeomorph ω.base := hω.base_open.isLocalHomeomorph
    exact IsLocalHomeomorph.of_comp (g := ω.base) h1 hωl q.base.hom.continuous
  · have h3 := h2 a
    have h4 : (q ≫ ω).stalkMap a = ω.stalkMap (q.base a) ≫ q.stalkMap a := stalkMap_comp _ _ _
    rw [h4] at h3
    have h5 : IsIso (ω.stalkMap (q.base a)) := inferInstance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ (ω.stalkMap (q.base a)) (q.stalkMap a) h5 h3

/-- A finite local isomorphism with Hausdorff source is a covering map. -/
lemma isCoveringMap_of_isFiniteMap {A B : LocallyRingedSpace.{0}} [hA : T2Space A.toPresheafedSpace] {p : A ⟶ B} (hp : IsFiniteMap p)
    (hl : IsLocalIsomorphism p) : IsCoveringMap p.base := by
  have hA' : T2Space A.toTopCat := hA
  exact isCoveringMap_iff_isCoveringMapOn_univ.mpr (hp.1.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ ↦ hp.2 x)
    (LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hl).isLocalHomeomorphOn)

/-- The inverse image of a finite étale covering by a continuous map. -/
lemma exists_pullback_covering {N B U' : LocallyRingedSpace.{0}} [hN : T2Space N.toPresheafedSpace] [hU : T2Space U'.toPresheafedSpace]
    (β : C(N.toTopCat, B.toTopCat)) (r₀ : U' ⟶ B) (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) :
    ∃ (T : LocallyRingedSpace.{0}) (r : T ⟶ N) (φ : C(T.toTopCat, U'.toTopCat)), T2Space T.toPresheafedSpace ∧ IsFiniteMap r ∧
      IsLocalIsomorphism r ∧ (∀ t, β (r.base t) = r₀.base (φ t)) ∧
      (∀ t t', r.base t = r.base t' → φ t = φ t' → t = t') ∧ ∀ x u, β x = r₀.base u → ∃ t, r.base t = x ∧ φ t = u := by
  have hcov := (isCoveringMap_of_isFiniteMap hr₀ hl).pullbackFst β.continuous
  let E : Type := Function.Pullback β r₀.base
  let p : C(E, N.toTopCat) := ⟨Function.Pullback.fst, hcov.continuous⟩
  have hfin : ∀ x, (p ⁻¹' {x}).Finite := fun x ↦ by
    have h1 : Finite (r₀.base ⁻¹' {β x}) := (hr₀.2 (β x)).to_subtype
    have h2 : Finite ((Function.Pullback.fst : Function.Pullback β r₀.base → N.toTopCat) ⁻¹' {x}) :=
      Finite.of_equiv _ (Function.Pullback.fstPreimageEquiv r₀.base β x).symm
    exact Set.toFinite _
  have hloc : IsLocalHomeomorph p := hcov.isLocalHomeomorph
  have hN' : T2Space N.toTopCat := hN
  have hU' : T2Space U'.toTopCat := hU
  have hE : T2Space E := inferInstanceAs (T2Space {q : N.toTopCat × U'.toTopCat // β q.1 = r₀.base q.2})
  refine ⟨ofLocalHomeomorph p, toBaseOfLocalHomeomorph p, ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩, hE,
    isFiniteMap_toBaseOfLocalHomeomorph (hcov.isProperMap_of_finite hfin) hfin, isLocalIsomorphism_toBaseOfLocalHomeomorph hloc,
    fun t ↦ t.2, fun t t' h h' ↦ Subtype.ext (Prod.ext h h'), fun x u h ↦ ⟨⟨(x, u), h⟩, rfl, rfl⟩⟩

/-- Let `T ⟶ N` be the inverse image of `U' ⟶ B` by `β`, where `N` is open in `A` and `B` is open in `X`. Let `X₁` be an open subspace of
`X` and of `A` on which `β` is the identity. Then `T` and `U'` agree over `X₁`. -/
lemma exists_iso_parts {A X N B T U' X₁ : LocallyRingedSpace.{0}} (ωA : N ⟶ A) [hωA : LocallyRingedSpace.IsOpenImmersion ωA]
    (ωX : B ⟶ X) [hωX : LocallyRingedSpace.IsOpenImmersion ωX] (ω₁ : X₁ ⟶ X) [hω₁ : LocallyRingedSpace.IsOpenImmersion ω₁]
    (ω₂ : X₁ ⟶ A) [hω₂ : LocallyRingedSpace.IsOpenImmersion ω₂] (β : C(N.toTopCat, B.toTopCat)) (r₀ : U' ⟶ B) (r : T ⟶ N)
    (φ : C(T.toTopCat, U'.toTopCat)) (hl : IsLocalIsomorphism r₀) (hl' : IsLocalIsomorphism r)
    (hφ : ∀ t, β (r.base t) = r₀.base (φ t)) (hinj : ∀ t t', r.base t = r.base t' → φ t = φ t' → t = t')
    (hsurj : ∀ x u, β x = r₀.base u → ∃ t, r.base t = x ∧ φ t = u)
    (hβ : ∀ x b, ωA.base x = ω₂.base b → ωX.base (β x) = ω₁.base b)
    (hmem : ∀ b, ω₁.base b ∈ Set.range ωX.base → ω₂.base b ∈ Set.range ωA.base) :
    ∃ (T₁ U'₁ : LocallyRingedSpace.{0}) (uT : T₁ ⟶ T) (u : U'₁ ⟶ U') (r₂ : T₁ ⟶ X₁) (r₁ : U'₁ ⟶ X₁) (i : T₁ ≅ U'₁),
      LocallyRingedSpace.IsOpenImmersion uT ∧ LocallyRingedSpace.IsOpenImmersion u ∧ r₂ ≫ ω₂ = uT ≫ r ≫ ωA ∧
      r₁ ≫ ω₁ = u ≫ r₀ ≫ ωX ∧ Set.range uT.base = (r ≫ ωA).base ⁻¹' Set.range ω₂.base ∧
      Set.range u.base = (r₀ ≫ ωX).base ⁻¹' Set.range ω₁.base ∧ i.hom ≫ r₁ = r₂ ∧ IsLocalIsomorphism r₂ := by
  let WT : Opens T := ⟨(r ≫ ωA).base ⁻¹' Set.range ω₂.base, hω₂.base_open.isOpen_range.preimage (r ≫ ωA).base.hom.continuous⟩
  let WU : Opens U' := ⟨(r₀ ≫ ωX).base ⁻¹' Set.range ω₁.base, hω₁.base_open.isOpen_range.preimage (r₀ ≫ ωX).base.hom.continuous⟩
  let uT := T.ofRestrict WT.isOpenEmbedding
  let u := U'.ofRestrict WU.isOpenEmbedding
  have huT : Set.range uT.base = (r ≫ ωA).base ⁻¹' Set.range ω₂.base := TopologicalSpace.Opens.set_range_inclusion' WT
  have hu : Set.range u.base = (r₀ ≫ ωX).base ⁻¹' Set.range ω₁.base := TopologicalSpace.Opens.set_range_inclusion' WU
  have hr₂r : Set.range (uT ≫ r ≫ ωA).base ⊆ Set.range ω₂.base := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  have hr₁r : Set.range (u ≫ r₀ ≫ ωX).base ⊆ Set.range ω₁.base := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let r₂ := LocallyRingedSpace.IsOpenImmersion.lift ω₂ (uT ≫ r ≫ ωA) hr₂r
  let r₁ := LocallyRingedSpace.IsOpenImmersion.lift ω₁ (u ≫ r₀ ≫ ωX) hr₁r
  have hr₂ : r₂ ≫ ω₂ = uT ≫ r ≫ ωA := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₁ : r₁ ≫ ω₁ = u ≫ r₀ ≫ ωX := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₂l : IsLocalIsomorphism r₂ := by
    refine isLocalIsomorphism_of_comp r₂ ω₂ ?_
    rw [hr₂]
    exact (isLocalIsomorphism_of_isOpenImmersion uT).comp (hl'.comp (isLocalIsomorphism_of_isOpenImmersion ωA))
  have hr₁l : IsLocalIsomorphism r₁ := by
    refine isLocalIsomorphism_of_comp r₁ ω₁ ?_
    rw [hr₁]
    exact (isLocalIsomorphism_of_isOpenImmersion u).comp (hl.comp (isLocalIsomorphism_of_isOpenImmersion ωX))
  -- the two sides, in terms of points
  have e₂ (t : T.restrict WT.isOpenEmbedding) : ωA.base (r.base (uT.base t)) = ω₂.base (r₂.base t) := (base_congr hr₂ t).symm
  have e₁ (w : U'.restrict WU.isOpenEmbedding) : ωX.base (r₀.base (u.base w)) = ω₁.base (r₁.base w) := (base_congr hr₁ w).symm
  have e₃ (t : T.restrict WT.isOpenEmbedding) : ωX.base (r₀.base (φ (uT.base t))) = ω₁.base (r₂.base t) := by
    rw [← hφ]
    exact hβ _ _ (e₂ t)
  have hmemU (t : T.restrict WT.isOpenEmbedding) : φ (uT.base t) ∈ WU := ⟨r₂.base t, (e₃ t).symm⟩
  let Φ : T.restrict WT.isOpenEmbedding → U'.restrict WU.isOpenEmbedding := fun t ↦ ⟨φ (uT.base t), hmemU t⟩
  have hΦu (t) : u.base (Φ t) = φ (uT.base t) := rfl
  have hω₁inj : Function.Injective ω₁.base := hω₁.base_open.injective
  have hω₂inj : Function.Injective ω₂.base := hω₂.base_open.injective
  have hωAinj : Function.Injective ωA.base := hωA.base_open.injective
  have hωXinj : Function.Injective ωX.base := hωX.base_open.injective
  have hΦr (t) : r₁.base (Φ t) = r₂.base t := hω₁inj (by rw [← e₁, hΦu, e₃])
  have hΦc : Continuous Φ := Continuous.subtype_mk (φ.continuous.comp uT.base.hom.continuous) _
  have hΦl : IsLocalHomeomorph Φ := by
    refine IsLocalHomeomorph.of_comp (g := r₁.base) ?_ (LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hr₁l) hΦc
    have h1 : ⇑r₁.base ∘ Φ = ⇑r₂.base := funext hΦr
    rw [h1]
    exact LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hr₂l
  have hΦinj : Function.Injective Φ := by
    intro t t' h
    have h1 : φ (uT.base t) = φ (uT.base t') := congrArg u.base h
    have h2 : r₂.base t = r₂.base t' := by rw [← hΦr, ← hΦr, h]
    have h3 : r.base (uT.base t) = r.base (uT.base t') := hωAinj (by rw [e₂, e₂, h2])
    exact Subtype.ext (hinj _ _ h3 h1)
  have hΦsurj : Function.Surjective Φ := by
    intro w
    obtain ⟨x, hx⟩ := hmem (r₁.base w) ⟨r₀.base (u.base w), e₁ w⟩
    have h1 : β x = r₀.base (u.base w) := hωXinj (by rw [hβ _ _ hx, e₁])
    obtain ⟨t, ht, ht'⟩ := hsurj x (u.base w) h1
    have htW : t ∈ WT := by
      refine ⟨r₁.base w, ?_⟩
      rw [base_comp_apply, ht, hx]
    exact ⟨⟨t, htW⟩, Subtype.ext ht'⟩
  have hhomeo : IsHomeomorph Φ := ⟨hΦc, hΦl.isOpenMap, hΦinj, hΦsurj⟩
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hr₂l
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hr₁l
  obtain ⟨i, hi⟩ := exists_iso_of_homeomorph r₂ r₁ (hhomeo.homeomorph Φ) hΦr
  exact ⟨_, _, uT, u, r₂, r₁, i, inferInstance, inferInstance, hr₂, hr₁, huT, hu, hi, hr₂l⟩

end Coverings

section Main

open AnalyticGluing

/-- A point of an open subset of `ℂⁿ`. -/
def openPoint {n : ℕ} {V : Set (Fin n → ℂ)} {hV : IsOpen V} (z : Fin n → ℂ) (hz : z ∈ V) :
    ((AffineSpace.model n).restrictU V hV).zeroSet :=
  ⟨z, LocalModelData.mem_zeroSet_restrictU.mpr ⟨AffineSpace.mem_zeroSet n z, hz⟩⟩

/-- A chart of `X` at `y`: near `y`, the space `X` is an open subset of `ℂⁿ`, and the subset `Y` is the set of points where one of the
coordinates with an index in `P` has the same value as at `y`. (A divisor with normal crossings, if `P` is not empty.) -/
structure NormalCrossingsChart {X : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (Y : Set X) (y : X) where
  n : ℕ
  V : Set (Fin n → ℂ)
  isOpen_V : IsOpen V
  κ : ((AffineSpace.model n).restrictU V isOpen_V).toLocallyRingedSpace ⟶ X
  isOpenImmersion : LocallyRingedSpace.IsOpenImmersion κ
  comp : κ ≫ s = ((AffineSpace.model n).restrictU V isOpen_V).toSpecField
  c : Fin n → ℂ
  mem_V : c ∈ V
  base_c : κ.base (openPoint c mem_V) = y
  P : Finset (Fin n)
  mem_iff : ∀ z (hz : z ∈ V), κ.base (openPoint z hz) ∈ Y ↔ ∃ i ∈ P, z i = c i

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y : Set X}

/-- XII.5.4: **the local extension in a chart with normal crossings.** -/
theorem exists_local_extension_of_chart (hY : IsClosed Y) {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY).isOpenEmbedding) (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) {y : X}
    (K : NormalCrossingsChart s Y y) :
    ∃ (X₁ U'₁ : LocallyRingedSpace.{0}) (ω : X₁ ⟶ X) (u : U'₁ ⟶ U') (r₁ : U'₁ ⟶ X₁) (hY₁ : IsClosed (ω.base ⁻¹' Y)),
      LocallyRingedSpace.IsOpenImmersion ω ∧ LocallyRingedSpace.IsOpenImmersion u ∧ y ∈ Set.range ω.base ∧
        r₁ ≫ ω = u ≫ r₀ ≫ partOverι (𝟙 X) hY ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY).base ⁻¹' Set.range ω.base ∧
        Nonempty (NormalExtension (ω ≫ s) r₁ hY₁) := by
  obtain ⟨n, V, hV, κ, hκ, hκs, c, hcV, hcy, P, hP⟩ := K
  obtain ⟨R, hR, hRV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hcV)
  -- the small polydisc, in `X` and in `ℂⁿ`
  let D := (AffineSpace.model n).restrictU V hV
  let B : Set (Fin n → ℂ) := Metric.ball c R
  have hB : IsOpen B := Metric.isOpen_ball
  let X₁ := (D.restrictU B hB).toLocallyRingedSpace
  let j : X₁ ⟶ D.toLocallyRingedSpace := (LocalModelData.inclusionMap D B hB).toHom
  have hj : LocallyRingedSpace.IsOpenImmersion j := LocalModelData.isOpenImmersion_inclusion D B hB
  let j' : D.toLocallyRingedSpace ⟶ (AffineSpace.model n).toLocallyRingedSpace :=
    (LocalModelData.inclusionMap (AffineSpace.model n) V hV).toHom
  have hj' : LocallyRingedSpace.IsOpenImmersion j' := LocalModelData.isOpenImmersion_inclusion (AffineSpace.model n) V hV
  let A := analyticSpace (AffineSpace.space n)
  let ω₁ : X₁ ⟶ X := j ≫ κ
  let ω₂ : X₁ ⟶ A := j ≫ j' ≫ (AffineSpace.iso n).hom
  have hω₁ : LocallyRingedSpace.IsOpenImmersion ω₁ := inferInstance
  have hω₂ : LocallyRingedSpace.IsOpenImmersion ω₂ := inferInstance
  have hstr : ω₂ ≫ structureMorphism (AffineSpace.space n) = ω₁ ≫ s := by
    have h1 : j' ≫ (AffineSpace.model n).toSpecField = D.toSpecField :=
      (LocalModelData.isKLinear_iff_comp_toSpecField j').mp (LocalModelData.AnalyticMap.isKLinear_toHom _)
    rw [Category.assoc, Category.assoc, AffineSpace.iso_hom_structureMorphism, Category.assoc, hκs]
    exact congrArg (j ≫ ·) h1
  have hcoords (b : X₁) : coords (ω₂.base b) = (b : (D.restrictU B hB).zeroSet).1 := coords_iso _
  have hbB (b : X₁) : (b : (D.restrictU B hB).zeroSet).1 ∈ B := (LocalModelData.mem_zeroSet_restrictU.mp b.2).2
  have hbV (b : X₁) : (b : (D.restrictU B hB).zeroSet).1 ∈ V :=
    (LocalModelData.mem_zeroSet_restrictU.mp (LocalModelData.mem_zeroSet_restrictU.mp b.2).1).2
  have hω₁b (b : X₁) : ω₁.base b = κ.base (openPoint (b : (D.restrictU B hB).zeroSet).1 (hbV b)) := rfl
  -- the complements of `Y` and of the hyperplanes
  let hC := isClosed_analyticCompl (AffineSpace.space n) (hyperplaneCompl c P)
  let ωA := partOverι (𝟙 A) hC
  let ωX := partOverι (𝟙 X) hY
  have hωA : Set.range ωA.base = (analyticCompl (AffineSpace.space n) (hyperplaneCompl c P))ᶜ := range_partOverι hC (𝟙 A)
  have hωX : Set.range ωX.base = Yᶜ := range_partOverι hY (𝟙 X)
  have hset : ω₂.base ⁻¹' analyticCompl (AffineSpace.space n) (hyperplaneCompl c P) = ω₁.base ⁻¹' Y := by
    ext b
    change ω₂.base b ∈ analyticCompl (AffineSpace.space n) (hyperplaneCompl c P) ↔ ω₁.base b ∈ Y
    rw [mem_analyticCompl_iff_coords, hcoords, hω₁b]
    exact (hP _ _).symm
  -- the retraction
  have hretV (z : Fin n → ℂ) : retract c R z ∈ V := by
    refine hRV ?_
    rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
    intro i
    rw [dist_eq_norm]
    exact norm_retract_sub_le c hR z i
  let βfun (x : A.restrict (partOver (𝟙 A) hC).isOpenEmbedding) : X.restrict (partOver (𝟙 X) hY).isOpenEmbedding :=
    ⟨κ.base (openPoint (retract c R (coords (ωA.base x))) (hretV _)), by
      change κ.base _ ∉ Y
      rw [hP]
      rintro ⟨i, hi, hc⟩
      rw [retract_eq_iff c hR] at hc
      have h1 : ωA.base x ∈ Set.range ωA.base := ⟨x, rfl⟩
      rw [hωA] at h1
      exact h1 ((mem_analyticCompl_iff_coords c P _).mpr ⟨i, hi, hc⟩)⟩
  have hβc : Continuous βfun := by
    refine Continuous.subtype_mk (κ.base.hom.continuous.comp ?_) _
    exact Continuous.subtype_mk ((continuous_retract c hR).comp (continuous_coords.comp ωA.base.hom.continuous)) _
  let β : C((A.restrict (partOver (𝟙 A) hC).isOpenEmbedding).toTopCat, (X.restrict (partOver (𝟙 X) hY).isOpenEmbedding).toTopCat) :=
    ⟨βfun, hβc⟩
  have hA2 : T2Space A.toPresheafedSpace := t2Space_analyticSpace
  have hN2 := t2Space_restrict (partOver (𝟙 A) hC)
  -- the covering of the complement of the hyperplanes, and its extension
  obtain ⟨T, r, φ, hT2, hrfin, hrl, hφ, hinj, hsurj⟩ := exists_pullback_covering β r₀ hr₀ hl
  obtain ⟨E⟩ := nonempty_normalExtension_of_scheme (AffineSpace.space n) (hyperplaneCompl c P) r hrfin hrl
  have hβ (x) (b) (h : ωA.base x = ω₂.base b) : ωX.base (β x) = ω₁.base b := by
    rw [hω₁b]
    have h1 : retract c R (coords (ωA.base x)) = (b : (D.restrictU B hB).zeroSet).1 := by
      rw [h, hcoords]
      refine retract_of_le c hR fun i ↦ ?_
      have h2 := hbB b
      rw [Metric.mem_ball, dist_pi_lt_iff hR] at h2
      rw [← dist_eq_norm]
      exact (h2 i).le
    change κ.base (openPoint (retract c R (coords (ωA.base x))) (hretV _)) = _
    congr 1
    exact Subtype.ext h1
  have hmem (b) (h : ω₁.base b ∈ Set.range ωX.base) : ω₂.base b ∈ Set.range ωA.base := by
    rw [hωX] at h
    rw [hωA]
    intro h'
    have h1 : b ∈ ω₂.base ⁻¹' analyticCompl (AffineSpace.space n) (hyperplaneCompl c P) := h'
    rw [hset] at h1
    exact h h1
  obtain ⟨T₁, U'₁, uT, u, r₂, r₁, i, huTo, huo, hr₂, hr₁, huT, hu, hi, hr₂l⟩ :=
    exists_iso_parts ωA ωX ω₁ ω₂ β r₀ r φ hl hrl hφ hinj hsurj hβ hmem
  -- the extension over the polydisc
  have hdense := interior_analyticCompl_hyperplaneCompl c P
  have hEd := E.isFiniteCovering.interior_preimage _ (isAnalyticSubset_analyticCompl _ _) hdense
  have hY₂ : IsClosed (ω₂.base ⁻¹' analyticCompl (AffineSpace.space n) (hyperplaneCompl c P)) := hC.preimage ω₂.base.hom.continuous
  obtain ⟨E₂⟩ := nonempty_normalExtension_restrict E hEd ω₂ uT r₂ hr₂ huT hY₂
    fun Y₁ _ hY₁ ↦ interior_preimage_of_isLocalIsomorphism hr₂l hY₁
  have hY₁ : IsClosed (ω₁.base ⁻¹' Y) := hY.preimage ω₁.base.hom.continuous
  refine ⟨X₁, U'₁, ω₁, u, r₁, hY₁, hω₁, huo, ?_, hr₁, hu, E₂.nonempty_of_iso hstr hset i hi hY₁⟩
  refine ⟨⟨c, LocalModelData.mem_zeroSet_restrictU.mpr ⟨(openPoint (hV := hV) c hcV).2, Metric.mem_ball_self hR⟩⟩, ?_⟩
  exact hcy

/-- A space that is étale over a normal space is normal. -/
lemma IsNormalSpace.of_isLocalIsomorphism {A B : LocallyRingedSpace.{0}} (h : IsNormalSpace B) {p : A ⟶ B}
    (hp : IsLocalIsomorphism p) : IsNormalSpace A := fun a ↦ by
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hp
  let e : B.presheaf.stalk (p.base a) ≃+* A.presheaf.stalk a := (asIso (p.stalkMap a)).commRingCatIsoToRingEquiv
  obtain ⟨h1, h2⟩ := h (p.base a)
  exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

/-- **XII.5.4 for regular spaces and normal crossings.** Let `X` be a normal Hausdorff analytic space over `ℂ` and `Y` a closed analytic
subset with dense complement. Assume that every point of `Y` has a chart in which `X` is an open subset of `ℂⁿ` and `Y` is given by the vanishing
of some of the coordinates. Then every finite étale covering of `X ∖ Y` extends to a normal finite covering of `X`.

SGA proves this as a step of XII.5.4, with Kummer coverings. -/
theorem nonempty_normalExtension_of_normalCrossings [T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s)
    (hn : IsNormalSpace X) (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ) (hK : ∀ y ∈ Y, Nonempty (NormalCrossingsChart s Y y))
    {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding)
    (hr₀ : IsFiniteMap r₀) (hl : IsLocalIsomorphism r₀) :
    Nonempty (NormalExtension s (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) := by
  have hrl : IsLocalIsomorphism (r₀ ≫ partOverι (𝟙 X) hY.isClosed) := hl.comp (isLocalIsomorphism_of_isOpenImmersion _)
  refine nonempty_normalExtension_of_local hX hY hdense r₀ (hX.of_isLocalIsomorphism hrl) (hn.of_isLocalIsomorphism hrl)
    ⟨hr₀, fun Y₁ _ hY₁ ↦ interior_preimage_of_isLocalIsomorphism hl hY₁⟩ fun y hy ↦ ?_
  obtain ⟨K⟩ := hK y hy
  exact exists_local_extension_of_chart hY.isClosed r₀ hr₀ hl K

end Main

end SGA.SGA1.ExposeXII
