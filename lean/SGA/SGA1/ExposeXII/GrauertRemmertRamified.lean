/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.CodimensionTwoGerms

/-!
# SGA 1, XII.5.5: ramified coverings and codimension two

Let `X` be a normal analytic space over `ℂ` and `Y` a closed analytic subset of codimension at least two. Every normal finite covering of `X ∖ Y` extends to a
normal finite covering of `X`, with no condition on the ramification (`nonempty_normalExtension_of_codimAtLeastTwo`).

## Proof

The problem is local. Near a point of `Y`, the space `X` has a finite map `q` to an open subset of `ℂᵈ`, étale off a hypersurface.

1. There are holomorphic functions `f`, `g` near the image point, without common factor, such that `f ∘ q` and `g ∘ q` vanish on `Y`.
2. Off `q⁻¹(f = g = 0)`, the covering is also a finite covering of an open subset of `ℂᵈ`. Its branch locus lies in a hypersurface `δ₂ = 0`, also near
   the points of `f = g = 0` (`RigidSet.exists_hypersurface_of_thin`).
3. So the covering is étale off the hypersurface `(δ δ₂) ∘ q = 0` of `X`, and the theorem of Grauert and Remmert (XII.5.4) applies.

SGA uses the theorem of Remmert and Stein, and Serre's theorem on the extension of coherent sheaves. This proof does not.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

open FiniteMapSheets

section General

/-- If `r ≫ q` and `q` are étale, so is `r`. -/
lemma IsEtaleAt.of_comp_right {A B C : LocallyRingedSpace.{0}} {r : A ⟶ B} {q : B ⟶ C} {a : A} (h : IsEtaleAt (r ≫ q) a)
    (hq : IsEtaleAt q (r.base a)) : IsEtaleAt r a := by
  obtain ⟨M, haM, hM⟩ := h
  obtain ⟨N, hN, hNi⟩ := hq
  let M' : Opens A := M ⊓ ⟨r.base ⁻¹' (N : Set B), N.2.preimage r.base.hom.continuous⟩
  let ι := A.ofRestrict M'.isOpenEmbedding
  let j := B.ofRestrict N.isOpenEmbedding
  have hrange : Set.range (ι ≫ r).base ⊆ Set.range j.base := by
    have h1 : Set.range j.base = (N : Set B) := TopologicalSpace.Opens.set_range_inclusion' N
    rw [h1]
    rintro _ ⟨x, rfl⟩
    exact x.2.2
  let l := LocallyRingedSpace.IsOpenImmersion.lift j (ι ≫ r) hrange
  have hl : l ≫ j = ι ≫ r := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hM' : LocallyRingedSpace.IsOpenImmersion (ι ≫ r ≫ q) := by
    let ι' := A.ofRestrict M.isOpenEmbedding
    have h1 : Set.range ι.base ⊆ Set.range ι'.base := by
      have h2 : Set.range ι'.base = (M : Set A) := TopologicalSpace.Opens.set_range_inclusion' M
      rw [h2]
      rintro _ ⟨x, rfl⟩
      exact x.2.1
    let m := LocallyRingedSpace.IsOpenImmersion.lift ι' ι h1
    have hm : m ≫ ι' = ι := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    have hmo : LocallyRingedSpace.IsOpenImmersion m := by
      have h3 : LocallyRingedSpace.IsOpenImmersion (m ≫ ι') := by rw [hm]; infer_instance
      exact isOpenImmersion_of_comp m ι'
    have h4 : ι ≫ r ≫ q = m ≫ (ι' ≫ r ≫ q) := by rw [← hm, Category.assoc]
    have h5 : LocallyRingedSpace.IsOpenImmersion (ι' ≫ r ≫ q) := hM
    rw [h4]
    infer_instance
  have hlo : LocallyRingedSpace.IsOpenImmersion l := by
    have h1 : LocallyRingedSpace.IsOpenImmersion (l ≫ j ≫ q) := by
      have h2 : l ≫ j ≫ q = ι ≫ r ≫ q := by rw [← Category.assoc, hl, Category.assoc]
      rw [h2]
      exact hM'
    have h3 : LocallyRingedSpace.IsOpenImmersion (j ≫ q) := hNi
    exact isOpenImmersion_of_comp l (j ≫ q)
  refine ⟨M', ⟨haM, hN⟩, ?_⟩
  change LocallyRingedSpace.IsOpenImmersion (ι ≫ r)
  rw [← hl]
  infer_instance

/-- Injectivity of the maps of local rings, in a square with open immersions. -/
lemma injective_stalkMap_of_square {A₂ A B₂ B : LocallyRingedSpace.{0}} {q₂ : A₂ ⟶ B₂} {q : A ⟶ B} (u : A₂ ⟶ A) (ω : B₂ ⟶ B)
    [LocallyRingedSpace.IsOpenImmersion u] [LocallyRingedSpace.IsOpenImmersion ω] (h : q₂ ≫ ω = u ≫ q) (y : A₂)
    (hq : Function.Injective (q.stalkMap (u.base y)).hom) : Function.Injective (q₂.stalkMap y).hom := by
  have h1 : Function.Injective ((q₂ ≫ ω).stalkMap y).hom := by
    rw [h]
    have h2 : (u ≫ q).stalkMap y = q.stalkMap (u.base y) ≫ u.stalkMap y := stalkMap_comp _ _ _
    have h3 : IsIso (u.stalkMap y) := inferInstance
    rw [h2]
    exact (CategoryTheory.asIso (u.stalkMap y)).commRingCatIsoToRingEquiv.injective.comp hq
  have h2 : (q₂ ≫ ω).stalkMap y = ω.stalkMap (q₂.base y) ≫ q₂.stalkMap y := stalkMap_comp _ _ _
  have h3 : IsIso (ω.stalkMap (q₂.base y)) := inferInstance
  have h4 : Function.Surjective (ω.stalkMap (q₂.base y)).hom :=
    (CategoryTheory.asIso (ω.stalkMap (q₂.base y))).commRingCatIsoToRingEquiv.surjective
  rw [h2] at h1
  have h5 : Function.Injective ((q₂.stalkMap y).hom ∘ (ω.stalkMap (q₂.base y)).hom) := h1
  intro s t hst
  obtain ⟨s', rfl⟩ := h4 s
  obtain ⟨t', rfl⟩ := h4 t
  exact congrArg _ (h5 hst)

/-- A finite map from a normal space whose maps of local rings are injective is a finite covering. -/
lemma isFiniteCovering_of_injective {A B : LocallyRingedSpace.{0}} {r : A ⟶ B} {t : A ⟶ specField ℂ} (hA : IsAnalyticSpaceOver ℂ A t)
    (hn : IsNormalSpace A) (hr : IsFiniteMap r) (hinj : ∀ a, Function.Injective (r.stalkMap a).hom) : IsFiniteCovering r := by
  refine ⟨hr, fun Y hY hint ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  have hred := hn.isReduced a
  obtain ⟨O, haO, k, s, hs⟩ := hY (r.base a)
  obtain ⟨i, hi⟩ : ∃ i, B.presheaf.germ O (r.base a) haO (s i) ≠ 0 := by
    by_contra! hcon
    choose O' hO' haO' hO'0 using fun i ↦ exists_le_forall_germ_eq_zero haO (s i) (hcon i)
    let O'' : Opens B := O ⊓ ⨅ i, O' i
    have h1 : r.base a ∈ O'' := ⟨haO, mem_iInf_opens haO'⟩
    have h2 : r.base a ∈ interior Y := by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [O''.2.mem_nhds h1] with b hb
      rw [hs b hb.1]
      intro i
      rw [hO'0 i b ((iInf_le O' i) hb.2)]
      exact not_isUnit_zero
    rw [hint] at h2
    exact h2
  refine hi (hinj a ?_)
  rw [map_zero, LocallyRingedSpace.stalkMap_germ_apply r O a haO (s i)]
  refine germ_eq_zero_of_eventually_not_isUnit hA (M := (Opens.map r.base).obj O) _ a haO ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp ha] with a' ha' ha'O hu
  rw [← LocallyRingedSpace.stalkMap_germ_apply r O a' ha'O (s i)] at hu
  have h2 : IsLocalHom (r.stalkMap a').hom := inferInstance
  exact (hs (r.base a') ha'O).mp ha' i (isUnit_of_map_unit (r.stalkMap a').hom _ hu)

/-- A subset of codimension at least two has a dense complement. -/
lemma HasCodimAtLeastTwo.dense {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} (hX : IsAnalyticSpaceOver ℂ X s) (hn : IsNormalSpace X)
    {Y : Set X} (h : HasCodimAtLeastTwo Y) : Dense Yᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hdom := (hn y).1
  have h1 : vanishingIdeal Y y = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨U, hyU, s, rfl, hs⟩
    rw [Ideal.mem_bot]
    refine germ_eq_zero_of_eventually_not_isUnit hX s y hyU ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with y' hy' hy'U using hs y' hy'U hy'
  have h2 := h y (interior_subset hy)
  rw [h1] at h2
  have h3 : (⊥ : Ideal (X.presheaf.stalk y)).height = 0 := Ideal.height_bot
  rw [h3] at h2
  exact absurd h2 (by norm_num)

end General

section Germs

variable {d : ℕ} {V : Set (Fin d → ℂ)} {hV : IsOpen V}

/-- A section whose germ is zero has values zero near the point. -/
lemma eventually_sectionFun_eq_zero {W : Opens (openModel V hV).toLocallyRingedSpace} (σ : (openModel V hV).toLocallyRingedSpace.presheaf.obj (op W))
    (z : (openModel V hV).zeroSet) (hz : z ∈ W) (h : (openModel V hV).toLocallyRingedSpace.presheaf.germ W z hz σ = 0) :
    ∀ᶠ x in 𝓝 z.1, sectionFun σ x = 0 := by
  obtain ⟨hf, hf'⟩ := analyticAt_sectionFun σ z hz
  have h1 : (openModel V hV).classOf z (sectionFun σ) hf = 0 := by
    rw [← hf']
    have h2 := stalkIso_germ (D := openModel V hV) W z hz σ
    refine h2.symm.trans ?_
    exact (congrArg ((openModel V hV).stalkIso z) h).trans (map_zero _)
  obtain ⟨b, -, hb⟩ := (openModel V hV).exists_eq_sum_of_classOf_eq_zero hf h1
  filter_upwards [hb] with x hx
  rw [hx]
  exact Finset.sum_eq_zero fun i _ ↦ i.elim0

/-- The converse. -/
lemma germ_eq_zero_of_eventually_sectionFun {W : Opens (openModel V hV).toLocallyRingedSpace}
    (σ : (openModel V hV).toLocallyRingedSpace.presheaf.obj (op W)) (z : (openModel V hV).zeroSet) (hz : z ∈ W)
    (h : ∀ᶠ x in 𝓝 z.1, sectionFun σ x = 0) : (openModel V hV).toLocallyRingedSpace.presheaf.germ W z hz σ = 0 := by
  obtain ⟨hf, hf'⟩ := analyticAt_sectionFun σ z hz
  refine ((openModel V hV).stalkIso z).injective ?_
  have h2 := stalkIso_germ (D := openModel V hV) W z hz σ
  refine h2.trans (hf'.trans (Eq.trans ?_ (map_zero _).symm))
  rw [← (openModel V hV).classOf_zero z]
  exact (openModel V hV).classOf_congr hf h

/-- A map to an open subset of `ℂᵈ` that is étale on a dense set has injective maps of local rings. -/
lemma injective_stalkMap_of_etale {X₀ : LocallyRingedSpace.{0}} {q : X₀ ⟶ (openModel V hV).toLocallyRingedSpace} {S : Set X₀}
    (hS : interior S = ∅) (het : ∀ x, x ∉ S → IsEtaleAt q x) (x : X₀) : Function.Injective (q.stalkMap x).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨W, hxW, σ, rfl⟩ := (openModel V hV).toLocallyRingedSpace.presheaf.exists_germ_eq t
  have ht' : X₀.presheaf.germ ((Opens.map q.base).obj W) x hxW (q.c.app (op W) σ) = 0 := by
    rw [← LocallyRingedSpace.stalkMap_germ_apply q W x hxW σ]
    exact ht
  obtain ⟨O, hOW, hxO, hO⟩ := exists_le_forall_germ_eq_zero (W := (Opens.map q.base).obj W) hxW _ ht'
  let z : (openModel V hV).zeroSet := q.base x
  -- a ball on which the function is analytic
  obtain ⟨R, hR, hRW⟩ : ∃ R > 0, ∀ z' : (openModel V hV).zeroSet, z'.1 ∈ Metric.ball z.1 R → z' ∈ W := by
    have h1 : ∀ᶠ z' in 𝓝 z, z' ∈ W := W.2.mem_nhds hxW
    rw [(isOpenEmbedding_val_openModel (hΩ := hV)).isInducing.nhds_eq_comap, eventually_comap] at h1
    obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp h1
    exact ⟨R, hR, fun z' hz' ↦ hRs hz' z' rfl⟩
  obtain ⟨R', hR', hR'V⟩ := Metric.isOpen_iff.mp hV z.1 z.2.1.2
  let R₀ := min R R'
  have hR₀ : 0 < R₀ := lt_min hR hR'
  have han : AnalyticOnNhd ℂ (sectionFun σ) (Metric.ball z.1 R₀) := fun w hw ↦ by
    have hwV : w ∈ V := hR'V (Metric.ball_subset_ball (min_le_right _ _) hw)
    let w' : (openModel V hV).zeroSet := ⟨w, ⟨⟨trivial, hwV⟩, fun i ↦ i.elim0⟩⟩
    exact (analyticAt_sectionFun σ w' (hRW w' (Metric.ball_subset_ball (min_le_left _ _) hw))).choose
  -- an étale point near `x`
  have hnear : ∀ᶠ x' in 𝓝 x, x' ∈ O ∧ (q.base x' : (openModel V hV).zeroSet).1 ∈ Metric.ball z.1 R₀ := by
    refine (show ∀ᶠ x' in 𝓝 x, x' ∈ O from O.2.mem_nhds hxO).and ?_
    have h1 : Continuous fun x' : X₀ ↦ (q.base x' : (openModel V hV).zeroSet).1 := continuous_subtype_val.comp q.base.hom.continuous
    exact h1.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
  obtain ⟨x', hx'S, hx'O, hx'R⟩ : ∃ x', x' ∉ S ∧ x' ∈ O ∧ (q.base x' : (openModel V hV).zeroSet).1 ∈ Metric.ball z.1 R₀ := by
    by_contra! hcon
    have h1 : x ∈ interior S := by
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hnear] with x' hx'
      by_contra hx'S
      exact hcon x' hx'S hx'.1 hx'.2
    rw [hS] at h1
    exact h1
  have hiso : IsIso (q.stalkMap x') := by
    obtain ⟨N, hN, hNo⟩ := het x' hx'S
    let j := X₀.ofRestrict N.isOpenEmbedding
    let xN : X₀.restrict N.isOpenEmbedding := ⟨x', hN⟩
    have h1 : IsIso ((j ≫ q).stalkMap xN) := inferInstance
    have h2 : (j ≫ q).stalkMap xN = q.stalkMap (j.base xN) ≫ j.stalkMap xN := stalkMap_comp _ _ _
    rw [h2] at h1
    have h3 : IsIso (j.stalkMap xN) := inferInstance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.stalkMap (j.base xN)) (j.stalkMap xN) h3 h1
  have h1 : (openModel V hV).toLocallyRingedSpace.presheaf.germ W (q.base x') (hOW hx'O) σ = 0 := by
    have h2 : Function.Injective (q.stalkMap x').hom := (CategoryTheory.asIso (q.stalkMap x')).commRingCatIsoToRingEquiv.injective
    refine h2 ?_
    rw [map_zero, LocallyRingedSpace.stalkMap_germ_apply q W x' (hOW hx'O) σ]
    exact hO x' hx'O
  have h2 := eventually_sectionFun_eq_zero σ (q.base x') (hOW hx'O) h1
  have h3 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hx'R h2
  exact germ_eq_zero_of_eventually_sectionFun σ z hxW (by filter_upwards [Metric.ball_mem_nhds z.1 hR₀] with w hw using h3 hw)

/-- A holomorphic function whose germ vanishes on `Y`, at all points of a fibre of a finite map, vanishes on `Y` near the fibre. -/
lemma eventually_eq_zero_of_mem_vanishingIdeal {X₀ : LocallyRingedSpace.{0}} {q : X₀ ⟶ (openModel V hV).toLocallyRingedSpace} (hq : IsFiniteMap q)
    {Y : Set X₀} (x₀ : (openModel V hV).zeroSet) {h : (Fin d → ℂ) → ℂ} (hh : AnalyticAt ℂ h x₀.1)
    (hY : ∀ x : q.base ⁻¹' {x₀}, LocallyRingedSpace.fiberHom q x₀ (((openModel V hV).stalkIso x₀).symm ((openModel V hV).classOf x₀ h hh)) x ∈
      vanishingIdeal Y x.1) : ∀ᶠ v in 𝓝 x₀.1, ∀ x, (q.base x : (openModel V hV).zeroSet).1 = v → x ∈ Y → h v = 0 := by
  obtain ⟨W, hx₀W, σ, hσ⟩ := (openModel V hV).toLocallyRingedSpace.presheaf.exists_germ_eq
    (((openModel V hV).stalkIso x₀).symm ((openModel V hV).classOf x₀ h hh))
  -- the function of the section
  have hσh : ∀ᶠ v in 𝓝 x₀.1, sectionFun σ v = h v := by
    obtain ⟨hf, hf'⟩ := analyticAt_sectionFun σ x₀ hx₀W
    have h1 : (openModel V hV).classOf x₀ (sectionFun σ) hf = (openModel V hV).classOf x₀ h hh := by
      rw [← hf']
      refine (stalkIso_germ (D := openModel V hV) W x₀ hx₀W σ).symm.trans ?_
      exact (congrArg ((openModel V hV).stalkIso x₀) hσ).trans (RingEquiv.apply_symm_apply _ _)
    have h2 := (openModel V hV).classOf_add (hf.sub hh) hh
    have h3 : (openModel V hV).classOf x₀ (fun w ↦ sectionFun σ w - h w + h w) ((hf.sub hh).add hh) =
        (openModel V hV).classOf x₀ (sectionFun σ) hf := (openModel V hV).classOf_congr _ (Eventually.of_forall fun w ↦ sub_add_cancel _ _)
    have h4 : (openModel V hV).classOf x₀ (fun w ↦ sectionFun σ w - h w) (hf.sub hh) = 0 :=
      right_eq_add.mp (h1.symm.trans (h3.symm.trans h2))
    obtain ⟨b, -, hb⟩ := (openModel V hV).exists_eq_sum_of_classOf_eq_zero _ h4
    filter_upwards [hb] with w hw
    have h5 : sectionFun σ w - h w = 0 := hw.trans (Finset.sum_eq_zero fun i _ ↦ i.elim0)
    exact sub_eq_zero.mp h5
  have key := eventually_forall_fibre hq x₀ (P := fun x ↦ x ∈ Y → sectionFun σ (q.base x : (openModel V hV).zeroSet).1 = 0) fun x hx ↦ by
    have hxW : q.base x ∈ W := hx ▸ hx₀W
    have h1 : LocallyRingedSpace.fiberHom q x₀ (((openModel V hV).stalkIso x₀).symm ((openModel V hV).classOf x₀ h hh)) ⟨x, hx⟩ =
        X₀.presheaf.germ ((Opens.map q.base).obj W) x hxW (q.c.app (op W) σ) := by
      rw [← hσ]
      exact congrFun (fiberHom_germ q hx₀W σ) ⟨x, hx⟩
    obtain ⟨U, hxU, s, hs, hsY⟩ := hY ⟨x, hx⟩
    rw [h1] at hs
    obtain ⟨O, hxO, i, i', e⟩ := X₀.presheaf.germ_eq x hxU hxW s (q.c.app (op W) σ) hs
    filter_upwards [O.2.mem_nhds hxO] with x' hx'O hx'Y
    have hx'W : q.base x' ∈ W := i'.le hx'O
    have h2 : X₀.presheaf.germ U x' (i.le hx'O) s = X₀.presheaf.germ ((Opens.map q.base).obj W) x' hx'W (q.c.app (op W) σ) := by
      have h3 := congrArg (X₀.presheaf.germ O x' hx'O) e
      rw [X₀.presheaf.germ_res_apply, X₀.presheaf.germ_res_apply] at h3
      exact h3
    have h4 : ¬ IsUnit ((openModel V hV).toLocallyRingedSpace.presheaf.germ W (q.base x') hx'W σ) := by
      intro hu
      have h5 := hu.map (q.stalkMap x').hom
      rw [LocallyRingedSpace.stalkMap_germ_apply q W x' hx'W σ, ← h2] at h5
      exact hsY x' (i.le hx'O) hx'Y h5
    rw [isUnit_germ_iff_value, not_not] at h4
    rw [sectionFun_apply σ (q.base x') hx'W]
    exact h4
  filter_upwards [key, hσh] with v hv hv' x hx hxY
  rw [← hv', ← hx]
  exact hv x hx hxY

end Germs

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y : Set X}

/-- The part of a finite map `U' → X ∖ Y` over an open part of `X`. -/
lemma exists_part_over_finite {X₁ U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace] (hY : IsClosed Y)
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY).isOpenEmbedding) (hr₀ : IsFiniteMap r₀) (ω : X₁ ⟶ X)
    [hω : LocallyRingedSpace.IsOpenImmersion ω] (hY₁ : IsClosed (ω.base ⁻¹' Y)) :
    ∃ (U₁ : LocallyRingedSpace.{0}) (u : U₁ ⟶ U') (r₁ : U₁ ⟶ X₁.restrict (partOver (𝟙 X₁) hY₁).isOpenEmbedding)
      (μ : X₁.restrict (partOver (𝟙 X₁) hY₁).isOpenEmbedding ⟶ X.restrict (partOver (𝟙 X) hY).isOpenEmbedding),
      T2Space U₁.toPresheafedSpace ∧ LocallyRingedSpace.IsOpenImmersion u ∧ LocallyRingedSpace.IsOpenImmersion μ ∧ IsFiniteMap r₁ ∧
        r₁ ≫ μ = u ≫ r₀ ∧ μ ≫ partOverι (𝟙 X) hY = partOverι (𝟙 X₁) hY₁ ≫ ω ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY).base ⁻¹' Set.range ω.base := by
  let ω₀ := partOverι (𝟙 X) hY
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY (𝟙 X)
  let WU : Opens U' := ⟨(r₀ ≫ ω₀).base ⁻¹' Set.range ω.base, hω.base_open.isOpen_range.preimage (r₀ ≫ ω₀).base.hom.continuous⟩
  let U₁ := U'.restrict WU.isOpenEmbedding
  let u : U₁ ⟶ U' := U'.ofRestrict WU.isOpenEmbedding
  have hu : Set.range u.base = (r₀ ≫ ω₀).base ⁻¹' Set.range ω.base := TopologicalSpace.Opens.set_range_inclusion' WU
  let ω₁ := partOverι (𝟙 X₁) hY₁
  have hmr : Set.range (ω₁ ≫ ω).base ⊆ Set.range ω₀.base := by
    rw [hω₀]
    rintro _ ⟨x, rfl⟩
    exact x.2
  let μ := LocallyRingedSpace.IsOpenImmersion.lift ω₀ (ω₁ ≫ ω) hmr
  have hμ : μ ≫ ω₀ = ω₁ ≫ ω := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hμo : LocallyRingedSpace.IsOpenImmersion μ := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hur : Set.range u.base = r₀.base ⁻¹' Set.range μ.base := by
    rw [hu]
    ext z
    constructor
    · rintro ⟨x, hx⟩
      have h1 : ω.base x ∉ Y := by
        have h2 : ω.base x = ω₀.base (r₀.base z) := hx
        rw [h2]
        exact (r₀.base z).2
      refine ⟨⟨x, h1⟩, ?_⟩
      have h3 : ω₀.base (μ.base ⟨x, h1⟩) = ω₀.base (r₀.base z) := (base_congr hμ _).trans hx
      exact Subtype.ext h3
    · rintro ⟨x, hx⟩
      refine ⟨ω₁.base x, ?_⟩
      have h1 : ω.base (ω₁.base x) = ω₀.base (μ.base x) := (base_congr hμ x).symm
      change ω.base (ω₁.base x) = ω₀.base (r₀.base z)
      rw [h1, hx]
  have hr₁r : Set.range (u ≫ r₀).base ⊆ Set.range μ.base := by
    rintro _ ⟨t, rfl⟩
    have h1 : u.base t ∈ Set.range u.base := ⟨t, rfl⟩
    rw [hur] at h1
    exact h1
  let r₁ := LocallyRingedSpace.IsOpenImmersion.lift μ (u ≫ r₀) hr₁r
  have hr₁ : r₁ ≫ μ = u ≫ r₀ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  exact ⟨U₁, u, r₁, μ, t2Space_restrict WU, inferInstance, hμo, isFiniteMap_of_cartesian hr₀ μ u r₁ hr₁ hur, hr₁, hμ, hu⟩

/-- XII.5.5: the local extension, near a point of `Y`. -/
theorem exists_local_extension_of_codimAtLeastTwo [hX2 : T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s) (hn : IsNormalSpace X)
    (hY : IsAnalyticSubset Y) (hcodim : HasCodimAtLeastTwo Y) {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r₀ ≫ partOverι (𝟙 X) hY.isClosed) ≫ s)) (hU'n : IsNormalSpace U') (hr₀ : IsFiniteMap r₀)
    (hinj : ∀ u, Function.Injective (r₀.stalkMap u).hom) (y : X) :
    ∃ (X₁ U'₁ : LocallyRingedSpace.{0}) (ω : X₁ ⟶ X) (u : U'₁ ⟶ U') (r₁ : U'₁ ⟶ X₁) (hY₁ : IsClosed (ω.base ⁻¹' Y)),
      LocallyRingedSpace.IsOpenImmersion ω ∧ LocallyRingedSpace.IsOpenImmersion u ∧ y ∈ Set.range ω.base ∧
        r₁ ≫ ω = u ≫ r₀ ≫ partOverι (𝟙 X) hY.isClosed ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY.isClosed).base ⁻¹' Set.range ω.base ∧
        Nonempty (NormalExtension (ω ≫ s) r₁ hY₁) := by
  classical
  have hdense : Dense Yᶜ := hcodim.dense hX hn
  obtain ⟨X₀, ω, hω, ⟨y₀, hy₀⟩, d, V, hV, q, hqs, hqf, δ, hδ, hδint, hqint, hqet, -⟩ :=
    (localParametrizationStatement X s hX hX2 hn Y hY hdense y).some
  let D := openModel V hV
  let ω₀ := partOverι (𝟙 X) hY.isClosed
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY.isClosed (𝟙 X)
  have hω₀i : Function.Injective ω₀.base := (inferInstance : LocallyRingedSpace.IsOpenImmersion ω₀).base_open.injective
  have hωi : Function.Injective ω.base := hω.base_open.injective
  have hX₀ : IsAnalyticSpaceOver ℂ X₀ (ω ≫ s) := hX.of_isOpenImmersion ω
  have hX₀n : IsNormalSpace X₀ := hn.of_isOpenImmersion ω
  have hX₀2 : T2Space X₀.toPresheafedSpace := T2Space.of_injective_continuous hωi ω.base.hom.continuous
  have hX₀q : IsAnalyticSpaceOver ℂ X₀ (q ≫ D.toSpecField) := by rw [hqs]; exact hX₀
  have hqinj (x : X₀) : Function.Injective (q.stalkMap x).hom := injective_stalkMap_of_etale hqint hqet x
  let Y₀ : Set X₀ := ω.base ⁻¹' Y
  have hY₀c : IsClosed Y₀ := hY.isClosed.preimage ω.base.hom.continuous
  have hcod₀ : HasCodimAtLeastTwo Y₀ := hcodim.preimage ω
  let x₀ : D.zeroSet := q.base y₀
  let v₀ : Fin d → ℂ := x₀.1
  have hv₀V : v₀ ∈ V := x₀.2.1.2
  -- step 1: two functions without common factor
  obtain ⟨f, g, hf, hg, hf0, hfg, hfY, hgY⟩ : ∃ (f g : (Fin d → ℂ) → ℂ) (hf : AnalyticAt ℂ f v₀) (hg : AnalyticAt ℂ g v₀),
      germOf f hf ≠ 0 ∧ (∀ P ∈ (Ideal.span {germOf f hf}).minimalPrimes, germOf g hg ∉ P) ∧
      (∀ᶠ v in 𝓝 v₀, ∀ x, (q.base x : D.zeroSet).1 = v → x ∈ Y₀ → f v = 0) ∧
      ∀ᶠ v in 𝓝 v₀, ∀ x, (q.base x : D.zeroSet).1 = v → x ∈ Y₀ → g v = 0 := by
    have hfin : Finite (q.base ⁻¹' {x₀}) := hqf.2 x₀
    let ψ : GermLift.Germs v₀ →+* D.toLocallyRingedSpace.presheaf.stalk x₀ :=
      (D.stalkIso x₀).symm.toRingHom.comp (Ideal.Quotient.mk (D.ideal x₀ (D.mem_U x₀)))
    have hψ : Function.Surjective ψ := (D.stalkIso x₀).symm.surjective.comp Ideal.Quotient.mk_surjective
    let φ (x : q.base ⁻¹' {x₀}) : GermLift.Germs v₀ →+* X₀.presheaf.stalk x.1 :=
      (Pi.evalRingHom (fun x : q.base ⁻¹' {x₀} ↦ X₀.presheaf.stalk x.1) x).comp ((LocallyRingedSpace.fiberHom q x₀).comp ψ)
    have hφ (x) : (φ x).IsIntegral := by
      have h1 : (LocallyRingedSpace.fiberHom q x₀).Finite := hX₀q.finite_fiberHom x₀ (hqf.2 x₀)
      have h2 : (Pi.evalRingHom (fun x : q.base ⁻¹' {x₀} ↦ X₀.presheaf.stalk x.1) x).Finite :=
        RingHom.Finite.of_surjective _ (Function.surjective_eval x)
      exact (h2.comp (h1.comp (RingHom.Finite.of_surjective ψ hψ))).to_isIntegral
    have hnoeth : IsNoetherianRing (GermLift.Germs v₀) :=
      isNoetherianRing_of_ringEquiv _ (convergentStalkEquiv v₀)
    obtain ⟨f', g', hf', hfI, hgI, hfg⟩ := exists_two_functions φ hφ (fun x ↦ vanishingIdeal Y₀ x.1) fun x ↦ hcod₀.two_le hY₀c x.1
    obtain ⟨f, hf, rfl⟩ := exists_germOf_eq f'
    obtain ⟨g, hg, rfl⟩ := exists_germOf_eq g'
    exact ⟨f, g, hf, hg, hf', hfg, eventually_eq_zero_of_mem_vanishingIdeal hqf x₀ hf hfI,
      eventually_eq_zero_of_mem_vanishingIdeal hqf x₀ hg hgI⟩
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp ((((hV.eventually_mem hv₀V).and (hf.eventually_analyticAt.and hg.eventually_analyticAt)).and
    (hfY.and hgY)))
  let B₁ : Set (Fin d → ℂ) := Metric.ball v₀ R
  let Y₂ : Set (Fin d → ℂ) := {v | f v = 0 ∧ g v = 0}
  have hfa : ∀ v ∈ B₁, AnalyticAt ℂ f v := fun v hv ↦ (hRs hv).1.2.1
  have hga : ∀ v ∈ B₁, AnalyticAt ℂ g v := fun v hv ↦ (hRs hv).1.2.2
  have hB₁V : B₁ ⊆ V := fun v hv ↦ (hRs hv).1.1
  have hY₂ (x : X₀) (hx : (q.base x : D.zeroSet).1 ∈ B₁) (hxY : ω.base x ∈ Y) : (q.base x : D.zeroSet).1 ∈ Y₂ :=
    ⟨(hRs hx).2.1 x rfl hxY, (hRs hx).2.2 x rfl hxY⟩
  let Ω : Set (Fin d → ℂ) := B₁ \ Y₂
  have hΩ : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨hv, hvY⟩
    have h1 : ∀ᶠ v' in 𝓝 v, v' ∉ Y₂ := by
      by_cases hfv : f v = 0
      · have hgv : g v ≠ 0 := fun h ↦ hvY ⟨hfv, h⟩
        filter_upwards [(hga v hv).continuousAt.eventually_ne hgv] with v' hv' h using hv' h.2
      · filter_upwards [(hfa v hv).continuousAt.eventually_ne hfv] with v' hv' h using hv' h.1
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, h1] with v' h2 h3 using ⟨h2, h3⟩
  have hqc : Continuous fun x : X₀ ↦ (q.base x : D.zeroSet).1 := continuous_subtype_val.comp q.base.hom.continuous
  -- step 2: a covering of an open subset of `ℂᵈ`
  let O₄ : Opens X₀ := ⟨(fun x : X₀ ↦ (q.base x : D.zeroSet).1) ⁻¹' Ω, hΩ.preimage hqc⟩
  let X₄ := X₀.restrict O₄.isOpenEmbedding
  let ι₄ : X₄ ⟶ X₀ := X₀.ofRestrict O₄.isOpenEmbedding
  have hι₄ : Set.range ι₄.base = (O₄ : Set X₀) := TopologicalSpace.Opens.set_range_inclusion' O₄
  have hμr : Set.range (ι₄ ≫ ω).base ⊆ Set.range ω₀.base := by
    rw [hω₀]
    rintro _ ⟨x, rfl⟩ hxY
    exact x.2.2 (hY₂ (ι₄.base x) x.2.1 hxY)
  let μ : X₄ ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding := LocallyRingedSpace.IsOpenImmersion.lift ω₀ (ι₄ ≫ ω) hμr
  have hμ : μ ≫ ω₀ = ι₄ ≫ ω := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hμo : LocallyRingedSpace.IsOpenImmersion μ := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hμi : Function.Injective μ.base := hμo.base_open.injective
  let WO : Opens U' := ⟨r₀.base ⁻¹' Set.range μ.base, hμo.base_open.isOpen_range.preimage r₀.base.hom.continuous⟩
  let W := U'.restrict WO.isOpenEmbedding
  let u : W ⟶ U' := U'.ofRestrict WO.isOpenEmbedding
  have hu : Set.range u.base = r₀.base ⁻¹' Set.range μ.base := TopologicalSpace.Opens.set_range_inclusion' WO
  have hW2 : T2Space W.toPresheafedSpace := t2Space_restrict WO
  have hr₄r : Set.range (u ≫ r₀).base ⊆ Set.range μ.base := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let r₄ : W ⟶ X₄ := LocallyRingedSpace.IsOpenImmersion.lift μ (u ≫ r₀) hr₄r
  have hr₄ : r₄ ≫ μ = u ≫ r₀ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₄f : IsFiniteMap r₄ := isFiniteMap_of_cartesian hr₀ μ u r₄ hr₄ hu
  have hΩV : Ω ⊆ V := fun v hv ↦ hB₁V hv.1
  let i : (openModel Ω hΩ).toLocallyRingedSpace ⟶ D.toLocallyRingedSpace := (inclusionLE (AffineSpace.model d) hV hΩ hΩV).toHom
  have hio : LocallyRingedSpace.IsOpenImmersion i := isOpenImmersion_inclusionLE (AffineSpace.model d) hV hΩ hΩV
  have his : i ≫ D.toSpecField = (openModel Ω hΩ).toSpecField :=
    (isKLinear_iff_comp_toSpecField _).mp (inclusionLE (AffineSpace.model d) hV hΩ hΩV).isKLinear_toHom
  have hir (z : D.zeroSet) (hz : z.1 ∈ Ω) : z ∈ Set.range i.base :=
    ⟨(⟨z.1, ⟨⟨trivial, hz⟩, fun k ↦ k.elim0⟩⟩ : (openModel Ω hΩ).zeroSet), rfl⟩
  have hirange : Set.range ι₄.base = q.base ⁻¹' Set.range i.base := by
    rw [hι₄]
    ext x
    constructor
    · exact fun hx ↦ hir _ hx
    · rintro ⟨z, hz⟩
      change (q.base x : D.zeroSet).1 ∈ Ω
      rw [← hz]
      exact (z : (openModel Ω hΩ).zeroSet).2.1.2
  have hq₄r : Set.range (ι₄ ≫ q).base ⊆ Set.range i.base := by
    rintro _ ⟨x, rfl⟩
    exact hir _ x.2
  let q₄ : X₄ ⟶ (openModel Ω hΩ).toLocallyRingedSpace := LocallyRingedSpace.IsOpenImmersion.lift i (ι₄ ≫ q) hq₄r
  have hq₄ : q₄ ≫ i = ι₄ ≫ q := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hq₄f : IsFiniteMap q₄ := isFiniteMap_of_cartesian hqf i ι₄ q₄ hq₄ hirange
  have hq₄v (x : X₄) : (q₄.base x : (openModel Ω hΩ).zeroSet).1 = (q.base (ι₄.base x) : D.zeroSet).1 := congrArg Subtype.val (base_congr hq₄ x)
  let ρ : W ⟶ (openModel Ω hΩ).toLocallyRingedSpace := r₄ ≫ q₄
  have hρf : IsFiniteMap ρ := hr₄f.comp hq₄f
  have hρs : ρ ≫ (openModel Ω hΩ).toSpecField = u ≫ (r₀ ≫ ω₀) ≫ s := by
    have h1 : q₄ ≫ (openModel Ω hΩ).toSpecField = ι₄ ≫ ω ≫ s := by
      rw [← his, ← Category.assoc, hq₄, Category.assoc, hqs]
    have h2 : r₄ ≫ ι₄ ≫ ω ≫ s = u ≫ (r₀ ≫ ω₀) ≫ s := by
      rw [← Category.assoc ι₄ ω s, ← hμ]
      simp only [Category.assoc]
      rw [← Category.assoc r₄ μ, hr₄, Category.assoc]
    rw [← h2, ← h1]
    exact Category.assoc _ _ _
  have hρW : IsAnalyticSpaceOver ℂ W (ρ ≫ (openModel Ω hΩ).toSpecField) := by
    rw [hρs]
    exact hU'.of_isOpenImmersion u
  have hWn : IsNormalSpace W := hU'n.of_isOpenImmersion u
  have hρinj (w : W) : Function.Injective (ρ.stalkMap w).hom := by
    have h1 : ρ.stalkMap w = q₄.stalkMap (r₄.base w) ≫ r₄.stalkMap w := stalkMap_comp _ _ _
    rw [h1]
    exact (injective_stalkMap_of_square u μ hr₄ w (hinj _)).comp (injective_stalkMap_of_square ι₄ i hq₄ (r₄.base w) (hqinj _))
  have H : RigidSet (branchLocus ρ) (B₁ \ Y₂) := rigidSet_branchLocus hρW hρf hWn hρinj
  -- the branch locus lies in a hypersurface
  have hfne : ∃ᶠ v in 𝓝 v₀, f v ≠ 0 := by
    intro h
    exact hf0 ((germOf_eq_zero_iff hf).mpr (h.mono fun v hv ↦ not_not.mp hv))
  obtain ⟨δ₂, hδ₂, hδ₂ne, hδ₂Z⟩ := H.exists_hypersurface_of_thin Metric.isOpen_ball (Metric.mem_ball_self hR) hfa hfne (fun v _ hv ↦ hv.1)
    fun A hA ↦ exists_projection_equation hf hg hfg A hA
  -- step 3: a small ball
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.mem_nhds_iff.mp ((hδ₂.eventually_analyticAt.and hδ₂Z).and (Metric.ball_mem_nhds v₀ hR))
  let B₂ : Set (Fin d → ℂ) := Metric.ball v₀ R₂
  have hB₂B₁ : B₂ ⊆ B₁ := fun v hv ↦ (hR₂s hv).2
  have hB₂V : B₂ ⊆ V := hB₂B₁.trans hB₁V
  let δ₃ : (Fin d → ℂ) → ℂ := fun v ↦ δ v * δ₂ v
  have hδ₃ : ∀ v ∈ B₂, AnalyticAt ℂ δ₃ v := fun v hv ↦ (hδ v (hB₂V hv)).mul (hR₂s hv).1.1
  let i₂ : (openModel B₂ Metric.isOpen_ball).toLocallyRingedSpace ⟶ D.toLocallyRingedSpace :=
    (inclusionLE (AffineSpace.model d) hV Metric.isOpen_ball hB₂V).toHom
  have hi₂o : LocallyRingedSpace.IsOpenImmersion i₂ := isOpenImmersion_inclusionLE (AffineSpace.model d) hV Metric.isOpen_ball hB₂V
  let O₁ : Opens X₀ := ⟨(fun x : X₀ ↦ (q.base x : D.zeroSet).1) ⁻¹' B₂, Metric.isOpen_ball.preimage hqc⟩
  let X₁ := X₀.restrict O₁.isOpenEmbedding
  let ι₁ : X₁ ⟶ X₀ := X₀.ofRestrict O₁.isOpenEmbedding
  have hι₁ : Set.range ι₁.base = (O₁ : Set X₀) := TopologicalSpace.Opens.set_range_inclusion' O₁
  have hi₂r (z : D.zeroSet) (hz : z.1 ∈ B₂) : z ∈ Set.range i₂.base :=
    ⟨(⟨z.1, ⟨⟨trivial, hz⟩, fun k ↦ k.elim0⟩⟩ : (openModel B₂ Metric.isOpen_ball).zeroSet), rfl⟩
  have hi₂range : Set.range ι₁.base = q.base ⁻¹' Set.range i₂.base := by
    rw [hι₁]
    ext x
    constructor
    · exact fun hx ↦ hi₂r _ hx
    · rintro ⟨z, hz⟩
      change (q.base x : D.zeroSet).1 ∈ B₂
      rw [← hz]
      exact (z : (openModel B₂ Metric.isOpen_ball).zeroSet).2.1.2
  have hq₁r : Set.range (ι₁ ≫ q).base ⊆ Set.range i₂.base := by
    rintro _ ⟨x, rfl⟩
    exact hi₂r _ x.2
  let q₁ : X₁ ⟶ (openModel B₂ Metric.isOpen_ball).toLocallyRingedSpace := LocallyRingedSpace.IsOpenImmersion.lift i₂ (ι₁ ≫ q) hq₁r
  have hq₁ : q₁ ≫ i₂ = ι₁ ≫ q := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hq₁v (x : X₁) : (q₁.base x : (openModel B₂ Metric.isOpen_ball).zeroSet).1 = (q.base (ι₁.base x) : D.zeroSet).1 :=
    congrArg Subtype.val (base_congr hq₁ x)
  have hq₁f : IsFiniteMap q₁ := isFiniteMap_of_cartesian hqf i₂ ι₁ q₁ hq₁ hi₂range
  let ω₁ : X₁ ⟶ X := ι₁ ≫ ω
  have hω₁o : LocallyRingedSpace.IsOpenImmersion ω₁ := inferInstance
  have hX₁ : IsAnalyticSpaceOver ℂ X₁ (ω₁ ≫ s) := hX.of_isOpenImmersion ω₁
  have hX₁n : IsNormalSpace X₁ := hn.of_isOpenImmersion ω₁
  have hX₁2 : T2Space X₁.toPresheafedSpace := T2Space.of_injective_continuous hω₁o.base_open.injective ω₁.base.hom.continuous
  have hY₁ : IsAnalyticSubset (X := X₁) (ω₁.base ⁻¹' Y) := isAnalyticSubset_preimage ω₁ hY
  have hdense₁ : Dense (ω₁.base ⁻¹' Y)ᶜ := (hcodim.preimage ω₁).dense hX₁ hX₁n
  have hq₁c : IsFiniteCovering q₁ :=
    isFiniteCovering_of_injective hX₁ hX₁n hq₁f fun x ↦ injective_stalkMap_of_square ι₁ i₂ hq₁ x (hqinj _)
  let S₂ := zeros (d := d) (V := B₂) Metric.isOpen_ball δ₃
  have hS₂ : IsAnalyticSubset S₂ := isAnalyticSubset_zeros Metric.isOpen_ball hδ₃
  have hS₂int : interior S₂ = ∅ := by
    have hδne : ∃ᶠ v in 𝓝 v₀, δ v ≠ 0 := by
      intro h
      have h2 : ∀ᶠ x : D.zeroSet in 𝓝 x₀, δ x.1 = 0 :=
        (continuous_subtype_val.tendsto x₀).eventually (h.mono fun v hv ↦ not_not.mp hv)
      have h3 : x₀ ∈ interior (zeros hV δ) := mem_interior_iff_mem_nhds.mpr h2
      rw [hδint] at h3
      exact h3
    have h1 := frequently_prod_ne_zero (Finset.univ : Finset (Fin 2)) (D := ![δ, δ₂]) (z₁ := v₀) (fun k _ ↦ by
      fin_cases k
      · exact hδ v₀ hv₀V
      · exact hδ₂) (fun k _ ↦ by
      fin_cases k
      · exact hδne
      · exact hδ₂ne)
    obtain ⟨v, hv, hvB⟩ := (h1.and_eventually (Metric.ball_mem_nhds v₀ hR₂)).exists
    have hv3 : δ₃ v ≠ 0 := mul_ne_zero (hv 0 (Finset.mem_univ _)) (hv 1 (Finset.mem_univ _))
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hz' : (z : (openModel B₂ Metric.isOpen_ball).zeroSet).1 ∈ B₂ := (z : (openModel B₂ Metric.isOpen_ball).zeroSet).2.1.2
    have h2 := dense_ne_zero (B := B₂) (convex_ball _ _).isPreconnected hδ₃ ⟨v, hvB, hv3⟩ hz'
    rw [← (isOpenEmbedding_val_openModel (hΩ := Metric.isOpen_ball)).map_nhds_eq (z : (openModel B₂ Metric.isOpen_ball).zeroSet), frequently_map] at h2
    have h3 : ∀ᶠ z' : (openModel B₂ Metric.isOpen_ball).zeroSet in 𝓝 (z : (openModel B₂ Metric.isOpen_ball).zeroSet), δ₃ z'.1 = 0 :=
      mem_interior_iff_mem_nhds.mp hz
    exact h2 (h3.mono fun z' hz' ↦ not_not.mpr hz')
  let S : Set X₁ := q₁.base ⁻¹' S₂
  have hS : IsAnalyticSubset S := isAnalyticSubset_preimage q₁ hS₂
  have hSint : interior S = ∅ := hq₁c.interior_preimage S₂ hS₂ hS₂int
  -- the covering over the small part
  obtain ⟨U₁, u₁, r₁, μ₁, hU₁2, hu₁o, hμ₁o, hr₁f, hr₁, hμ₁, hu₁⟩ := exists_part_over_finite hY.isClosed r₀ hr₀ ω₁ hY₁.isClosed
  have hr₁ω : (r₁ ≫ partOverι (𝟙 X₁) hY₁.isClosed) ≫ ω₁ = u₁ ≫ r₀ ≫ ω₀ := by
    rw [Category.assoc, ← hμ₁, ← Category.assoc, hr₁, Category.assoc]
  have hU₁ : IsAnalyticSpaceOver ℂ U₁ ((r₁ ≫ partOverι (𝟙 X₁) hY₁.isClosed) ≫ ω₁ ≫ s) := by
    have h1 : (r₁ ≫ partOverι (𝟙 X₁) hY₁.isClosed) ≫ ω₁ ≫ s = u₁ ≫ (r₀ ≫ ω₀) ≫ s := by
      rw [← Category.assoc, hr₁ω]
      simp only [Category.assoc]
    rw [h1]
    exact hU'.of_isOpenImmersion u₁
  have hU₁n : IsNormalSpace U₁ := hU'n.of_isOpenImmersion u₁
  have hr₁c : IsFiniteCovering r₁ :=
    isFiniteCovering_of_injective hU₁ hU₁n hr₁f fun t ↦ injective_stalkMap_of_square u₁ μ₁ hr₁ t (hinj _)
  have het (t : U₁) (ht : (r₁ ≫ partOverι (𝟙 X₁) hY₁.isClosed).base t ∉ S) : IsEtaleAt r₁ t := by
    let x : X₁ := (partOverι (𝟙 X₁) hY₁.isClosed).base (r₁.base t)
    let v : Fin d → ℂ := (q.base (ι₁.base x) : D.zeroSet).1
    have hvB : v ∈ B₂ := x.2
    have hv3 : δ₃ v ≠ 0 := by
      intro h
      refine ht ?_
      change δ₃ (q₁.base x : (openModel B₂ Metric.isOpen_ball).zeroSet).1 = 0
      rw [hq₁v]
      exact h
    have hvδ : δ v ≠ 0 := left_ne_zero_of_mul hv3
    have hvδ₂ : δ₂ v ≠ 0 := right_ne_zero_of_mul hv3
    have hvZ : v ∉ branchLocus ρ := fun h ↦ hvδ₂ ((hR₂s hvB).1.2 (Or.inl h))
    have hvΩ : v ∈ Ω := ⟨hB₂B₁ hvB, fun h ↦ hvδ₂ ((hR₂s hvB).1.2 (Or.inr h))⟩
    let x₄ : X₄ := ⟨ι₁.base x, hvΩ⟩
    have hμx : μ.base x₄ = r₀.base (u₁.base t) := by
      refine hω₀i ?_
      have h1 : ω₀.base (μ.base x₄) = ω.base (ι₁.base x) := base_congr hμ x₄
      have h2 : ω₁.base x = ω₀.base (r₀.base (u₁.base t)) := base_congr hr₁ω t
      exact h1.trans h2
    obtain ⟨w, hw⟩ : u₁.base t ∈ Set.range u.base := by
      rw [hu]
      exact ⟨x₄, hμx⟩
    have hwx : r₄.base w = x₄ := by
      refine hμi ?_
      have h1 : μ.base (r₄.base w) = r₀.base (u.base w) := base_congr hr₄ w
      rw [h1, hw, hμx]
    have hρw : (ρ.base w : (openModel Ω hΩ).zeroSet).1 = v := by
      have h1 : (ρ.base w : (openModel Ω hΩ).zeroSet).1 = (q₄.base (r₄.base w) : (openModel Ω hΩ).zeroSet).1 := rfl
      rw [h1, hwx, hq₄v]
      rfl
    have h1 : IsEtaleAt ρ w := by
      by_contra hcon
      exact hvZ ⟨w, hρw, hcon⟩
    have h2 : IsEtaleAt q (ι₁.base x) := hqet (ι₁.base x) hvδ
    have h3 : IsEtaleAt q₄ (r₄.base w) := by
      rw [hwx]
      exact FiniteModel.exists_isOpenImmersion_of_square ι₄ i hq₄ x₄ h2
    have h4 : IsEtaleAt (u ≫ r₀) w := by
      have h5 := (IsEtaleAt.of_comp_right h1 h3).comp_isOpenImmersion μ
      rwa [hr₄] at h5
    have h5 : IsEtaleAt r₀ (u₁.base t) := by
      rw [← hw]
      exact IsEtaleAt.of_comp u r₀ w h4
    exact FiniteModel.exists_isOpenImmersion_of_square u₁ μ₁ hr₁ t h5
  refine ⟨X₁, U₁, ω₁, u₁, r₁ ≫ partOverι (𝟙 X₁) hY₁.isClosed, hY₁.isClosed, hω₁o, hu₁o, ?_, hr₁ω, hu₁, ?_⟩
  · exact ⟨(⟨y₀, Metric.mem_ball_self hR₂⟩ : X₁), hy₀⟩
  · exact grauertRemmertStatement X₁ (ω₁ ≫ s) hX₁ hX₁2 hX₁n _ hY₁ hdense₁ U₁ r₁ hU₁2 hU₁ hU₁n hr₁c S hS hSint het

/-- **XII.5.5, codimension two.** Let `X` be a normal analytic space over `ℂ` and `Y` a closed analytic subset of codimension at least two. Then every normal
finite covering `U'` of `X ∖ Y` extends to a normal finite covering of `X`. There is no condition on the ramification.

* Analytic spaces are Hausdorff, as in SGA.
* Codimension at least two means: for `y ∈ Y`, the ideal of germs at `y` that vanish on `Y` has height at least two (`HasCodimAtLeastTwo`).
* SGA says that `U'` is a finite covering if it is finite, and each irreducible component dominates one of `X ∖ Y` (XII.5.0). Here we ask that the maps of local
  rings are injective. For normal spaces this is the same condition, in a local form. -/
theorem nonempty_normalExtension_of_codimAtLeastTwo [hX2 : T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s) (hn : IsNormalSpace X)
    (hY : IsAnalyticSubset Y) (hcodim : HasCodimAtLeastTwo Y) {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r₀ ≫ partOverι (𝟙 X) hY.isClosed) ≫ s)) (hU'n : IsNormalSpace U') (hr₀ : IsFiniteMap r₀)
    (hinj : ∀ u, Function.Injective (r₀.stalkMap u).hom) :
    Nonempty (NormalExtension s (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) :=
  nonempty_normalExtension_of_local hX hY (hcodim.dense hX hn) r₀ hU' hU'n (isFiniteCovering_of_injective hU' hU'n hr₀ hinj)
    fun y _ ↦ exists_local_extension_of_codimAtLeastTwo hX hn hY hcodim r₀ hU' hU'n hr₀ hinj y

end SGA.SGA1.ExposeXII
