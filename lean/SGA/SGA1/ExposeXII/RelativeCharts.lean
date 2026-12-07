/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CechLaurentParam
import SGA.Foundations.Cohomology.CechMonomial
import SGA.SGA1.ExposeXII.GAGAProjectiveTwist
import SGA.SGA1.ExposeXII.GAGAProjectiveChart

/-!
# SGA 1, XII.4.2: analytic functions on projective space over a polydisc

Let `X` be a `ℂ`-scheme with charts like those of `ℙ(σ) × 𝔸^τ` (`RelativeCharts`): affine open sets `U_i ≅ 𝔸^{σ - i} × 𝔸^τ`
for `i ∈ σ`, and points `pt(z, y)` of `X^an` for `z ∈ (ℂ*)^σ`, `y ∈ ℂ^τ`, with coordinates `(zⱼ / zᵢ, y)` in `U_i`. Let
`B ⊆ ℂ^τ` be open and let `W_B ⊆ X^an` be the set of points with `y ∈ B`. We prove:

* an analytic function on an open subset of `φ⁻¹(U_i) ∩ W_B` is determined by its values at the points `pt(z, y)`
  (`RelativeCharts.ev_injective`);
* the analytic functions on `φ⁻¹(⋂_{i ∈ I} U_i) ∩ W_B` are the holomorphic functions on
  `{z | zᵢ ≠ 0 for i ∈ I} × B`, homogeneous of degree `0` in `z` (`RelativeCharts.range_ev`).
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing

open AffineAnalytification LocallyRingedSpace.Modules

attribute [local instance] SchemePoints.sectionsAlgebra AnalyticGluing.finitePresentation_sections

/-- The charts of `ℙ(σ) × 𝔸^τ`, for `σ = {0, …, r}`: affine open sets `U_i` with coordinates `(xⱼ / xᵢ)_{j ≠ i}` and
`y ∈ ℂ^τ`, and the points with nonzero homogeneous coordinates. -/
structure RelativeCharts (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
    [IsSeparated (X ↘ Spec (.of ℂ))] (r : ℕ) (τ : Type) [Fintype τ] where
  /-- the affine open sets -/
  U : Fin (r + 1) → X.affineOpens
  /-- the coordinates -/
  E : ∀ i, MvPolynomial ({j // j ≠ i} ⊕ τ) ℂ ≃ₐ[ℂ] Γ(X, (U i : X.Opens))
  /-- the points with nonzero homogeneous coordinates -/
  pt : coordTorus (Fin (r + 1)) → (τ → ℂ) → analyticSpace X
  chart_pt : ∀ i z y, (affineChart (U i) (E i)).base (Sum.elim (fun j ↦ z.1 j.1 / z.1 i) y) = pt z y
  basicOpen_eq : ∀ i k, X.basicOpen (E i (MvPolynomial.X (Sum.inl k))) = (U i : X.Opens) ⊓ U k.1

namespace RelativeCharts

lemma mem_cechOpen_iff {T : TopCat.{0}} {ι : Type*} (U : ι → Opens T) {m : ℕ} (x : Fin (m + 1) → ι) (t : T) :
    t ∈ TopCat.Presheaf.cechOpen U x ↔ ∀ a, t ∈ U (x a) := by
  rw [TopCat.Presheaf.cechOpen, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] {r : ℕ} {τ : Type} [Fintype τ] (C : RelativeCharts X r τ)

/-- The open subset `φ⁻¹(U_i)` of `X^an`. -/
abbrev UAn (i : Fin (r + 1)) : Opens (analyticSpace X) :=
  (Opens.map (toScheme X).base).obj (C.U i : X.Opens)

/-- The chart of `φ⁻¹(U_i)`. -/
abbrev chart (i : Fin (r + 1)) : modelSpace ℂ ({j // j ≠ i} ⊕ τ → ℂ) ⟶ analyticSpace X :=
  affineChart (C.U i) (C.E i)

/-- The coordinates of the point `pt(z, y)` in `U_i`. -/
def coords (i : Fin (r + 1)) (z : Fin (r + 1) → ℂ) (y : τ → ℂ) : {j // j ≠ i} ⊕ τ → ℂ :=
  Sum.elim (fun j ↦ z j.1 / z i) y

lemma chart_coords (i : Fin (r + 1)) (z : coordTorus (Fin (r + 1))) (y : τ → ℂ) :
    (C.chart i).base (coords i z.1 y) = C.pt z y :=
  C.chart_pt i z y

lemma chart_mem_UAn_iff (i : Fin (r + 1)) (w : {j // j ≠ i} ⊕ τ → ℂ) (k : {j // j ≠ i}) :
    (C.chart i).base w ∈ C.UAn k.1 ↔ w (Sum.inl k) ≠ 0 := by
  have hi : (toScheme X).base ((C.chart i).base w) ∈ (C.U i : X.Opens) :=
    toScheme_affineChart_base_mem (C.U i) (C.E i) w
  have e : (toScheme X).base ((C.chart i).base w) ∈ (C.U k.1 : X.Opens) ↔
      (toScheme X).base ((C.chart i).base w) ∈ X.basicOpen (C.E i (MvPolynomial.X (Sum.inl k))) := by
    rw [C.basicOpen_eq i k]
    exact ⟨fun h ↦ ⟨hi, h⟩, fun h ↦ h.2⟩
  refine e.trans ?_
  rw [toScheme_affineChart_base_mem_basicOpen_iff, AlgEquiv.symm_apply_apply, MvPolynomial.eval_X]

lemma chart_mem_UAn (i : Fin (r + 1)) (w : {j // j ≠ i} ⊕ τ → ℂ) : (C.chart i).base w ∈ C.UAn i :=
  toScheme_affineChart_base_mem (C.U i) (C.E i) w

variable (B : Set (τ → ℂ)) (WB : Opens (analyticSpace X))

/-- `W_B` is the set of the points with `y ∈ B`. -/
def IsPreimage : Prop := ∀ i w, (C.chart i).base w ∈ WB ↔ w ∘ Sum.inr ∈ B

/-- The open cover of `W_B` by the sets `φ⁻¹(U_i) ∩ W_B`. -/
abbrev cover (i : Fin (r + 1)) : Opens (analyticSpace X) := C.UAn i ⊓ WB

variable {B WB} (hB : IsOpen B) (hWB : C.IsPreimage B WB)

include hWB in
lemma pt_mem_WB (z : coordTorus (Fin (r + 1))) {y : τ → ℂ} (hy : y ∈ B) : C.pt z y ∈ WB := by
  rw [← C.chart_coords 0 z y]
  exact (hWB 0 _).mpr hy

lemma pt_mem_UAn (i : Fin (r + 1)) (z : coordTorus (Fin (r + 1))) (y : τ → ℂ) : C.pt z y ∈ C.UAn i := by
  rw [← C.chart_coords i z y]
  exact C.chart_mem_UAn i _

include hWB in
lemma pt_mem_cechOpen {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) (z : coordTorus (Fin (r + 1))) (y : B) :
    C.pt z y.1 ∈ TopCat.Presheaf.cechOpen (C.cover WB) x := by
  rw [mem_cechOpen_iff]
  exact fun a ↦ ⟨C.pt_mem_UAn _ z y.1, C.pt_mem_WB hWB z y.2⟩

include hWB in
lemma chart_mem_cechOpen_iff {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (_hi : i ∈ Finset.univ.image x) (w : {j // j ≠ i} ⊕ τ → ℂ) :
    (C.chart i).base w ∈ TopCat.Presheaf.cechOpen (C.cover WB) x ↔
      (∀ k : {j // j ≠ i}, k.1 ∈ Finset.univ.image x → w (Sum.inl k) ≠ 0) ∧ w ∘ Sum.inr ∈ B := by
  rw [mem_cechOpen_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, (hWB i w).mp (h 0).2⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hk
    have := (h a).1
    rw [ha] at this
    exact (C.chart_mem_UAn_iff i w k).mp this
  · rintro ⟨h, hy⟩ a
    refine ⟨?_, (hWB i w).mpr hy⟩
    by_cases ha : x a = i
    · rw [ha]
      exact C.chart_mem_UAn i w
    · exact (C.chart_mem_UAn_iff i w ⟨x a, ha⟩).mpr (h ⟨x a, ha⟩ (Finset.mem_image_of_mem x (Finset.mem_univ a)))

/-- The values of an analytic function at the points `pt(z, y)`. -/
def ev (V : Opens (analyticSpace X)) (hV : ∀ z (y : B), C.pt z y.1 ∈ V) :
    (analyticSpace X).presheaf.obj (op V) →+* (coordTorus (Fin (r + 1)) → B → ℂ) :=
  RingHom.pi fun z ↦ RingHom.pi fun y ↦ valueHom _ (C.pt z y.1) (hV z y)

lemma ev_apply (V : Opens (analyticSpace X)) (hV : ∀ z (y : B), C.pt z y.1 ∈ V)
    (s : (analyticSpace X).presheaf.obj (op V)) (z) (y : B) : C.ev V hV s z y = value s (C.pt z y.1) (hV z y) :=
  rfl

lemma ev_map (V V' : Opens (analyticSpace X)) (hV : ∀ z (y : B), C.pt z y.1 ∈ V) (h : V' ≤ V)
    (hV' : ∀ z (y : B), C.pt z y.1 ∈ V') (s : (analyticSpace X).presheaf.obj (op V)) :
    C.ev V' hV' ((analyticSpace X).presheaf.map (homOfLE h).op s) = C.ev V hV s :=
  funext fun z ↦ funext fun y ↦ value_res _ s (C.pt z y.1) (hV' z y)

/-- The value at `pt(z, y)`, read in a chart. -/
lemma ev_eq_chart (i : Fin (r + 1)) (V : Opens (analyticSpace X)) (hV : ∀ z (y : B), C.pt z y.1 ∈ V)
    (s : (analyticSpace X).presheaf.obj (op V)) (z) (y : B) (w : {j // j ≠ i} ⊕ τ → ℂ)
    (hw : (affineChart (C.U i) (C.E i)).base w ∈ V) (e : w = coords i z.1 y.1) :
    ((affineChart (C.U i) (C.E i)).c.app (op V) s).1 ⟨w, hw⟩ = C.ev V hV s z y := by
  rw [affineChart_c_app_apply, ev_apply]
  subst e
  exact value_eq_of_eq s (C.chart_coords i z y.1) hw (hV z y)

/-- The chart identifies the analytic functions on `V ⊆ φ⁻¹(U_i)` with holomorphic functions. -/
lemma bijective_chart_c_app (i : Fin (r + 1)) (V : Opens (analyticSpace X)) (hV : V ≤ C.UAn i) :
    Function.Bijective ((C.chart i).c.app (op V)) := by
  have hfun : (isOpenEmbedding_affineChart_base (C.U i) (C.E i)).functor.obj
      ((Opens.map (C.chart i).base).obj V) = V := by
    refine Opens.ext (Set.image_preimage_eq_of_subset fun x hx ↦ ?_)
    obtain ⟨w, rfl⟩ := exists_affineChart_base_eq (C.U i) (C.E i) x (hV hx)
    exact ⟨w, rfl⟩
  have : IsIso ((C.chart i).c.app (op V)) :=
    PresheafedSpace.IsOpenImmersion.c_iso' (C.chart i).toHom ((Opens.map (C.chart i).base).obj V) hfun.symm
  exact ConcreteCategory.bijective_of_isIso _

/-- A holomorphic function on an open subset of `ℂ^(κ ⊕ τ)` is zero if it vanishes at the points whose coordinates in `κ`
are all nonzero. -/
lemma eq_zero_of_forall_inl_ne_zero {κ : Type} [Fintype κ] {W : Opens (TopCat.of (κ ⊕ τ → ℂ))}
    (g : analyticSections ℂ W) (hg : ∀ w : W, (∀ k, (w : κ ⊕ τ → ℂ) (Sum.inl k) ≠ 0) → g.1 w = 0) : g = 0 :=
  ProjectiveChart.eq_zero_of_forall_ne_zero g fun w hw ↦ hg w fun k ↦ hw (Sum.inl k)

/-- The point of `ℂ^σ` with coordinate `1` at `i` and the given other coordinates. -/
abbrev homog (i : Fin (r + 1)) (w : {j // j ≠ i} ⊕ τ → ℂ) : Fin (r + 1) → ℂ :=
  ProjectiveChart.insertOne i (w ∘ Sum.inl)

omit [Fintype τ] in
lemma coords_homog (i : Fin (r + 1)) (w : {j // j ≠ i} ⊕ τ → ℂ) : coords i (homog i w) (w ∘ Sum.inr) = w := by
  funext k
  rcases k with k | k
  · have : ¬ (k.1 = i) := k.2
    simp [coords, homog, ProjectiveChart.insertOne, this]
  · rfl

/-- An analytic function on an open subset of `φ⁻¹(U_i)` contained in `W_B` is determined by its values at the points
`pt(z, y)`. -/
theorem ev_injective (hWB : C.IsPreimage B WB) (i : Fin (r + 1)) (V : Opens (analyticSpace X)) (hVU : V ≤ C.UAn i)
    (hVW : V ≤ WB)
    (hV : ∀ z (y : B), C.pt z y.1 ∈ V) : Function.Injective (C.ev V hV) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply (C.bijective_chart_c_app i V hVU).1
  rw [map_zero]
  refine eq_zero_of_forall_inl_ne_zero (τ := τ) _ fun w hw ↦ ?_
  have hz : homog i w.1 ∈ coordTorus (Fin (r + 1)) := ProjectiveChart.insertOne_mem_coordTorus hw
  have hy : w.1 ∘ Sum.inr ∈ B := (hWB i w.1).mp (hVW w.2)
  have h₁ := C.ev_eq_chart i V hV s ⟨_, hz⟩ ⟨_, hy⟩ w.1 w.2 (coords_homog i w.1).symm
  rw [hs] at h₁
  exact h₁

/-- The analytic functions on `φ⁻¹(⋂_{i ∈ I} U_i) ∩ W_B` are the holomorphic functions on
`{z | zᵢ ≠ 0 for i ∈ I} × B`, homogeneous of degree `0` in `z`. -/
theorem range_ev (hWB : C.IsPreimage B WB) {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) :
    Set.range (C.ev (TopCat.Presheaf.cechOpen (C.cover WB) x) (C.pt_mem_cechOpen hWB x)) =
      homogeneousAnalyticParam 0 B (Finset.univ.image x) := by
  set V := TopCat.Presheaf.cechOpen (C.cover WB) x with hVdef
  set I := Finset.univ.image x
  have hi : x 0 ∈ I := Finset.mem_image_of_mem x (Finset.mem_univ 0)
  set i := x 0
  have hVU : V ≤ C.UAn i := (TopCat.Presheaf.cechOpen_le _ x 0).trans inf_le_left
  have hb := C.bijective_chart_c_app i V hVU
  have hmem := C.chart_mem_cechOpen_iff hWB x i hi
  ext h
  constructor
  · rintro ⟨s, rfl⟩
    set g : analyticSections ℂ _ := (C.chart i).c.app (op V) s with hg
    let κ : (Fin (r + 1) ⊕ τ → ℂ) → ({j // j ≠ i} ⊕ τ → ℂ) := fun w ↦ coords i (w ∘ Sum.inl) (w ∘ Sum.inr)
    have hκ {w : Fin (r + 1) ⊕ τ → ℂ} (hw : w ∈ paramCone I B) : (C.chart i).base (κ w) ∈ V :=
      (hmem _).mpr ⟨fun k hk ↦ div_ne_zero (hw.1 k.1 hk) (hw.1 i hi), hw.2⟩
    have hκan {w : Fin (r + 1) ⊕ τ → ℂ} (hw : w ∈ paramCone I B) : AnalyticAt ℂ κ w := by
      refine AnalyticAt.pi fun k ↦ ?_
      rcases k with k | k
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) ⊕ τ ↦ ℂ) (Sum.inl k.1)).analyticAt w).div
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) ⊕ τ ↦ ℂ) (Sum.inl i)).analyticAt w) (hw.1 i hi)
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) ⊕ τ ↦ ℂ) (Sum.inr k)).analyticAt w
    refine ⟨fun w ↦ extendByZero g.1 (κ w), fun w hw ↦ ?_, fun c hc z hz y hy ↦ ?_, fun z y ↦ ?_⟩
    · exact AnalyticAt.comp (g := extendByZero g.1) (g.2 ⟨_, hκ hw⟩) (hκan hw)
    · rw [zpow_zero, one_mul]
      have hκc : κ (Sum.elim (c • z) y) = κ (Sum.elim z y) := by
        funext k
        rcases k with k | k
        · change c * z k.1 / (c * z i) = z k.1 / z i
          exact mul_div_mul_left _ _ hc
        · rfl
      exact congrArg (extendByZero g.1) hκc
    · have hp : (C.chart i).base (coords i z.1 y.1) ∈ V := by
        rw [C.chart_coords]
        exact C.pt_mem_cechOpen hWB x z y
      refine (C.ev_eq_chart i V _ s z y (coords i z.1 y.1) hp rfl).symm.trans ?_
      exact (extendByZero_coe g.1 ⟨coords i z.1 y.1, hp⟩).symm
  · rintro ⟨F, hF, hFd, hFh⟩
    let W : Opens (TopCat.of ({j // j ≠ i} ⊕ τ → ℂ)) := (Opens.map (C.chart i).base).obj V
    have hcone {w : {j // j ≠ i} ⊕ τ → ℂ} (hw : w ∈ W) : homog i w ∈ coordCone I :=
      ProjectiveChart.insertOne_mem_coordCone ((hmem w).mp hw).1
    have hin {w : {j // j ≠ i} ⊕ τ → ℂ} (hw : w ∈ W) :
        (Sum.elim (homog i w) (w ∘ Sum.inr) : Fin (r + 1) ⊕ τ → ℂ) ∈ paramCone I B :=
      sumElim_mem_paramCone (hcone hw) ((hmem w).mp hw).2
    have han (w : {j // j ≠ i} ⊕ τ → ℂ) :
        AnalyticAt ℂ (fun w : {j // j ≠ i} ⊕ τ → ℂ ↦ (Sum.elim (homog i w) (w ∘ Sum.inr) : Fin (r + 1) ⊕ τ → ℂ)) w := by
      refine AnalyticAt.pi fun k ↦ ?_
      rcases k with k | k
      · by_cases hk : k = i
        · simp only [Sum.elim_inl, homog, ProjectiveChart.insertOne, hk, dite_true]
          exact analyticAt_const
        · simp only [Sum.elim_inl, homog, ProjectiveChart.insertOne, hk, dite_false]
          exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : {j // j ≠ i} ⊕ τ ↦ ℂ) (Sum.inl ⟨k, hk⟩)).analyticAt w
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : {j // j ≠ i} ⊕ τ ↦ ℂ) (Sum.inr k)).analyticAt w
    let G : analyticSections ℂ W := ⟨fun w ↦ F (Sum.elim (homog i w.1) (w.1 ∘ Sum.inr)),
      isAnalyticOn_restrict W.2 fun w hw ↦ AnalyticAt.comp (g := F) (hF _ (hin hw)) (han w)⟩
    obtain ⟨s, hs⟩ := hb.2 G
    refine ⟨s, funext fun z ↦ funext fun y ↦ ?_⟩
    have hp : (C.chart i).base (coords i z.1 y.1) ∈ V := by
      rw [C.chart_coords]
      exact C.pt_mem_cechOpen hWB x z y
    refine (C.ev_eq_chart i V _ s z y (coords i z.1 y.1) hp rfl).symm.trans ?_
    change ((C.chart i).c.app (op V) s : analyticSections ℂ W).1 ⟨coords i z.1 y.1, hp⟩ = h z y
    rw [hs]
    change F (Sum.elim (homog i (coords i z.1 y.1)) y.1) = h z y
    have hzz : homog (τ := τ) i (coords i z.1 y.1) = (z.1 i)⁻¹ • z.1 := by
      funext k
      by_cases hk : k = i
      · have hzi : z.1 i ≠ 0 := z.2 i
        rw [hk]
        simp [homog, ProjectiveChart.insertOne, hzi]
      · simp [homog, ProjectiveChart.insertOne, coords, hk, div_eq_inv_mul]
    rw [hzz, hFd _ (inv_ne_zero (z.2 i)) z.1 (coordTorus_subset_coordCone I z.2) y.1 y.2, zpow_zero, one_mul, hFh]

end RelativeCharts

end SGA.SGA1.ExposeXII.AnalyticGluing
