/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.WeierstrassTower
import SGA.SGA1.ExposeXII.SinCovering

/-!
# SGA 1, XII.5.5: the covering `T² = sin(1/z)` does not extend over the origin

Let `X` be the unit disc, `U` the disc without the origin, and `U'` the covering `T² = sin(1/z)` of `U`.

* `not_injective_of_isFiniteMap`: if `X'` is finite over `X`, no morphism `U' ⟶ X'` over `X` is injective.
* `not_grauertRemmert_without_etale`: Grauert and Remmert's theorem XII.5.4 is false without the hypothesis that `U' ⟶ U` is étale off a
  nowhere dense closed analytic subset of `X`.

SGA says that the points where `X' ⟶ X` is not étale form a closed analytic set. This set would contain all the zeros of `sin(1/z)`,
which is absurd. We use functions instead. A function on `X'` near `0` has the form `α + β T` on `U'`, where `α` and `β` are functions on
`U` near `0`. It is bounded, so `4 β² sin(1/z)` is bounded, and it extends over `0`. It is zero at every `z = 1/(n π)`, so it is zero. Hence
the function has the same value at `(z, T)` and `(z, -T)`. But near `0` the functions on `X'` separate the points of a fibre.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

namespace SinCovering

/-- The inclusion of the punctured disc in the disc. -/
def incl : LocalModelData.AnalyticMap puncturedDisc disc := LocalModelData.inclusionMap disc nonzero isOpen_nonzero

/-- The projection `(z, T) ↦ z` to the disc. -/
def total : LocalModelData.AnalyticMap cover disc := incl.comp proj

lemma total_toHom : total.toHom = proj.toHom ≫ incl.toHom := LocalModelData.AnalyticMap.toHom_comp incl proj

/-! ### The values of a section are given by an analytic function -/

/-- On a local model whose set of points is open, the values of a section are given by an analytic function. -/
lemma exists_analyticAt_eq {D : LocalModelData ℂ (Fin 1 → ℂ)} (hD : IsOpen D.zeroSet) {W : Opens (TopCat.of D.zeroSet)}
    (a : D.presheaf.obj (op W)) :
    ∃ B : (Fin 1 → ℂ) → ℂ, ∀ (z : D.zeroSet) (hz : z ∈ W), AnalyticAt ℂ B z ∧ D.evalFiber z (a.1 ⟨z, hz⟩) = B z := by
  classical
  let B : (Fin 1 → ℂ) → ℂ := fun w ↦
    if h : ∃ hw : w ∈ D.zeroSet, (⟨w, hw⟩ : D.zeroSet) ∈ W then D.evalFiber ⟨w, h.1⟩ (a.1 ⟨⟨w, h.1⟩, h.2⟩) else 0
  have hB (z : D.zeroSet) (hz : z ∈ W) : D.evalFiber z (a.1 ⟨z, hz⟩) = B z := by
    have h : ∃ hw : (z : Fin 1 → ℂ) ∈ D.zeroSet, (⟨z, hw⟩ : D.zeroSet) ∈ W := ⟨z.2, hz⟩
    simp only [B]
    rw [dite_eq_left h]
  refine ⟨B, fun z hz ↦ ⟨?_, hB z hz⟩⟩
  obtain ⟨V, hzV, G, hG, hGV⟩ := LocalModelData.exists_classOf_eq a ⟨z, hz⟩
  refine (hG z hzV).congr ?_
  have hopen : IsOpen (Subtype.val '' ((V : Set D.zeroSet) ∩ (W : Set D.zeroSet))) :=
    hD.isOpenEmbedding_subtypeVal.isOpenMap _ (V.isOpen.inter W.isOpen)
  filter_upwards [hopen.mem_nhds ⟨z, ⟨hzV, hz⟩, rfl⟩]
  rintro _ ⟨w, ⟨hwV, hwW⟩, rfl⟩
  rw [← hB w hwW, hGV w hwW hwV, LocalModelData.evalFiber_classOf]

lemma isOpen_disc : IsOpen disc.zeroSet := by
  have : disc.zeroSet = disc.U := Set.ext fun z ↦ mem_disc
  rw [this]
  exact disc.isOpen_U

lemma isOpen_puncturedDisc : IsOpen puncturedDisc.zeroSet := by
  have : puncturedDisc.zeroSet = puncturedDisc.U := Set.ext fun z ↦ mem_puncturedDisc
  rw [this]
  exact puncturedDisc.isOpen_U

/-! ### Sections on the covering -/

/-- A section of the structure sheaf of the covering, over the inverse image of an open subset `W` of the punctured disc, has the form
`α + β T`. -/
lemma exists_eq_add_mul (W : Opens puncturedDisc.toLocallyRingedSpace)
    (s : cover.presheaf.obj (op ((Opens.map proj.toHom.base).obj W))) :
    ∃ α β : (Fin 1 → ℂ) → ℂ, ∀ (y : cover.zeroSet) (hy : proj.pointMap y ∈ W),
      AnalyticAt ℂ β (proj.pointMap y) ∧
        cover.evalFiber y (s.1 ⟨y, hy⟩) =
          α (proj.pointMap y) + β (proj.pointMap y) * (y : Option (Fin 1) → ℂ) none := by
  have hiso := LocalModelData.isIso_weierstrassBasisHom (D := puncturedDisc) (c := coeff) (hc := analyticAt_coeff)
  let φ := puncturedDisc.weierstrassBasisHom coeff analyticAt_coeff
  obtain ⟨a, ha⟩ := Modules.exists_eq_sum_smul_freeBasis W ((inv φ).val.app (op W) s)
  have hs : φ.val.app (op W) ((inv φ).val.app (op W) s) = s :=
    congrArg (fun f : puncturedDisc.weierstrassDirectImage coeff analyticAt_coeff ⟶ _ ↦ f.val.app (op W) s) (IsIso.inv_hom_id φ)
  obtain ⟨α, hα⟩ := exists_analyticAt_eq isOpen_puncturedDisc (W := W) (a 0)
  obtain ⟨β, hβ⟩ := exists_analyticAt_eq isOpen_puncturedDisc (W := W) (a 1)
  refine ⟨α, β, fun y hy ↦ ⟨(hβ _ hy).1, ?_⟩⟩
  have h := LocalModelData.directImageEval_weierstrassBasisHom (D := puncturedDisc) (c := coeff) (hc := analyticAt_coeff) W a y hy
  have h₂ := (congrArg (fun t ↦ LocalModelData.directImageEval (φ.val.app (op W) t) y hy) ha).trans h
  have h' : s.1 ⟨y, hy⟩ = ∑ k : Fin 2, proj.fiberMap y ((a k).1 ⟨_, hy⟩) *
      cover.classOf y (fun x ↦ x none ^ (k : ℕ)) (analyticAt_lastCoordinate_pow _ _) :=
    (congrArg (fun t : (puncturedDisc.weierstrassDirectImage coeff analyticAt_coeff).presheaf.obj (op W) ↦
      LocalModelData.directImageEval t y hy) hs).symm.trans h₂
  rw [h', map_sum, Fin.sum_univ_two, map_mul, map_mul, LocalModelData.AnalyticMap.evalFiber_fiberMap,
    LocalModelData.AnalyticMap.evalFiber_fiberMap, LocalModelData.evalFiber_classOf, LocalModelData.evalFiber_classOf, (hα _ hy).2,
    (hβ _ hy).2]
  simp

/-! ### Sections on a space that is finite over the disc -/

section Finite

variable {X' : LocallyRingedSpace.{0}} {p : X' ⟶ disc.toLocallyRingedSpace} (j : cover.toLocallyRingedSpace ⟶ X')

/-- The value of a germ on `X'` at the image of a point of the covering. -/
def ev (y : cover.zeroSet) : X'.presheaf.stalk (j.base y) →+* ℂ :=
  ((cover.evalFiber y).comp (cover.stalkIso y).toRingHom).comp (j.stalkMap y).hom

lemma ev_germ (W : Opens X') (y : cover.zeroSet) (hy : j.base y ∈ W) (s : X'.presheaf.obj (op W)) :
    ev j y (X'.presheaf.germ W (j.base y) hy s) = cover.evalFiber y ((j.c.app (op W) s).1 ⟨y, hy⟩) := by
  have e : j.stalkMap y (X'.presheaf.germ W (j.base y) hy s) =
      cover.presheaf.germ ((Opens.map j.base).obj W) y hy (j.c.app (op W) s) :=
    LocallyRingedSpace.stalkMap_germ_apply j W y hy s
  change cover.evalFiber y (cover.stalkIso y (j.stalkMap y _)) = _
  rw [e]
  exact congrArg (cover.evalFiber y) (cover.stalkToFiber_germ _ y hy _)

variable {j} (hj : j ≫ p = total.toHom)

include hj in
lemma base_mem_iff_total (W : Opens disc.toLocallyRingedSpace) (y : cover.zeroSet) :
    j.base y ∈ (Opens.map p.base).obj W ↔ total.pointMap y ∈ W := by
  have e : p.base (j.base y) = total.pointMap y :=
    congrArg (fun f : cover.toLocallyRingedSpace ⟶ disc.toLocallyRingedSpace ↦ f.base y) hj
  change p.base (j.base y) ∈ W ↔ _
  rw [e]

include hj in
/-- A function on the disc, pulled back to `X'`. -/
lemma ev_app (W : Opens disc.toLocallyRingedSpace) (a : disc.presheaf.obj (op W)) (y : cover.zeroSet)
    (hy : j.base y ∈ (Opens.map p.base).obj W) (hy' : total.pointMap y ∈ W) :
    ev j y (X'.presheaf.germ ((Opens.map p.base).obj W) (j.base y) hy (p.c.app (op W) a)) =
      disc.evalFiber (total.pointMap y) (a.1 ⟨_, hy'⟩) := by
  rw [ev_germ]
  have aux (f : cover.toLocallyRingedSpace ⟶ disc.toLocallyRingedSpace) (e : f = total.toHom) (h : f.base y ∈ W) :
      cover.evalFiber y ((f.c.app (op W) a).1 ⟨y, h⟩) = disc.evalFiber (total.pointMap y) (a.1 ⟨_, hy'⟩) := by
    subst e
    exact total.evalFiber_fiberMap y _
  exact aux (j ≫ p) hj hy

include hj in
/-- The values of a section of `𝒪_{X'}` at the points of the covering have the form `α + β T`. -/
lemma exists_ev_eq_add_mul (W : Opens disc.toLocallyRingedSpace) (s : X'.presheaf.obj (op ((Opens.map p.base).obj W))) :
    ∃ α β : (Fin 1 → ℂ) → ℂ, ∀ (y : cover.zeroSet) (hy : j.base y ∈ (Opens.map p.base).obj W),
      AnalyticAt ℂ β (proj.pointMap y) ∧
        ev j y (X'.presheaf.germ _ (j.base y) hy s) =
          α (proj.pointMap y) + β (proj.pointMap y) * (y : Option (Fin 1) → ℂ) none := by
  let W₁ : Opens puncturedDisc.toLocallyRingedSpace := (Opens.map incl.toHom.base).obj W
  have hle : (Opens.map proj.toHom.base).obj W₁ ≤ (Opens.map j.base).obj ((Opens.map p.base).obj W) :=
    fun y hy ↦ (base_mem_iff_total hj W y).mpr hy
  obtain ⟨α, β, h⟩ := exists_eq_add_mul W₁ (cover.presheaf.map (homOfLE hle).op (j.c.app _ s))
  refine ⟨α, β, fun y hy ↦ ?_⟩
  have hy' : proj.pointMap y ∈ W₁ := (base_mem_iff_total hj W y).mp hy
  refine ⟨(h y hy').1, ?_⟩
  rw [ev_germ, ← (h y hy').2]
  rfl

include hj in
/-- The values of a section of `𝒪_{X'}` are bounded near the origin. -/
lemma exists_bound (hp : IsFiniteMap p) (hX' : IsAnalyticSpaceOver ℂ X' (p ≫ disc.toSpecField)) [T2Space X'.toPresheafedSpace]
    (o : disc.zeroSet) (W : Opens disc.toLocallyRingedSpace) (ho : o ∈ W)
    (s : X'.presheaf.obj (op ((Opens.map p.base).obj W))) :
    ∃ M : ℝ, ∀ᶠ z : disc.zeroSet in 𝓝 o, z ∈ W ∧ ∀ (y : cover.zeroSet) (hy : j.base y ∈ (Opens.map p.base).obj W),
      total.pointMap y = z → ‖ev j y (X'.presheaf.germ _ (j.base y) hy s)‖ ≤ M := by
  obtain ⟨W', hW', hoW', m, c, hc⟩ := exists_monic_section (isAnalyticSpaceOver_localModel disc) hX' hp s o ho
  choose B hB using fun i ↦ exists_analyticAt_eq isOpen_disc (W := W') (c i)
  have hcont : ContinuousAt (fun z : disc.zeroSet ↦ ∑ i, ‖B i z‖) o := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    exact (((hB i o hoW').1.continuousAt.comp continuous_subtype_val.continuousAt).norm : ContinuousAt _ o)
  refine ⟨max 1 (∑ i, ‖B i o‖ + 1), ?_⟩
  filter_upwards [hcont.eventually (gt_mem_nhds (lt_add_one _)), W'.isOpen.mem_nhds hoW'] with z hz hzW'
  refine ⟨hW' hzW', fun y hy hyz ↦ ?_⟩
  have hyW' : total.pointMap y ∈ W' := hyz ▸ hzW'
  have hy' : j.base y ∈ (Opens.map p.base).obj W' := (base_mem_iff_total hj W' y).mpr hyW'
  have h := congrArg (ev j y) (hc (j.base y) hy')
  simp only [map_add, map_pow, map_sum, map_mul, map_zero] at h
  have h' : ev j y (X'.presheaf.germ _ (j.base y) hy s) ^ m +
      ∑ i, B i z * ev j y (X'.presheaf.germ _ (j.base y) hy s) ^ (i : ℕ) = 0 := by
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ev_app hj W' (c i) y hy' hyW', (hB i _ hyW').2, hyz]
  exact (norm_le_of_monic_eval_eq_zero _ h').trans (max_le_max le_rfl hz.le)

/-- The origin of the disc. -/
def origin : disc.zeroSet := ⟨fun _ ↦ 0, mem_disc.mpr (by simp)⟩

/-- The point of the disc with a given coordinate. -/
def discPoint (z : ℂ) (hz : ‖z‖ < 1) : disc.zeroSet := ⟨fun _ ↦ z, mem_disc.mpr hz⟩

/-- A property that holds near the origin of the disc holds for all small `z`. -/
lemma exists_radius {P : disc.zeroSet → Prop} (h : ∀ᶠ z in 𝓝 origin, P z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (z : ℂ) (hz : ‖z‖ < 1), ‖z‖ < δ → P (discPoint z hz) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun z hz hzδ ↦ hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hδ]
  intro i
  change dist z 0 < δ
  rw [dist_zero_right]
  exact hzδ.trans_le (min_le_left _ _)

/-- If `|w|` is large, then `1/w` is near `0`. -/
lemma tendsto_inv_punctured {u : ℕ → ℂ} (hu : Tendsto (fun n ↦ ‖u n‖) atTop atTop) :
    Tendsto (fun n ↦ (u n)⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact hu.inv_tendsto_atTop
  · filter_upwards [hu.eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (norm_pos_iff.mp hn)

/-- `sin(1/z)` has zeros near `0`. -/
lemma frequently_sin_eq_zero : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Complex.sin z⁻¹ = 0 := by
  have h : Tendsto (fun n : ℕ ↦ ‖(n : ℂ) * Real.pi‖) atTop atTop := by
    have e (n : ℕ) : ‖(n : ℂ) * Real.pi‖ = n * Real.pi := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp only [e]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
  refine (tendsto_inv_punctured h).frequently (Eventually.of_forall fun n ↦ ?_).frequently
  rw [inv_inv]
  exact Complex.sin_nat_mul_pi n

/-- `sin(1/z)` is not zero at some points near `0`. -/
lemma frequently_sin_ne_zero : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Complex.sin z⁻¹ ≠ 0 := by
  have h : Tendsto (fun n : ℕ ↦ ‖(n : ℂ) * Complex.I‖) atTop atTop := by
    have e (n : ℕ) : ‖(n : ℂ) * Complex.I‖ = n := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    simp only [e]
    exact tendsto_natCast_atTop_atTop
  refine (tendsto_inv_punctured h).frequently ((eventually_gt_atTop 0).mono fun n hn ↦ ?_).frequently
  rw [inv_inv]
  intro h0
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
  have := congrArg Complex.im hk
  simp at this
  omega

include hj in
/-- Near the origin, a section of `𝒪_{X'}` has the same value at `(z, T)` and at `(z, -T)`. -/
lemma eventually_ev_eq (hp : IsFiniteMap p) (hX' : IsAnalyticSpaceOver ℂ X' (p ≫ disc.toSpecField)) [T2Space X'.toPresheafedSpace]
    (W : Opens disc.toLocallyRingedSpace) (ho : origin ∈ W) (s : X'.presheaf.obj (op ((Opens.map p.base).obj W))) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (T : ℂ) (hT : T ^ 2 = Complex.sin z⁻¹)
      (hT' : (-T) ^ 2 = Complex.sin z⁻¹)
      (h₁ : j.base (point z T hz hz0 hT) ∈ (Opens.map p.base).obj W)
      (h₂ : j.base (point z (-T) hz hz0 hT') ∈ (Opens.map p.base).obj W),
      ev j (point z T hz hz0 hT) (X'.presheaf.germ _ _ h₁ s) =
        ev j (point z (-T) hz hz0 hT') (X'.presheaf.germ _ _ h₂ s) := by
  obtain ⟨α, β, hαβ⟩ := exists_ev_eq_add_mul hj W s
  obtain ⟨M, hM⟩ := exists_bound hj hp hX' origin W ho s
  obtain ⟨δ, hδ, hδ1, hδM⟩ := exists_radius hM
  let F : ℂ → ℂ := fun z ↦ 4 * β (fun _ ↦ z) ^ 2 * Complex.sin z⁻¹
  -- the two values at the points over `z`
  have hpts (z : ℂ) (hz : ‖z‖ < 1) (hzδ : ‖z‖ < δ) (hz0 : z ≠ 0) (T : ℂ) (hT : T ^ 2 = Complex.sin z⁻¹) :
      AnalyticAt ℂ β (fun _ ↦ z) ∧ ∃ h : j.base (point z T hz hz0 hT) ∈ (Opens.map p.base).obj W,
        ev j (point z T hz hz0 hT) (X'.presheaf.germ _ _ h s) = α (fun _ ↦ z) + β (fun _ ↦ z) * T ∧
          ‖ev j (point z T hz hz0 hT) (X'.presheaf.germ _ _ h s)‖ ≤ M := by
    obtain ⟨hW, hb⟩ := hδM z hz hzδ
    have hmem : j.base (point z T hz hz0 hT) ∈ (Opens.map p.base).obj W := (base_mem_iff_total hj W _).mpr hW
    exact ⟨(hαβ _ hmem).1, hmem, (hαβ _ hmem).2, hb _ hmem rfl⟩
  have hsq (z T : ℂ) (hT : T ^ 2 = Complex.sin z⁻¹) :
      F z = (α (fun _ ↦ z) + β (fun _ ↦ z) * T - (α (fun _ ↦ z) + β (fun _ ↦ z) * -T)) ^ 2 := by
    simp only [F, ← hT]
    ring
  -- `F` is analytic and bounded
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 δ \ {0}) := by
    rintro z ⟨hz, hz0⟩
    have hzδ : ‖z‖ < δ := by simpa using hz
    have hz0 : z ≠ 0 := hz0
    obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.sin z⁻¹) (n := 2) two_pos
    have hβ : DifferentiableAt ℂ (fun w : ℂ ↦ β (fun _ ↦ w)) z :=
      (hpts z (hzδ.trans_le hδ1) hzδ hz0 T hT).1.differentiableAt.comp z
        (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id)
    exact (((hβ.pow 2).const_mul 4).mul
      (Complex.differentiable_sin.differentiableAt.comp z (differentiableAt_inv hz0))).differentiableWithinAt
  have hbdd : BddAbove (norm ∘ F '' (Metric.ball 0 δ \ {0})) := by
    refine ⟨(M + M) ^ 2, ?_⟩
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    have hzδ : ‖z‖ < δ := by simpa using hz
    have hz0 : z ≠ 0 := hz0
    obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.sin z⁻¹) (n := 2) two_pos
    obtain ⟨-, h₁, e₁, b₁⟩ := hpts z (hzδ.trans_le hδ1) hzδ hz0 T hT
    obtain ⟨-, h₂, e₂, b₂⟩ := hpts z (hzδ.trans_le hδ1) hzδ hz0 (-T) (by rw [neg_sq, hT])
    change ‖F z‖ ≤ _
    rw [hsq z T hT, ← e₁, ← e₂, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add b₁ b₂)) 2
  -- so it extends over `0`
  have hext := Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds (0 : ℂ) hδ) hdiff hbdd
  set G : ℂ → ℂ := Function.update F 0 (limUnder (𝓝[≠] 0) F) with hG
  have hGF (z : ℂ) (hz : z ≠ 0) : G z = F z := Function.update_of_ne hz _ _
  have hzero : ∀ᶠ z in 𝓝 (0 : ℂ), G z = 0 := by
    refine ((hext.analyticAt (Metric.ball_mem_nhds _ hδ)).frequently_zero_iff_eventually_zero).mp ?_
    refine (frequently_sin_eq_zero.and_eventually self_mem_nhdsWithin).mono ?_
    rintro z ⟨hz, hz0⟩
    rw [hGF z hz0]
    simp only [F, hz, mul_zero]
  filter_upwards [hzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with z hGz hz0' hzδ hz hz0 T hT hT' h₁ h₂
  rw [hGF z hz0, hsq z T hT] at hGz
  have := pow_eq_zero_iff two_ne_zero |>.mp hGz
  exact ((hαβ _ h₁).2.trans (sub_eq_zero.mp this)).trans (hαβ _ h₂).2.symm

include hj in
/-- XII.5.5: let `X'` be a Hausdorff analytic space that is finite over the disc. No morphism over the disc from the covering
`T² = sin(1/z)` to `X'` is injective. -/
theorem not_injective_of_isFiniteMap (hp : IsFiniteMap p) (hX' : IsAnalyticSpaceOver ℂ X' (p ≫ disc.toSpecField))
    [T2Space X'.toPresheafedSpace] : ¬ Function.Injective j.base := by
  classical
  intro hinj
  obtain ⟨W, ho, ι, _, v, hv⟩ := (isDirectImageCoherentAt_localModel hp hX' origin).1
  -- a point `z` near `0` where the generators do not separate the sheets
  have hgen := eventually_all.mpr fun i ↦ eventually_ev_eq hj hp hX' W ho (v i)
  obtain ⟨δ, hδ, hδ1, hδW⟩ := exists_radius (W.isOpen.mem_nhds ho)
  have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) δ := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
  obtain ⟨z, hsin, hz, hzδ, hz0⟩ := (frequently_sin_ne_zero.and_eventually
    (hgen.and (hball.and self_mem_nhdsWithin))).exists
  have hz0 : z ≠ 0 := hz0
  have hzδ : ‖z‖ < δ := by simpa using hzδ
  have hz1 : ‖z‖ < 1 := hzδ.trans_le hδ1
  obtain ⟨T, hT⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.sin z⁻¹) (n := 2) two_pos
  have hT' : (-T) ^ 2 = Complex.sin z⁻¹ := by rw [neg_sq, hT]
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hsin (by rw [← hT, zero_pow two_ne_zero])
  let y₁ := point z T hz1 hz0 hT
  let y₂ := point z (-T) hz1 hz0 hT'
  let x : disc.zeroSet := discPoint z hz1
  have hxW : x ∈ W := hδW z hz1 hzδ
  have hne : j.base y₂ ≠ j.base y₁ := fun h ↦ by
    have h' : -T = T := congrFun (congrArg Subtype.val (hinj h)) none
    exact hT0 (self_eq_neg.mp h'.symm)
  have hbase (y : cover.zeroSet) (hy : total.pointMap y = x) : p.base (j.base y) = x :=
    (congrArg (fun f : cover.toLocallyRingedSpace ⟶ disc.toLocallyRingedSpace ↦ f.base y) hj).trans hy
  -- the function on the fibre that is `1` at the first point and `0` elsewhere
  obtain ⟨c, hc⟩ := hv x hxW fun y ↦ if y.1 = j.base y₁ then 1 else 0
  choose U hxU a ha using fun i ↦ disc.toLocallyRingedSpace.presheaf.exists_germ_eq (c i)
  have hval (y : cover.zeroSet) (hy : total.pointMap y = x) (hyW : j.base y ∈ (Opens.map p.base).obj W) :
      ev j y (if j.base y = j.base y₁ then 1 else 0) =
        ∑ i, disc.evalFiber x ((a i).1 ⟨x, hxU i⟩) * ev j y (X'.presheaf.germ _ _ hyW (v i)) := by
    have h := congrArg (ev j y) (congrFun hc ⟨j.base y, hbase y hy⟩)
    refine h.trans ?_
    rw [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.mul_apply, map_mul]
    refine congrArg₂ _ ?_ rfl
    rw [← ha i, fiberHom_germ]
    have aux (x' : disc.zeroSet) (hx' : total.pointMap y = x') (h : x' ∈ U i) (h' : j.base y ∈ (Opens.map p.base).obj (U i)) :
        ev j y (X'.presheaf.germ ((Opens.map p.base).obj (U i)) (j.base y) h' (p.c.app (op (U i)) (a i))) =
          disc.evalFiber x' ((a i).1 ⟨x', h⟩) := by
      subst hx'
      exact ev_app hj (U i) (a i) y h' h
    exact aux x hy (hxU i) _
  have hW₁ : j.base y₁ ∈ (Opens.map p.base).obj W := (base_mem_iff_total hj W y₁).mpr hxW
  have hW₂ : j.base y₂ ∈ (Opens.map p.base).obj W := (base_mem_iff_total hj W y₂).mpr hxW
  have e₁ := hval y₁ rfl hW₁
  have e₂ := hval y₂ rfl hW₂
  rw [ite_eq_left rfl, map_one] at e₁
  rw [ite_eq_right hne, map_zero] at e₂
  refine one_ne_zero (α := ℂ) (e₁.trans (Eq.trans ?_ e₂.symm))
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hz i hz1 hz0 T hT hT' hW₁ hW₂)

end Finite

/-! ### The theorem of Grauert and Remmert needs its hypothesis -/

/-- The origin, as a subset of the disc. -/
def originSet : Set disc.toLocallyRingedSpace := {z : disc.zeroSet | (z : Fin 1 → ℂ) 0 = 0}

lemma analyticAt_coordinate (z : Fin 1 → ℂ) : AnalyticAt ℂ (fun w : Fin 1 → ℂ ↦ w 0) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z

lemma isAnalyticSubset_originSet : IsAnalyticSubset originSet := by
  refine fun x ↦ ⟨⊤, trivial, 1, fun _ ↦ disc.globalSection (fun w ↦ w 0) fun z _ ↦ analyticAt_coordinate z, ?_⟩
  intro (y : disc.zeroSet) hy
  have h : IsUnit (disc.presheaf.germ ⊤ y trivial (disc.globalSection (fun w ↦ w 0) fun z _ ↦ analyticAt_coordinate z)) ↔
      (y : Fin 1 → ℂ) 0 ≠ 0 := by
    rw [← MulEquiv.isUnit_map (disc.stalkIso y).toMulEquiv]
    have e : (disc.stalkIso y).toMulEquiv (disc.presheaf.germ ⊤ y trivial (disc.globalSection (fun w ↦ w 0)
        fun z _ ↦ analyticAt_coordinate z)) = disc.classOf y (fun w ↦ w 0) (analyticAt_coordinate y) :=
      disc.stalkToFiber_germ_globalSection y _ _
    rw [e, LocalModelData.isUnit_fiber_iff, LocalModelData.evalFiber_classOf]
  exact ⟨fun h0 _ hu ↦ h.mp hu h0, fun h0 ↦ not_not.mp fun hne ↦ h0 0 (h.mpr hne)⟩

lemma dense_compl_originSet : Dense (originSet)ᶜ := by
  change Dense ({z : disc.zeroSet | (z : Fin 1 → ℂ) 0 = 0}ᶜ)
  rw [← interior_eq_empty_iff_dense_compl, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx0 : (x : Fin 1 → ℂ) 0 = 0 := interior_subset (s := {z : disc.zeroSet | (z : Fin 1 → ℂ) 0 = 0}) hx
  have hxo : x = origin := Subtype.ext (funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact hx0)
  obtain ⟨δ, hδ, hδ1, h⟩ := exists_radius (mem_interior_iff_mem_nhds.mp (hxo ▸ hx))
  have hnorm : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h0 := h ((δ / 2 : ℝ) : ℂ) (by rw [hnorm]; linarith) (by rw [hnorm]; linarith)
  have h0' : ((δ / 2 : ℝ) : ℂ) = 0 := h0
  rw [← norm_eq_zero, hnorm] at h0'
  linarith

/-- The part of the disc over the complement of the origin. -/
abbrev baseSpace : LocallyRingedSpace.{0} :=
  disc.toLocallyRingedSpace.restrict (partOver (𝟙 disc.toLocallyRingedSpace) isAnalyticSubset_originSet.isClosed).isOpenEmbedding

/-- The inclusion of the disc without the origin. -/
abbrev baseι : baseSpace ⟶ disc.toLocallyRingedSpace :=
  partOverι (𝟙 disc.toLocallyRingedSpace) isAnalyticSubset_originSet.isClosed

instance : LocallyRingedSpace.IsOpenImmersion incl.toHom :=
  LocalModelData.isOpenImmersion_inclusion disc nonzero isOpen_nonzero

lemma range_incl : Set.range incl.toHom.base = Set.range baseι.base := by
  have h₁ : Set.range baseι.base = (originSet)ᶜ := by
    refine (TopologicalSpace.Opens.set_range_inclusion'
      (partOver (𝟙 disc.toLocallyRingedSpace) isAnalyticSubset_originSet.isClosed)).trans ?_
    rfl
  rw [h₁]
  ext (x : disc.zeroSet)
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_puncturedDisc.mp (Subtype.prop (p := fun z ↦ z ∈ puncturedDisc.zeroSet) y)).2
  · intro hx
    exact ⟨(⟨x, mem_puncturedDisc.mpr ⟨mem_disc.mp x.2, hx⟩⟩ : puncturedDisc.zeroSet), rfl⟩

/-- The punctured disc as an open part of the disc. -/
def baseIso : puncturedDisc.toLocallyRingedSpace ≅ baseSpace :=
  ⟨LocallyRingedSpace.IsOpenImmersion.lift baseι incl.toHom range_incl.le,
    LocallyRingedSpace.IsOpenImmersion.lift incl.toHom baseι range_incl.ge, by
      rw [← cancel_mono incl.toHom, Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
        LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp], by
      rw [← cancel_mono baseι, Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
        LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]⟩

lemma baseIso_hom_comp : baseIso.hom ≫ baseι = incl.toHom :=
  LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ range_incl.le

/-- The covering, as a space over the disc without the origin. -/
def coverHom : cover.toLocallyRingedSpace ⟶ baseSpace := proj.toHom ≫ baseIso.hom

lemma coverHom_comp : coverHom ≫ baseι = total.toHom := by
  rw [coverHom, Category.assoc, baseIso_hom_comp, total_toHom]

/-- The covering `T² = sin(1/z)` of the disc without the origin is a finite covering. -/
lemma isFiniteCovering_coverHom : IsFiniteCovering coverHom where
  isFiniteMap := by
    refine IsFiniteMap.comp (LocalModelData.isFiniteMap_weierstrassProjection (D := puncturedDisc) (c := coeff)
      (hc := analyticAt_coeff)) ?_
    have hopen : IsOpenEmbedding baseIso.hom.base := (inferInstance : LocallyRingedSpace.IsOpenImmersion baseIso.hom).base_open
    have hsurj : Function.Surjective baseIso.hom.base := fun x ↦
      ⟨baseIso.inv.base x, LocallyRingedSpace.iso_inv_base_hom_base_apply baseIso x⟩
    refine ⟨?_, fun x ↦ (Set.subsingleton_singleton.preimage hopen.injective).finite⟩
    exact (IsClosedEmbedding.mk hopen.isEmbedding (by rw [hsurj.range_eq]; exact isClosed_univ)).isProperMap
  interior_preimage Y _ hY := by
    have hopen : IsOpenMap coverHom.base := by
      have h₁ : IsOpenMap baseIso.hom.base := (inferInstance : LocallyRingedSpace.IsOpenImmersion baseIso.hom).base_open.isOpenMap
      exact h₁.comp isOpenMap_proj
    refine Set.eq_empty_of_subset_empty ((hopen.interior_preimage_subset_preimage_interior).trans ?_)
    rw [hY, Set.preimage_empty]

/-- XII.5.5: the covering `T² = sin(1/z)` of the disc without the origin does not extend to a normal finite covering of the disc. -/
theorem isEmpty_normalExtension :
    IsEmpty (NormalExtension disc.toSpecField (coverHom ≫ baseι) isAnalyticSubset_originSet.isClosed) := by
  refine ⟨fun E ↦ ?_⟩
  have := E.t2
  let j : cover.toLocallyRingedSpace ⟶ E.X' := E.e.inv ≫ partOverι E.p isAnalyticSubset_originSet.isClosed
  have hj : j ≫ E.p = total.toHom := by
    rw [Category.assoc, ← E.e_comp, Iso.inv_hom_id_assoc, coverHom_comp]
  refine not_injective_of_isFiniteMap hj E.isFiniteCovering.isFiniteMap E.isAnalytic ?_
  have : LocallyRingedSpace.IsOpenImmersion j := inferInstance
  exact this.base_open.injective

/-- XII.5.5: the existence in XII.5.4 is false without the hypothesis that the covering is étale off a nowhere dense closed analytic
subset of `X`. The statement between `¬` and the end is `GrauertRemmertStatement` without that hypothesis.

SGA says in addition that the hypothesis is not needed if `Y` has codimension at least 2. That part is not formalized. -/
theorem not_grauertRemmert_without_etale :
    ¬ ∀ (X : LocallyRingedSpace.{0}) (s : X ⟶ specField ℂ), IsAnalyticSpaceOver ℂ X s → T2Space X.toPresheafedSpace →
      IsNormalSpace X → ∀ (Y : Set X) (hY : IsAnalyticSubset Y), Dense Yᶜ →
        ∀ (U' : LocallyRingedSpace.{0}) (r : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding),
          T2Space U'.toPresheafedSpace → IsAnalyticSpaceOver ℂ U' ((r ≫ partOverι (𝟙 X) hY.isClosed) ≫ s) →
            IsNormalSpace U' → IsFiniteCovering r →
              Nonempty (NormalExtension s (r ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) := by
  intro h
  have han : IsAnalyticSpaceOver ℂ cover.toLocallyRingedSpace ((coverHom ≫ baseι) ≫ disc.toSpecField) := by
    rw [coverHom_comp, (LocalModelData.isKLinear_iff_comp_toSpecField _).mp total.isKLinear_toHom]
    exact isAnalyticSpaceOver_localModel cover
  obtain ⟨E⟩ := h disc.toLocallyRingedSpace disc.toSpecField (isAnalyticSpaceOver_localModel disc) inferInstance isNormalSpace_disc
    originSet isAnalyticSubset_originSet dense_compl_originSet cover.toLocallyRingedSpace coverHom inferInstance han
    isNormalSpace_cover isFiniteCovering_coverHom
  exact isEmpty_normalExtension.false E

end SinCovering

end SGA.SGA1.ExposeXII
