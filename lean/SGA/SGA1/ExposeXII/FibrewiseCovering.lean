/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.DominatingCovering
import SGA.SGA1.ExposeXII.RiemannHigherPointedChart

/-!
# A finite covering of a family that dominates the coverings with `m` sheets of every fibre

Let `π : P → B` be a family with a section `sec` and pointed charts. We look at the paths in the fibres of `π` that start on the section
(`FibrePath`). Two of them are *equivalent* (`FibreSame m`) if they end at the same point, and if their lifts to every covering with `m`
sheets of the fibre end at the same point. The classes form a finite covering of `P` (`exists_fibrewiseCovering`).

On this covering, every covering with `m` sheets of a fibre of `π` becomes trivial. The topology is the quotient of the compact-open
topology. In a pointed chart `N × F` the covering is `N × D`, where `D` is the dominating covering of `F`.
-/

noncomputable section

open Topology unitInterval Set DominatingCovering

namespace SGA.SGA1.ExposeXII.RiemannHigher

section Space

variable {F : Type} [TopologicalSpace F] {x₀ : F} {D : Type} [TopologicalSpace D] {p : D → F}

/-- Two paths, as maps of the interval, have the same end, and the same ends of lifts to every covering with `m` sheets. -/
def SameEnds (m : ℕ) (x₀ : F) (a a' : C(I, F)) : Prop :=
  a 1 = a' 1 ∧ ∀ (D : Type) (_ : TopologicalSpace D) (p : D → F), IsCoveringMap p → Nonempty (Fin m ≃ p ⁻¹' {x₀}) →
    ∀ Γ Γ' : C(I, D), (∀ t, p (Γ t) = a t) → (∀ t, p (Γ' t) = a' t) → Γ 0 = Γ' 0 → Γ 1 = Γ' 1

lemma sameEnds_iff {m : ℕ} (cov : IsCoveringMap p) (d₀ : p ⁻¹' {x₀})
    (h : ∀ (x : F) (α β : Path.Homotopic.Quotient x₀ x), cov.monodromy α d₀ = cov.monodromy β d₀ ↔ SameLifts m α β)
    {a a' : C(I, F)} (ha : a 0 = x₀) (ha' : a' 0 = x₀) {Γ Γ' : C(I, D)} (hΓ : ∀ t, p (Γ t) = a t) (hΓ' : ∀ t, p (Γ' t) = a' t)
    (h0 : Γ 0 = d₀) (h0' : Γ' 0 = d₀) : Γ 1 = Γ' 1 ↔ SameEnds m x₀ a a' := by
  by_cases hx : a 1 = a' 1
  swap
  · refine ⟨fun h1 ↦ (hx ?_).elim, fun h1 ↦ (hx h1.1).elim⟩
    rw [← hΓ, ← hΓ', h1]
  let α : Path x₀ (a 1) := ⟨a, ha, rfl⟩
  let β : Path x₀ (a 1) := ⟨a', ha', hx.symm⟩
  have hm {E : Type} [TopologicalSpace E] {q : E → F} (c : IsCoveringMap q) {Δ : C(I, E)} {b : C(I, F)} (hb : b 0 = x₀)
      (hb1 : b 1 = a 1) (hΔ : ∀ t, q (Δ t) = b t) (e : q ⁻¹' {x₀}) (he : Δ 0 = e) :
      (c.monodromy (.mk (⟨b, hb, hb1⟩ : Path x₀ (a 1))) e : E) = Δ 1 := by
    obtain ⟨e, he'⟩ := e
    exact c.monodromy_mk_of_forall_eq ⟨b, hb, hb1⟩ (⟨Δ, he, rfl⟩ : Path e (Δ 1)) hΔ he'
  have h1 : (Γ 1 = Γ' 1) ↔ cov.monodromy (.mk α) d₀ = cov.monodromy (.mk β) d₀ := by
    rw [Subtype.ext_iff, hm cov ha rfl hΓ d₀ h0, hm cov ha' hx.symm hΓ' d₀ h0']
  rw [h1, h]
  constructor
  · refine fun H ↦ ⟨hx, fun E _ q c e Δ Δ' hΔ hΔ' hΔ0 ↦ ?_⟩
    have hq : q (Δ 0) = x₀ := (hΔ 0).trans ha
    rw [← hm c ha rfl hΔ ⟨Δ 0, hq⟩ rfl, ← hm c ha' hx.symm hΔ' ⟨Δ 0, hq⟩ hΔ0.symm]
    exact congrArg Subtype.val (congrFun (H E _ q c e) ⟨Δ 0, hq⟩)
  · refine fun H E _ q c e ↦ funext fun d ↦ Subtype.ext ?_
    have h3 := H.2 E _ q c e (c.liftPathPath α d).toContinuousMap (c.liftPathPath β d).toContinuousMap
      (c.liftPathPath_lifts α d) (c.liftPathPath_lifts β d) ((c.liftPathPath α d).source.trans (c.liftPathPath β d).source.symm)
    exact ((c.liftPathPath α d).target.symm.trans h3).trans (c.liftPathPath β d).target

end Space

variable {B P : Type} [TopologicalSpace B] [TopologicalSpace P] (π : P → B) (sec : B → P)

/-- The paths in the fibres of `π` that start on the section. -/
abbrev FibrePath : Type := {γ : C(I, P) // (∀ t, π (γ t) = π (γ 0)) ∧ γ 0 = sec (π (γ 0))}

variable {π sec}

/-- Two paths in fibres end at the same point, and so do their lifts to every covering with `m` sheets of the fibre. -/
def FibreSame (hsec : ∀ b, π (sec b) = b) (m : ℕ) (γ γ' : FibrePath π sec) : Prop :=
  γ.1 1 = γ'.1 1 ∧ ∀ (b : B) (D : Type) (_ : TopologicalSpace D) (p : D → {x : P // π x = b}), IsCoveringMap p →
    Nonempty (Fin m ≃ p ⁻¹' {⟨sec b, hsec b⟩}) →
      ∀ Γ Γ' : C(I, D), (∀ t, (p (Γ t)).1 = γ.1 t) → (∀ t, (p (Γ' t)).1 = γ'.1 t) → Γ 0 = Γ' 0 → Γ 1 = Γ' 1

variable {hsec : ∀ b, π (sec b) = b}

namespace PointedChart

variable {b₀ : B} (K : PointedChart π sec hsec b₀)

/-- The part of a path in a fibre, in a chart. -/
def pathF (γ : FibrePath π sec) (hγ : π (γ.1 0) ∈ K.N) : C(I, K.F) where
  toFun t := (K.Θ ⟨γ.1 t, by rw [γ.2.1 t]; exact hγ⟩).2
  continuous_toFun := by fun_prop

lemma pathF_zero (γ : FibrePath π sec) (hγ : π (γ.1 0) ∈ K.N) : K.pathF γ hγ 0 = K.x₀ := by
  have h := K.Θ_sec ⟨_, hγ⟩
  have h2 : (⟨γ.1 0, hγ⟩ : {x : P // π x ∈ K.N}) = ⟨sec (π (γ.1 0)), by rw [hsec]; exact hγ⟩ := Subtype.ext γ.2.2
  change (K.Θ ⟨γ.1 0, hγ⟩).2 = K.x₀
  rw [h2, h]

lemma Θ_path (γ : FibrePath π sec) (hγ : π (γ.1 0) ∈ K.N) (t : I) :
    K.Θ ⟨γ.1 t, by rw [γ.2.1 t]; exact hγ⟩ = (⟨π (γ.1 0), hγ⟩, K.pathF γ hγ t) :=
  Prod.ext (Subtype.ext ((K.fst_Θ _).trans (γ.2.1 t))) rfl

/-- A fibre of `π` over a point of a chart is the fibre of the chart. -/
def fibreHomeo {b : B} (hb : b ∈ K.N) : {x : P // π x = b} ≃ₜ K.F where
  toFun x := (K.Θ ⟨x.1, by rw [x.2]; exact hb⟩).2
  invFun f := ⟨(K.Θ.symm (⟨b, hb⟩, f)).1, by rw [← K.fst_Θ, K.Θ.apply_symm_apply]⟩
  left_inv x := by
    refine Subtype.ext ?_
    have h : ((⟨b, hb⟩ : K.N), (K.Θ ⟨x.1, by rw [x.2]; exact hb⟩).2) = K.Θ ⟨x.1, by rw [x.2]; exact hb⟩ :=
      Prod.ext (Subtype.ext ((K.fst_Θ _).trans x.2).symm) rfl
    change (K.Θ.symm (⟨b, hb⟩, (K.Θ ⟨x.1, by rw [x.2]; exact hb⟩).2)).1 = x.1
    rw [h, K.Θ.symm_apply_apply]
  right_inv f := by
    change (K.Θ (K.Θ.symm (⟨b, hb⟩, f))).2 = f
    rw [K.Θ.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma fibreHomeo_sec {b : B} (hb : b ∈ K.N) : K.fibreHomeo hb ⟨sec b, hsec b⟩ = K.x₀ :=
  congrArg Prod.snd (K.Θ_sec ⟨b, hb⟩)

lemma fibreSame_iff {m : ℕ} {γ γ' : FibrePath π sec} (hγ : π (γ.1 0) ∈ K.N) (hγ' : π (γ'.1 0) ∈ K.N) :
    FibreSame hsec m γ γ' ↔ π (γ.1 0) = π (γ'.1 0) ∧ SameEnds m K.x₀ (K.pathF γ hγ) (K.pathF γ' hγ') := by
  constructor
  · rintro ⟨h1, h2⟩
    have hb : π (γ.1 0) = π (γ'.1 0) := by rw [← γ.2.1 1, ← γ'.2.1 1, h1]
    refine ⟨hb, ?_, fun D _ p cov ⟨e⟩ Γ Γ' hΓ hΓ' h0 ↦ ?_⟩
    · have h3 : (⟨γ.1 1, by rw [γ.2.1 1]; exact hγ⟩ : {x : P // π x ∈ K.N}) = ⟨γ'.1 1, by rw [γ'.2.1 1]; exact hγ'⟩ := Subtype.ext h1
      exact congrArg (fun z ↦ (K.Θ z).2) h3
    · let ε := K.fibreHomeo hγ
      refine h2 _ D _ (ε.symm ∘ p) (cov.homeomorph_comp ε.symm) ⟨e.trans (Equiv.subtypeEquivRight fun d ↦ ?_)⟩ Γ Γ' (fun t ↦ ?_)
        (fun t ↦ ?_) h0
      · change p d = K.x₀ ↔ ε.symm (p d) = _
        rw [ε.symm_apply_eq]
        exact Eq.congr_right (K.fibreHomeo_sec hγ).symm
      · have h3 : ε ⟨γ.1 t, γ.2.1 t⟩ = p (Γ t) := (hΓ t).symm
        have h4 : ε.symm (p (Γ t)) = ⟨γ.1 t, γ.2.1 t⟩ := by rw [← h3, ε.symm_apply_apply]
        exact congrArg Subtype.val h4
      · have h3 : ε ⟨γ'.1 t, (γ'.2.1 t).trans hb.symm⟩ = p (Γ' t) := (hΓ' t).symm
        have h4 : ε.symm (p (Γ' t)) = ⟨γ'.1 t, (γ'.2.1 t).trans hb.symm⟩ := by rw [← h3, ε.symm_apply_apply]
        exact congrArg Subtype.val h4
  · rintro ⟨hb, h1, h2⟩
    refine ⟨?_, fun b D _ p cov ⟨e⟩ Γ Γ' hΓ hΓ' h0 ↦ ?_⟩
    · have h4 : ((⟨π (γ.1 0), hγ⟩ : K.N), K.pathF γ hγ 1) = (⟨π (γ'.1 0), hγ'⟩, K.pathF γ' hγ' 1) := Prod.ext (Subtype.ext hb) h1
      have h3 := (K.Θ_path γ hγ 1).trans (h4.trans (K.Θ_path γ' hγ' 1).symm)
      exact congrArg Subtype.val (K.Θ.injective h3)
    · have hbγ : π (γ.1 0) = b := by rw [← hΓ 0]; exact (p (Γ 0)).2
      subst hbγ
      let ε := K.fibreHomeo hγ
      refine h2 D _ (ε ∘ p) (cov.homeomorph_comp ε) ⟨e.trans (Equiv.subtypeEquivRight fun d ↦ ?_)⟩ Γ Γ' (fun t ↦ ?_)
        (fun t ↦ ?_) h0
      · change p d = _ ↔ ε (p d) = K.x₀
        rw [← K.fibreHomeo_sec hγ]
        exact (ε.injective.eq_iff (a := p d)).symm
      · have h3 : p (Γ t) = ⟨γ.1 t, γ.2.1 t⟩ := Subtype.ext (hΓ t)
        change ε (p (Γ t)) = _
        rw [h3]
        rfl
      · have h3 : p (Γ' t) = ⟨γ'.1 t, (γ'.2.1 t).trans hb.symm⟩ := Subtype.ext (hΓ' t)
        change ε (p (Γ' t)) = _
        rw [h3]
        rfl

section Chart

variable {D : Type} [TopologicalSpace D] {p : D → K.F} (cov : IsCoveringMap p) (d₀ : p ⁻¹' {K.x₀})

/-- The paths in the fibres over the interior of a chart. -/
abbrev Paths : Type := {γ : FibrePath π sec // π (γ.1 0) ∈ interior K.N}

lemma mem_N_of_paths (γ : K.Paths) : π (γ.1.1 0) ∈ K.N := interior_subset γ.2

/-- The paths, as one homotopy. -/
def pathHomotopy : C(I × K.Paths, K.F) where
  toFun q := K.pathF q.2.1 (K.mem_N_of_paths q.2) q.1
  continuous_toFun := by
    change Continuous fun q : I × K.Paths ↦ (K.Θ ⟨q.2.1.1 q.1, _⟩).2
    refine continuous_snd.comp (K.Θ.continuous.comp (Continuous.subtype_mk ?_ _))
    have h : Continuous fun q : I × K.Paths ↦ (q.2.1.1, q.1) := by fun_prop
    exact continuous_eval.comp h

/-- The lifts of the paths, as one homotopy. -/
def liftHomotopy : C(I × K.Paths, D) :=
  cov.liftHomotopy K.pathHomotopy (.const _ (d₀ : D)) fun γ ↦ (K.pathF_zero γ.1 (K.mem_N_of_paths γ)).trans d₀.2.symm

lemma liftHomotopy_lifts (t : I) (γ : K.Paths) :
    p (K.liftHomotopy cov d₀ (t, γ)) = K.pathF γ.1 (K.mem_N_of_paths γ) t :=
  congrFun (cov.liftHomotopy_lifts _ _ _) (t, γ)

lemma liftHomotopy_zero (γ : K.Paths) : K.liftHomotopy cov d₀ (0, γ) = d₀ := cov.liftHomotopy_zero ..

variable [PathConnectedSpace D] [StronglyLocallyContractibleSpace D]

/-- The end of the lift of a path, as a map to a chart of the covering. -/
def endChart (γ : K.Paths) : interior K.N × D := (⟨π (γ.1.1 0), γ.2⟩, K.liftHomotopy cov d₀ (1, γ))

omit [PathConnectedSpace D] [StronglyLocallyContractibleSpace D] in
lemma continuous_endChart (hπ : Continuous π) : Continuous (K.endChart cov d₀) := by
  unfold endChart
  have h : Continuous fun γ : K.Paths ↦ γ.1.1 0 := (continuous_eval_const (F := C(I, P)) (0 : I)).comp (continuous_subtype_val.comp continuous_subtype_val)
  fun_prop

/-- Near every point, the map `endChart` has a continuous section. -/
lemma exists_section_endChart (x : interior K.N × D) : ∃ A ∈ 𝓝 x, ∃ s : A → K.Paths, Continuous s ∧ ∀ a, K.endChart cov d₀ (s a) = a := by
  obtain ⟨n, d⟩ := x
  obtain ⟨A, ⟨hA, hAc⟩, -⟩ := (StronglyLocallyContractibleSpace.contractible_basis d).mem_iff.mp Filter.univ_mem
  obtain ⟨c, h, h0, h1⟩ := exists_contraction (A : Set D)
  let Γ₀ : Path (d₀ : D) (c : D) := PathConnectedSpace.somePath _ _
  let Δ (a : A) : Path (c : D) (a : D) := ⟨⟨fun t ↦ (h (t, a) : D), by fun_prop⟩, congrArg Subtype.val (h0 a), congrArg Subtype.val (h1 a)⟩
  have hΔ : Continuous ↿fun a : A ↦ Γ₀.trans (Δ a) := by
    refine Path.trans_continuous_family (fun _ : A ↦ Γ₀) ?_ Δ ?_
    · exact Γ₀.continuous.comp continuous_snd
    · change Continuous fun q : A × I ↦ (h (q.2, q.1) : D)
      fun_prop
  have hΔ' : Continuous fun q : A × I ↦ (Γ₀.trans (Δ q.1)) q.2 := hΔ
  let W : Set (interior K.N × D) := univ ×ˢ A
  have hW : W ∈ 𝓝 ((n, d) : interior K.N × D) := prod_mem_nhds Filter.univ_mem hA
  let j (w : W) : K.N := ⟨w.1.1.1, interior_subset w.1.1.2⟩
  let a (w : W) : A := ⟨w.1.2, w.2.2⟩
  have hj : Continuous j := by fun_prop
  have ha : Continuous a := by fun_prop
  let S : C(W × I, P) :=
    ⟨fun q ↦ (K.Θ.symm (j q.1, p ((Γ₀.trans (Δ (a q.1))) q.2))).1, by
      have h2 : Continuous fun q : W × I ↦ (Γ₀.trans (Δ (a q.1))) q.2 :=
        hΔ'.comp ((ha.comp continuous_fst).prodMk continuous_snd)
      have h3 := cov.continuous.comp h2
      exact continuous_subtype_val.comp (K.Θ.symm.continuous.comp ((hj.comp continuous_fst).prodMk h3))⟩
  have hπS (q : W × I) : π (S q) = (j q.1 : B) := by
    change π (K.Θ.symm _).1 = _
    rw [← K.fst_Θ, K.Θ.apply_symm_apply]
  have hS0 (w : W) : S (w, 0) = sec (j w) := by
    have h2 : K.Θ.symm (j w, K.x₀) = ⟨sec (j w), by rw [hsec]; exact (j w).2⟩ := by
      rw [K.Θ.symm_apply_eq]
      exact (K.Θ_sec (j w)).symm
    change (K.Θ.symm (j w, p ((Γ₀.trans (Δ (a w))) 0))).1 = _
    rw [Path.source, show p d₀ = K.x₀ from d₀.2, h2]
  let s₁ (w : W) : FibrePath π sec :=
    ⟨S.curry w, fun t ↦ (hπS (w, t)).trans (hπS (w, 0)).symm, (hS0 w).trans (congrArg sec (hπS (w, 0)).symm)⟩
  have hs₁ : Continuous s₁ := S.curry.continuous.subtype_mk _
  let s (w : W) : K.Paths := ⟨s₁ w, by
    change π (S (w, 0)) ∈ _
    rw [hπS]
    exact w.1.1.2⟩
  refine ⟨W, hW, s, hs₁.subtype_mk _, fun w ↦ ?_⟩
  refine Prod.ext (Subtype.ext (hπS (w, 0))) ?_
  let Γ (t : I) : D := K.liftHomotopy cov d₀ (t, s w)
  have hΓ : Continuous Γ := by fun_prop
  have key := cov.eq_of_comp_eq (A := I) (g₁ := Γ) (g₂ := Γ₀.trans (Δ (a w))) hΓ (Γ₀.trans (Δ (a w))).continuous (by
    funext t
    change p (K.liftHomotopy cov d₀ (t, s w)) = p ((Γ₀.trans (Δ (a w))) t)
    refine (K.liftHomotopy_lifts cov d₀ t (s w)).trans ?_
    exact congrArg Prod.snd (K.Θ.apply_symm_apply (j w, p ((Γ₀.trans (Δ (a w))) t)))) 0 (by
    change K.liftHomotopy cov d₀ (0, s w) = _
    rw [K.liftHomotopy_zero, Path.source])
  exact (congrFun key 1).trans (Path.target _)

lemma isQuotientMap_endChart (hπ : Continuous π) : IsQuotientMap (K.endChart cov d₀) := by
  have hc := K.continuous_endChart cov d₀ hπ
  refine ⟨⟨TopologicalSpace.ext (funext fun Z ↦ propext ⟨fun hZ ↦ IsOpen.preimage hc hZ, fun (hZ : IsOpen (K.endChart cov d₀ ⁻¹' Z)) ↦ ?_⟩)⟩,
    fun x ↦ ?_⟩
  rotate_left
  · obtain ⟨A, hA, s, -, hs⟩ := K.exists_section_endChart cov d₀ x
    exact ⟨s ⟨x, mem_of_mem_nhds hA⟩, hs _⟩
  · refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    obtain ⟨A, hA, s, hsc, hs⟩ := K.exists_section_endChart cov d₀ x
    have h1 : ((↑) : A → interior K.N × D) ⁻¹' Z = s ⁻¹' (K.endChart cov d₀ ⁻¹' Z) := by
      ext a
      simp only [mem_preimage, hs]
    have h2 : IsOpen (((↑) : A → interior K.N × D) ⁻¹' Z) := by
      rw [h1]
      exact hZ.preimage hsc
    have h3 : ((↑) : A → interior K.N × D) ⁻¹' Z ∈ 𝓝 (⟨x, mem_of_mem_nhds hA⟩ : A) := h2.mem_nhds hx
    obtain ⟨V, hV, hVZ⟩ := mem_nhds_subtype _ _ _ |>.mp h3
    filter_upwards [hA, hV] with y hyA hyV
    exact hVZ (show (⟨y, hyA⟩ : A) ∈ _ from hyV)

omit [PathConnectedSpace D] [StronglyLocallyContractibleSpace D] in
lemma endChart_eq_iff {m : ℕ}
    (hd : ∀ (x : K.F) (α β : Path.Homotopic.Quotient K.x₀ x), cov.monodromy α d₀ = cov.monodromy β d₀ ↔ SameLifts m α β)
    (γ γ' : K.Paths) : K.endChart cov d₀ γ = K.endChart cov d₀ γ' ↔ FibreSame hsec m γ.1 γ'.1 := by
  rw [K.fibreSame_iff (K.mem_N_of_paths γ) (K.mem_N_of_paths γ'), Prod.ext_iff, Subtype.ext_iff]
  refine and_congr Iff.rfl ?_
  let Γ (γ : K.Paths) : C(I, D) := ⟨fun t ↦ K.liftHomotopy cov d₀ (t, γ), by fun_prop⟩
  exact sameEnds_iff (Γ := Γ γ) (Γ' := Γ γ') cov d₀ hd (K.pathF_zero _ _) (K.pathF_zero _ _)
    (fun t ↦ K.liftHomotopy_lifts cov d₀ t γ) (fun t ↦ K.liftHomotopy_lifts cov d₀ t γ') (K.liftHomotopy_zero cov d₀ γ)
    (K.liftHomotopy_zero cov d₀ γ')

end Chart

end PointedChart

/-- **A finite covering of a family that dominates the coverings with `m` sheets of every fibre.** The points of the covering are the classes
of the paths in the fibres that start on the section. Equal classes have the same ends of lifts (`FibreSame`). Near every point the
covering has continuous representatives. -/
theorem exists_fibrewiseCovering (hπ : Continuous π) (K : ∀ b, PointedChart π sec hsec b)
    (hK : ∀ b, StronglyLocallyContractibleSpace (K b).F) (hG : ∀ b, Group.FG (FundamentalGroup (K b).F (K b).x₀)) (m : ℕ) :
    ∃ (C : Type) (_ : TopologicalSpace C) (q : C → P) (cl : FibrePath π sec → C), IsCoveringMap q ∧ (∀ x, (q ⁻¹' {x}).Finite) ∧
      (∀ γ, q (cl γ) = γ.1 1) ∧ (∀ γ γ', cl γ = cl γ' → FibreSame hsec m γ γ') ∧
        ∀ c : C, ∃ A : Set C, A ∈ 𝓝 c ∧ ∃ s : A → FibrePath π sec, Continuous s ∧ ∀ a : A, cl (s a) = (a : C) := by
  have hD (b : B) := by
    have := hK b
    exact exists_dominatingCovering (K b).x₀ (hG b) m
  choose D tD p cov d₀ hfin hDc hDp hd using hD
  have hequiv : Equivalence (FibreSame hsec m : FibrePath π sec → FibrePath π sec → Prop) := by
    have hiff (γ γ' : FibrePath π sec) : FibreSame hsec m γ γ' ↔ ∃ (h : π (γ'.1 0) ∈ interior (K (π (γ.1 0))).N),
        (K (π (γ.1 0))).endChart (cov _) (d₀ _) ⟨γ, (K (π (γ.1 0))).mem_interior_N⟩ =
          (K (π (γ.1 0))).endChart (cov _) (d₀ _) ⟨γ', h⟩ := by
      constructor
      · intro h
        have hb : π (γ.1 0) = π (γ'.1 0) := by rw [← γ.2.1 1, ← γ'.2.1 1, h.1]
        have h' : π (γ'.1 0) ∈ interior (K (π (γ.1 0))).N := by
          rw [← hb]
          exact (K (π (γ.1 0))).mem_interior_N
        exact ⟨h', (PointedChart.endChart_eq_iff _ _ _ (hd _) _ _).mpr h⟩
      · rintro ⟨h', h⟩
        exact (PointedChart.endChart_eq_iff _ _ _ (hd _) _ _).mp h
    refine ⟨fun γ ↦ (hiff γ γ).mpr ⟨(K (π (γ.1 0))).mem_interior_N, rfl⟩, ?_, ?_⟩
    · rintro γ γ' ⟨h1, h2⟩
      exact ⟨h1.symm, fun b D _ p cov e Γ Γ' hΓ hΓ' h0 ↦ (h2 b D _ p cov e Γ' Γ hΓ' hΓ h0.symm).symm⟩
    · intro γ γ' γ'' h h'
      have hb : π (γ.1 0) = π (γ'.1 0) := by rw [← γ.2.1 1, ← γ'.2.1 1, h.1]
      have hb' : π (γ'.1 0) = π (γ''.1 0) := by rw [← γ'.2.1 1, ← γ''.2.1 1, h'.1]
      have m1 : π (γ'.1 0) ∈ interior (K (π (γ.1 0))).N := hb ▸ (K (π (γ.1 0))).mem_interior_N
      have m2 : π (γ''.1 0) ∈ interior (K (π (γ.1 0))).N := hb' ▸ m1
      have e1 := (PointedChart.endChart_eq_iff _ (cov _) (d₀ _) (hd _) ⟨γ, (K (π (γ.1 0))).mem_interior_N⟩ ⟨γ', m1⟩).mpr h
      have e2 := (PointedChart.endChart_eq_iff _ (cov _) (d₀ _) (hd _) ⟨γ', m1⟩ ⟨γ'', m2⟩).mpr h'
      exact (PointedChart.endChart_eq_iff _ (cov _) (d₀ _) (hd _) ⟨γ, (K (π (γ.1 0))).mem_interior_N⟩ ⟨γ'', m2⟩).mp (e1.trans e2)
  let S : Setoid (FibrePath π sec) := ⟨FibreSame hsec m, hequiv⟩
  let q : Quotient S → P := Quotient.lift (fun γ ↦ γ.1 1) fun _ _ h ↦ h.1
  let cl : FibrePath π sec → Quotient S := Quotient.mk S
  have hcl : IsQuotientMap cl := isQuotientMap_quotient_mk'
  have hq : Continuous q := by
    refine continuous_quot_lift _ ?_
    exact (continuous_eval_const (F := C(I, P)) (1 : I)).comp continuous_subtype_val
  -- the homeomorphism over a chart
  have key (b : B) : ∃ e : q ⁻¹' (π ⁻¹' interior (K b).N) ≃ₜ interior (K b).N × D b,
      ∀ γ : (K b).Paths, ∀ h, e ⟨cl γ.1, h⟩ = (K b).endChart (cov b) (d₀ b) γ := by
    let Z : Set (Quotient S) := q ⁻¹' (π ⁻¹' interior (K b).N)
    have hZ : IsOpen Z := (isOpen_interior.preimage hπ).preimage hq
    have hmem (γ : FibrePath π sec) : cl γ ∈ Z ↔ π (γ.1 0) ∈ interior (K b).N := by
      change π (γ.1 1) ∈ interior (K b).N ↔ _
      rw [γ.2.1 1]
    let c₁ : C((K b).Paths, Z) := ⟨fun γ ↦ ⟨cl γ.1, (hmem _).mpr γ.2⟩, by
      exact (hcl.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hc₁ : IsQuotientMap c₁ := by
      have h1 : IsQuotientMap (Z.restrictPreimage cl) := hcl.restrictPreimage_isOpen hZ
      let i : (K b).Paths ≃ₜ cl ⁻¹' Z := Homeomorph.subtype (Homeomorph.refl _) fun γ ↦ (hmem γ).symm
      exact h1.comp i.isQuotientMap
    let c₂ : C((K b).Paths, interior (K b).N × D b) :=
      ⟨(K b).endChart (cov b) (d₀ b), (K b).continuous_endChart (cov b) (d₀ b) hπ⟩
    have hc₂ : IsQuotientMap c₂ := (K b).isQuotientMap_endChart (cov b) (d₀ b) hπ
    have hker (γ γ' : (K b).Paths) : c₁ γ = c₁ γ' ↔ c₂ γ = c₂ γ' := by
      refine Iff.trans ?_ ((K b).endChart_eq_iff (cov b) (d₀ b) (hd b) γ γ').symm
      refine Subtype.ext_iff.trans ?_
      exact ⟨fun h ↦ Quotient.exact (s := S) h, fun h ↦ Quotient.sound (s := S) h⟩
    have f₁ : Function.FactorsThrough c₂ c₁ := fun γ γ' h ↦ (hker γ γ').mp h
    have f₂ : Function.FactorsThrough c₁ c₂ := fun γ γ' h ↦ (hker γ γ').mpr h
    let e₁ := hc₁.lift c₂ f₁
    let e₂ := hc₂.lift c₁ f₂
    have he₁ (γ : (K b).Paths) : e₁ (c₁ γ) = c₂ γ := congrFun (congrArg DFunLike.coe (hc₁.lift_comp c₂ f₁)) γ
    have he₂ (γ : (K b).Paths) : e₂ (c₂ γ) = c₁ γ := congrFun (congrArg DFunLike.coe (hc₂.lift_comp c₁ f₂)) γ
    refine ⟨⟨⟨e₁, e₂, fun z ↦ ?_, fun z ↦ ?_⟩, e₁.continuous, e₂.continuous⟩, fun γ h ↦ he₁ γ⟩
    · obtain ⟨γ, rfl⟩ := hc₁.surjective z
      rw [he₁, he₂]
    · obtain ⟨γ, rfl⟩ := hc₂.surjective z
      rw [he₂, he₁]
  have hrep (b : B) (z : q ⁻¹' (π ⁻¹' interior (K b).N)) : ∃ γ : (K b).Paths, cl γ.1 = z := by
    obtain ⟨⟨z⟩, hz⟩ := z
    have hz' : π (z.1 1) ∈ interior (K b).N := hz
    rw [z.2.1 1] at hz'
    exact ⟨⟨z, hz'⟩, rfl⟩
  refine ⟨Quotient S, inferInstance, q, cl, ?_, ?_, fun _ ↦ rfl, fun _ _ h ↦ Quotient.exact h, fun c ↦ ?_⟩
  · refine fun x ↦ ?_
    let b := π x
    obtain ⟨e, he⟩ := key b
    let s : Set P := π ⁻¹' interior (K b).N
    have hs : IsOpen s := isOpen_interior.preimage hπ
    let ε : s ≃ₜ interior (K b).N × (K b).F :=
      { toFun y := (⟨π y, y.2⟩, ((K b).Θ ⟨y, interior_subset y.2⟩).2)
        invFun z := ⟨((K b).Θ.symm (⟨z.1, interior_subset z.1.2⟩, z.2)).1, by
          have h : π ((K b).Θ.symm (⟨z.1, interior_subset z.1.2⟩, z.2)).1 = z.1 := by
            rw [← (K b).fst_Θ, (K b).Θ.apply_symm_apply]
          change π ((K b).Θ.symm (⟨z.1, interior_subset z.1.2⟩, z.2)).1 ∈ interior (K b).N
          rw [h]
          exact z.1.2⟩
        left_inv y := by
          have h : ((⟨π y, interior_subset y.2⟩ : (K b).N), ((K b).Θ ⟨y, interior_subset y.2⟩).2) = (K b).Θ ⟨y, interior_subset y.2⟩ :=
            Prod.ext (Subtype.ext ((K b).fst_Θ ⟨y, interior_subset y.2⟩).symm) rfl
          refine Subtype.ext ?_
          change ((K b).Θ.symm (⟨π y, _⟩, ((K b).Θ ⟨y, _⟩).2)).1 = _
          rw [h, (K b).Θ.symm_apply_apply]
        right_inv z := by
          refine Prod.ext (Subtype.ext ?_) ?_
          · change π ((K b).Θ.symm _).1 = _
            rw [← (K b).fst_Θ, (K b).Θ.apply_symm_apply]
          · change ((K b).Θ ((K b).Θ.symm _)).2 = _
            rw [(K b).Θ.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h1 : IsCoveringMap (Prod.map id (p b) : interior (K b).N × D b → interior (K b).N × (K b).F) :=
      (IsCoveringMap.id (interior (K b).N)).prodMap (cov b)
    have h2 : IsCoveringMap (ε.symm ∘ (Prod.map id (p b)) ∘ e) := (h1.comp_homeomorph e).homeomorph_comp ε.symm
    have h3 : s.restrictPreimage q = ε.symm ∘ (Prod.map id (p b)) ∘ e := by
      funext z
      obtain ⟨γ, hγ⟩ := hrep b z
      have hz : z = ⟨cl γ.1, by rw [hγ]; exact z.2⟩ := Subtype.ext hγ.symm
      rw [hz, Function.comp_apply, Function.comp_apply, he, Homeomorph.eq_symm_apply]
      refine Prod.ext (Subtype.ext (γ.1.2.1 1)) ?_
      exact ((K b).liftHomotopy_lifts (cov b) (d₀ b) 1 γ).symm
    have h4 : IsCoveringMapOn q s := by
      refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage (f := q) (s := s) hs (hs.preimage hq) ?_
      rw [h3]
      exact h2
    exact h4 x (K b).mem_interior_N
  · intro x
    let b := π x
    obtain ⟨e, he⟩ := key b
    have h1 : (q ⁻¹' {x}) ⊆ (fun d ↦ ((e.symm (⟨b, (K b).mem_interior_N⟩, d)) : Quotient S)) ''
        ((p b) ⁻¹' {((K b).Θ ⟨x, (K b).mem_N⟩).2}) := by
      intro z (hz : q z = x)
      have hz' : z ∈ q ⁻¹' (π ⁻¹' interior (K b).N) := by
        change π (q z) ∈ interior (K b).N
        rw [hz]
        exact (K b).mem_interior_N
      obtain ⟨γ, hγ⟩ := hrep b ⟨z, hz'⟩
      have hγ1 : γ.1.1 1 = x := by
        rw [← hz, show z = cl γ.1 from hγ.symm]
        rfl
      have hγ0 : π (γ.1.1 0) = b := by rw [← γ.1.2.1 1, hγ1]
      refine ⟨(K b).liftHomotopy (cov b) (d₀ b) (1, γ), ?_, ?_⟩
      · change p b _ = _
        refine ((K b).liftHomotopy_lifts (cov b) (d₀ b) 1 γ).trans ?_
        exact congrArg (fun w ↦ ((K b).Θ w).2) (Subtype.ext hγ1)
      · have h2 : e ⟨z, hz'⟩ = (⟨b, (K b).mem_interior_N⟩, (K b).liftHomotopy (cov b) (d₀ b) (1, γ)) := by
          have h3 : (⟨z, hz'⟩ : q ⁻¹' (π ⁻¹' interior (K b).N)) = ⟨cl γ.1, by rw [hγ]; exact hz'⟩ := Subtype.ext hγ.symm
          rw [h3, he]
          exact Prod.ext (Subtype.ext hγ0) rfl
        change ((e.symm _ : q ⁻¹' (π ⁻¹' interior (K b).N)) : Quotient S) = z
        rw [← h2, e.symm_apply_apply]
    exact ((hfin b _).image _).subset h1
  · let b := π (q c)
    obtain ⟨e, he⟩ := key b
    have hc : c ∈ q ⁻¹' (π ⁻¹' interior (K b).N) := (K b).mem_interior_N
    have hZ : IsOpen (q ⁻¹' (π ⁻¹' interior (K b).N)) := (isOpen_interior.preimage hπ).preimage hq
    obtain ⟨A, hA, s, hsc, hs⟩ := (K b).exists_section_endChart (cov b) (d₀ b) (e ⟨c, hc⟩)
    let A' : Set (Quotient S) := (↑) '' (e ⁻¹' A)
    have hA' : A' ∈ 𝓝 c := hZ.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (e.continuous.continuousAt.preimage_mem_nhds hA)
    have hmem (a : A') : (a : Quotient S) ∈ q ⁻¹' (π ⁻¹' interior (K b).N) := by
      obtain ⟨_, ⟨z, -, rfl⟩⟩ := a
      exact z.2
    have hmem' (a : A') : e ⟨a, hmem a⟩ ∈ A := by
      obtain ⟨_, ⟨z, hz, rfl⟩⟩ := a
      exact hz
    refine ⟨A', hA', fun a ↦ (s ⟨e ⟨a, hmem a⟩, hmem' a⟩).1, ?_, fun a ↦ ?_⟩
    · refine continuous_subtype_val.comp (hsc.comp (Continuous.subtype_mk ?_ _))
      exact e.continuous.comp (continuous_subtype_val.subtype_mk _)
    · have hm : cl (s ⟨e ⟨a, hmem a⟩, hmem' a⟩).1 ∈ q ⁻¹' (π ⁻¹' interior (K b).N) := by
        change π ((s ⟨e ⟨a, hmem a⟩, hmem' a⟩).1.1 1) ∈ interior (K b).N
        rw [(s ⟨e ⟨a, hmem a⟩, hmem' a⟩).1.2.1 1]
        exact (s ⟨e ⟨a, hmem a⟩, hmem' a⟩).2
      have h1 := he (s ⟨e ⟨a, hmem a⟩, hmem' a⟩) hm
      rw [hs] at h1
      exact congrArg Subtype.val (e.injective h1)

end SGA.SGA1.ExposeXII.RiemannHigher
