/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.SquarefreeFamily

/-!
# A function that separates the sheets of a covering of a family of punctured planes

Let `Z` be a simply connected space and `h_z` a monic polynomial of degree `n` that depends continuously on `z ∈ Z`. Let `U` be a covering
with `m` sheets of the set of pairs `(z, w)` with `h_z(w) ≠ 0`. Take a pair `(z₀, w₀)` such that `h_{z₀}` is squarefree. Then there is a
function `θ` on `U` that separates the sheets over `(z₀, w₀)`. Near each point over which `h_z` is squarefree, `θ` is a sum of functions
`ι g(τ)`, where `ι` is an integer, `g` is a polynomial, and `τ` is a continuous root of two fixed polynomials in `h_z`, `w` and `τ`. One of
them is monic in `τ` (`exists_sheetSeparation`).

Proof. The covering `U` is trivial on a section of the family far away. A path in a fibre that starts on this section moves the sheets of `U`
to the end of the path. The result depends only on the class of the path in the universal covering `C` of the family of squarefree
polynomials. So a point `c` of `C` numbers the sheets of `U` over the same point. Let `θ(u)` be the sum, over the points `c` of `C`, of the
number of `u` times `g(t(c))`. Here `t` is an integral function on `C`, and `g` is chosen so that only one point `c` counts over `(z₀, w₀)`.
-/

noncomputable section

open Topology Polynomial Set unitInterval

namespace SGA.SGA1.ExposeXII.SheetSeparation

open RiemannHigher SquarefreeFamily

variable {n m : ℕ}

/-- The pairs `(z, w)` such that `w` is not a root of the polynomial of `z`. -/
abbrev Space {Z : Type} (φ : Z → Fin n → ℂ) : Type := {y : Z × ℂ // (poly (φ y.1)).eval y.2 ≠ 0}

variable {Z : Type} [TopologicalSpace Z] {φ : Z → Fin n → ℂ} (hφ : Continuous φ) {U : Type} [TopologicalSpace U] {p : U → Space φ}

/-- The section far away. -/
def farSection : C(Z, Space φ) := ⟨fun z ↦ ⟨(z, far (φ z)), eval_far (φ z)⟩, by
  have := continuous_far (n := n)
  fun_prop⟩

variable (φ) in
/-- The pairs of a point `z` and a path in the fibre of the family over the polynomial of `z`. -/
abbrev PathOver : Type := {q : Z × FibrePath (toBase (n := n)) sec // φ q.1 = (toBase (q.2.1 0)).1}

omit [TopologicalSpace Z] in
lemma eval_path (q : PathOver φ) (t : I) : (poly (φ q.1.1)).eval (q.1.2.1 t).1.2 ≠ 0 := by
  have h1 : toBase (q.1.2.1 t) = toBase (q.1.2.1 0) := q.1.2.2.1 t
  rw [q.2, ← h1]
  exact (q.1.2.1 t).2

/-- The paths, as one homotopy. -/
def pathHomotopy : C(I × PathOver φ, Space φ) :=
  ⟨fun a ↦ ⟨(a.2.1.1, (a.2.1.2.1 a.1).1.2), eval_path a.2 a.1⟩, by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun a : I × PathOver φ ↦ a.2.1.2.1 a.1 := by
      have h1 : Continuous fun a : I × PathOver φ ↦ (a.2.1.2.1, a.1) := by fun_prop
      exact continuous_eval.comp h1
    fun_prop⟩

lemma pathHomotopy_zero (q : PathOver φ) : pathHomotopy (0, q) = farSection hφ q.1.1 := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change (q.1.2.1 0).1.2 = far (φ q.1.1)
  rw [q.2, congrArg (fun y : Total n ↦ y.1.2) q.1.2.2.2]
  rfl

variable (hp : IsCoveringMap p) (s : Fin m → C(Z, U)) (hs : ∀ i z, p (s i z) = farSection hφ z)

/-- The sheet number `i` is moved along the paths. -/
def move (i : Fin m) : C(I × PathOver φ, U) :=
  hp.liftHomotopy pathHomotopy ((s i).comp ⟨fun q : PathOver φ ↦ q.1.1, by fun_prop⟩) fun q ↦
    (pathHomotopy_zero hφ q).trans (hs i q.1.1).symm

lemma proj_move (i : Fin m) (a : I × PathOver φ) : p (move hφ hp s hs i a) = pathHomotopy a :=
  congrFun (hp.liftHomotopy_lifts _ _ _) a

lemma move_zero (i : Fin m) (q : PathOver φ) : move hφ hp s hs i (0, q) = s i q.1.1 := hp.liftHomotopy_zero ..

lemma move_injective (hsi : ∀ z, Function.Injective fun i ↦ s i z) (q : PathOver φ) :
    Function.Injective fun i ↦ move hφ hp s hs i (1, q) := by
  intro i j hij
  refine hsi q.1.1 ?_
  change s i q.1.1 = s j q.1.1
  rw [← move_zero hφ hp s hs, ← move_zero hφ hp s hs j]
  exact hp.eq_of_comp_eq (A := I) (g₁ := fun t ↦ move hφ hp s hs i (t, q)) (g₂ := fun t ↦ move hφ hp s hs j (t, q)) (by fun_prop)
    (by fun_prop) (funext fun t ↦ (proj_move hφ hp s hs i _).trans (proj_move hφ hp s hs j _).symm) 1 hij |> fun h ↦ congrFun h 0

lemma move_surjective (hm : ∀ y, Nonempty (Fin m ≃ p ⁻¹' {y})) (hsi : ∀ z, Function.Injective fun i ↦ s i z) (q : PathOver φ) (u : U)
    (hu : p u = pathHomotopy (1, q)) : ∃ i, move hφ hp s hs i (1, q) = u := by
  obtain ⟨e⟩ := hm (pathHomotopy (1, q))
  let f : Fin m → p ⁻¹' {pathHomotopy (1, q)} := fun i ↦ ⟨move hφ hp s hs i (1, q), proj_move hφ hp s hs i _⟩
  have hf : Function.Injective f := fun i j h ↦ move_injective hφ hp s hs hsi q (congrArg Subtype.val h)
  have hf' : Function.Injective (e.symm ∘ f) := e.symm.injective.comp hf
  obtain ⟨i, hi⟩ := (Finite.surjective_of_injective hf') (e.symm ⟨u, hu⟩)
  exact ⟨i, congrArg Subtype.val (e.symm.injective hi)⟩

lemma move_eq_of_fibreSame (hm : ∀ y, Nonempty (Fin m ≃ p ⁻¹' {y})) (i : Fin m) {q q' : PathOver φ} (hz : q.1.1 = q'.1.1)
    (h : FibreSame sec_toBase m q.1.2 q'.1.2) : move hφ hp s hs i (1, q) = move hφ hp s hs i (1, q') := by
  obtain ⟨⟨z, γ⟩, hq⟩ := q
  obtain ⟨⟨z', γ'⟩, hq'⟩ := q'
  obtain rfl : z = z' := hz
  let b : Base n := toBase (γ.1 0)
  have hb' : toBase (γ'.1 0) = b := Subtype.ext (hq'.symm.trans hq)
  let j : {x : Total n // toBase x = b} → Space φ := fun x ↦ ⟨(z, x.1.1.2), by
    have h1 : φ z = x.1.1.1.1 := hq.trans (congrArg Subtype.val x.2).symm
    change (poly (φ z)).eval x.1.1.2 ≠ 0
    rw [h1]
    exact x.1.2⟩
  have hj : Continuous j := by fun_prop
  obtain ⟨e⟩ := hm (j ⟨sec b, rfl⟩)
  let Γ (q : PathOver φ) (hz : q.1.1 = z) (hb : ∀ t, toBase (q.1.2.1 t) = b) : C(I, j.Pullback p) :=
    ⟨fun t ↦ ⟨(⟨q.1.2.1 t, hb t⟩, move hφ hp s hs i (t, q)), by
      refine Eq.trans ?_ (proj_move hφ hp s hs i (t, q)).symm
      exact Subtype.ext (Prod.ext hz.symm rfl)⟩, by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun t ↦ q.1.2.1 t := q.1.2.1.continuous
      fun_prop⟩
  have key := h.2 b (j.Pullback p) inferInstance Function.Pullback.fst (hp.pullbackFst hj)
    ⟨e.trans (Function.Pullback.fstPreimageEquiv p j ⟨sec b, rfl⟩).symm⟩ (Γ ⟨(z, γ), hq⟩ rfl fun t ↦ γ.2.1 t)
    (Γ ⟨(z, γ'), hq'⟩ rfl fun t ↦ (γ'.2.1 t).trans hb') (fun _ ↦ rfl) (fun _ ↦ rfl) (by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change γ.1 0 = γ'.1 0
        rw [γ.2.2, γ'.2.2, hb']
      · exact (move_zero hφ hp s hs i _).trans (move_zero hφ hp s hs i ⟨(z, γ'), hq'⟩).symm)
  exact congrArg (fun a : j.Pullback p ↦ a.1.2) key

/-- **A function that separates the sheets of a covering of a family of punctured planes.** -/
theorem exists_sheetSeparation [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] (hm : ∀ y, Nonempty (Fin m ≃ p ⁻¹' {y}))
    (hp : IsCoveringMap p) (hφ : Continuous φ) (y₀ : Space φ) (hy₀ : (poly (φ y₀.1.1)).Separable) :
    ∃ (R₀ R₁ : (MvPolynomial (Fin n) ℂ)[X][X]) (g : ℂ[X]) (K : ℕ) (θ : U → ℂ), R₀.Monic ∧
      (R₁.map (ev (φ y₀.1.1, y₀.1.2))).Separable ∧ (R₁.map (ev (φ y₀.1.1, y₀.1.2))).natDegree = R₁.natDegree ∧
      Set.InjOn θ (p ⁻¹' {y₀}) ∧
      ∀ u, (poly (φ (p u).1.1)).Separable → ∃ A ∈ 𝓝 u, ∃ (k : ℕ) (τ : Fin k → A → ℂ) (ι : Fin k → ℕ), k ≤ K ∧ (∀ j, ι j ≤ m) ∧
        (∀ j, Continuous (τ j)) ∧ ∀ a : A, (∀ j, R₀.eval₂ (ev (φ (p a).1.1, (p a).1.2)) (τ j a) = 0) ∧
          (∀ j, R₁.eval₂ (ev (φ (p a).1.1, (p a).1.2)) (τ j a) = 0) ∧ θ a = ∑ j, (ι j : ℂ) * g.eval (τ j a) := by
  classical
  let e₀ : Total n := ⟨(⟨φ y₀.1.1, hy₀⟩, y₀.1.2), y₀.2⟩
  obtain ⟨W⟩ := nonempty_universalCovering n m e₀
  let _ : TopologicalSpace W.space := W.top
  -- the sheets far away
  obtain ⟨ν⟩ := hm (farSection hφ y₀.1.1)
  choose s hs₀ hs using fun i ↦ (hp.existsUnique_continuousMap_lifts (farSection hφ) y₀.1.1 (ν i) (ν i).2).exists
  have hs' (i : Fin m) (z : Z) : p (s i z) = farSection hφ z := congrFun (hs i) z
  have hsi (z : Z) : Function.Injective fun i ↦ s i z := fun i j hij ↦ by
    have h1 := hp.eq_of_comp_eq (s i).continuous (s j).continuous ((hs i).trans (hs j).symm) z hij
    have h2 : (ν i : U) = ν j := by rw [← hs₀, ← hs₀, h1]
    exact ν.injective (Subtype.ext h2)
  let X := move hφ hp s hs'
  -- the point of the family below a point of `U`
  let O : Set U := {u | (poly (φ (p u).1.1)).Separable}
  have hO : IsOpen O := isOpen_separable.preimage (hφ.comp (continuous_fst.comp (continuous_subtype_val.comp hp.continuous)))
  let pt : O → Total n := fun u ↦ ⟨(⟨φ (p u).1.1, u.2⟩, (p u).1.2), (p u).2⟩
  have hpt : Continuous pt := by
    have h1 := hp.continuous
    fun_prop
  have hover (u : U) (hu : u ∈ O) (γ : FibrePath (toBase (n := n)) sec) (hγ : W.proj (W.cl γ) = pt ⟨u, hu⟩) :
      φ (p u).1.1 = (toBase (γ.1 0)).1 := by
    rw [← γ.2.1 1, ← W.proj_cl, hγ]
  have hend (u : U) (γ : FibrePath (toBase (n := n)) sec) (hu : u ∈ O) (hγ : W.proj (W.cl γ) = pt ⟨u, hu⟩)
      (hq : φ (p u).1.1 = (toBase (γ.1 0)).1) : p u = pathHomotopy (1, (⟨((p u).1.1, γ), hq⟩ : PathOver φ)) := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change (p u).1.2 = (γ.1 1).1.2
    rw [← W.proj_cl, hγ]
  -- the number of a sheet
  let num (c : W.space) (u : U) : ℕ :=
    if h : ∃ (i : Fin m) (γ : FibrePath (toBase (n := n)) sec) (hq : φ (p u).1.1 = (toBase (γ.1 0)).1),
      W.cl γ = c ∧ X i (1, ⟨((p u).1.1, γ), hq⟩) = u then (h.choose : ℕ) else 0
  have hnum (c : W.space) (u : U) (i : Fin m) (γ : FibrePath (toBase (n := n)) sec) (hq : φ (p u).1.1 = (toBase (γ.1 0)).1)
      (hc : W.cl γ = c) (hu : X i (1, ⟨((p u).1.1, γ), hq⟩) = u) : num c u = i := by
    have h : ∃ (i : Fin m) (γ : FibrePath (toBase (n := n)) sec) (hq : φ (p u).1.1 = (toBase (γ.1 0)).1),
      W.cl γ = c ∧ X i (1, ⟨((p u).1.1, γ), hq⟩) = u := ⟨i, γ, hq, hc, hu⟩
    have h1 : num c u = h.choose := dite_eq_left h
    obtain ⟨γ', hq', hc', hu'⟩ := h.choose_spec
    rw [h1]
    have h2 : X h.choose (1, ⟨((p u).1.1, γ), hq⟩) = X h.choose (1, ⟨((p u).1.1, γ'), hq'⟩) :=
      move_eq_of_fibreSame hφ hp s hs' hm _ rfl (W.fibreSame _ _ (hc.trans hc'.symm))
    exact congrArg Fin.val (move_injective hφ hp s hs' hsi ⟨((p u).1.1, γ), hq⟩ (h2.trans (hu'.trans hu.symm)))
  have hnum' (c : W.space) (u : U) : num c u ≤ m := by
    by_cases h : ∃ (i : Fin m) (γ : FibrePath (toBase (n := n)) sec) (hq : φ (p u).1.1 = (toBase (γ.1 0)).1),
      W.cl γ = c ∧ X i (1, ⟨((p u).1.1, γ), hq⟩) = u
    · exact (dite_eq_left h).trans_le h.choose.2.le
    · exact (dite_eq_right h).trans_le (Nat.zero_le m)
  -- a point of the covering over the given point
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ : FibrePath (toBase (n := n)) sec, γ.1 1 = e₀ := by
    have hroots : {x : ℂ | (poly (φ y₀.1.1)).IsRoot x}.Finite := finite_setOfPred_isRoot (monic_poly _).ne_zero
    have hpc : PathConnectedSpace ({x : ℂ | (poly (toBase e₀).1).IsRoot x}ᶜ : Set ℂ) :=
      isPathConnected_iff_pathConnectedSpace.mp (hroots.countable.isPathConnected_compl_of_one_lt_rank (by
        rw [Complex.rank_real_complex]
        exact Cardinal.one_lt_two))
    let e := fibreHomeo (toBase e₀)
    let δ : Path (e.symm ⟨sec (toBase e₀), rfl⟩) (e.symm ⟨e₀, rfl⟩) := PathConnectedSpace.somePath _ _
    refine ⟨⟨⟨fun t ↦ (e (δ t)).1, by fun_prop⟩, fun t ↦ (e (δ t)).2.trans (e (δ 0)).2.symm, ?_⟩, ?_⟩
    · change (e (δ 0)).1 = sec (toBase (e (δ 0)).1)
      rw [δ.source, e.apply_symm_apply]
      rfl
    · change (e (δ 1)).1 = e₀
      rw [δ.target, e.apply_symm_apply]
  let c₀ := W.cl γ₀
  have hc₀ : W.proj c₀ = e₀ := (W.proj_cl γ₀).trans hγ₀
  let g : ℂ[X] := Lagrange.interpolate (W.finite e₀).toFinset W.t fun c ↦ if c = c₀ then 1 else 0
  have hg (c : W.space) (hc : W.proj c = e₀) : g.eval (W.t c) = if c = c₀ then 1 else 0 :=
    Lagrange.eval_interpolate_at_node _ (by
      intro a ha b hb hab
      exact W.injOn ((W.finite e₀).mem_toFinset.mp ha) ((W.finite e₀).mem_toFinset.mp hb) hab)
      ((W.finite e₀).mem_toFinset.mpr hc)
  let θ (u : U) : ℂ := if hu : u ∈ O then ∑ c ∈ (W.finite (pt ⟨u, hu⟩)).toFinset, (num c u : ℂ) * g.eval (W.t c) else 0
  refine ⟨W.R₀, W.R₁, g, W.K, θ, W.monic, W.separable, W.natDegree, ?_, ?_⟩
  · -- `θ` separates the sheets over the given point
    have hval (u : U) (hu : p u = y₀) : ∃ i : Fin m, θ u = (i : ℕ) ∧ u = X i (1, ⟨(y₀.1.1, γ₀), by rw [← γ₀.2.1 1, hγ₀]⟩) := by
      subst hu
      have hO' : u ∈ O := hy₀
      have hpt' : pt ⟨u, hO'⟩ = e₀ := rfl
      have hq : φ (p u).1.1 = (toBase (γ₀.1 0)).1 := by rw [← γ₀.2.1 1, hγ₀]
      obtain ⟨i, hi⟩ := move_surjective hφ hp s hs' hm hsi ⟨((p u).1.1, γ₀), hq⟩ u (hend u γ₀ hO' hc₀ hq)
      refine ⟨i, ?_, hi.symm⟩
      have h1 : θ u = ∑ c ∈ (W.finite e₀).toFinset, (num c u : ℂ) * g.eval (W.t c) := dite_eq_left hO'
      rw [h1, Finset.sum_eq_single c₀]
      · rw [hg c₀ hc₀, ite_eq_left rfl, mul_one, hnum c₀ u i γ₀ hq rfl hi]
      · intro c hc hne
        rw [hg c ((W.finite e₀).mem_toFinset.mp hc), ite_eq_right hne, mul_zero]
      · intro h
        exact (h ((W.finite e₀).mem_toFinset.mpr hc₀)).elim
    intro u hu u' hu' h
    obtain ⟨i, hi, hiu⟩ := hval u hu
    obtain ⟨j, hj, hju⟩ := hval u' hu'
    have h1 : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by rw [← hi, ← hj]; exact h
    have h2 : i = j := Fin.ext (Nat.cast_injective h1)
    rw [hiu, hju, h2]
  · -- the local form of `θ`
    intro u₁ hu₁
    let x₁ : O := ⟨u₁, hu₁⟩
    let e₁ := pt x₁
    obtain ⟨hdisc, V, he₁V, hV, hpV, H, hH⟩ := W.isCoveringMap e₁
    have : Fintype (W.proj ⁻¹' {e₁}) := (W.finite e₁).fintype
    let F := W.proj ⁻¹' {e₁}
    let ξ : F → V → W.space := fun c e ↦ (H.symm (e, c)).1
    have hξc (c : F) : Continuous (ξ c) := by fun_prop
    have hξ (c : F) (e : V) : W.proj (ξ c e) = e := by
      have h1 := hH (H.symm (e, c))
      rw [H.apply_symm_apply] at h1
      exact h1.symm
    have hξi (e : V) : Function.Injective fun c ↦ ξ c e := fun c c' h ↦ by
      have h1 := H.symm.injective (Subtype.ext h)
      exact congrArg Prod.snd h1
    have hξs (e : V) (c : W.space) (hc : W.proj c = e) : ∃ c', ξ c' e = c := by
      have hcV : c ∈ W.proj ⁻¹' V := by
        change W.proj c ∈ V
        rw [hc]
        exact e.2
      refine ⟨(H ⟨c, hcV⟩).2, ?_⟩
      have h1 : (e, (H ⟨c, hcV⟩).2) = H ⟨c, hcV⟩ := Prod.ext (Subtype.ext ((hH ⟨c, hcV⟩).trans hc).symm) rfl
      change (H.symm (e, (H ⟨c, hcV⟩).2)).1 = c
      rw [h1, H.symm_apply_apply]
    choose A' hA' r' hr' hcl' using fun c : F ↦ W.exists_section (ξ c ⟨e₁, he₁V⟩)
    let Ao (c : F) : Set W.space := interior (A' c)
    let r (c : F) (a : Ao c) : FibrePath (toBase (n := n)) sec := r' c ⟨a, interior_subset a.2⟩
    have hr (c : F) : Continuous (r c) := (hr' c).comp (Continuous.subtype_mk continuous_subtype_val _)
    have hcl (c : F) (a : Ao c) : W.cl (r c a) = a := hcl' c _
    -- the open set on which everything is defined
    let V₁ : Set V := ⋂ c : F, ξ c ⁻¹' Ao c
    have hV₁ : IsOpen V₁ := isOpen_iInter_of_finite fun c ↦ isOpen_interior.preimage (hξc c)
    let S : Set O := pt ⁻¹' ((↑) '' V₁)
    have hS : IsOpen S := ((hV.isOpenMap_subtype_val _ hV₁)).preimage hpt
    have hSV (a : S) : pt a.1 ∈ V := by
      obtain ⟨v, -, hv⟩ := a.2
      rw [← hv]
      exact v.2
    have hSA (a : S) (c : F) : ξ c ⟨pt a.1, hSV a⟩ ∈ Ao c := by
      obtain ⟨v, hv1, hv⟩ := a.2
      have h1 : (⟨pt a.1, hSV a⟩ : V) = v := Subtype.ext hv.symm
      rw [h1]
      exact mem_iInter.mp hv1 c
    let f (c : F) (a : S) : W.space := ξ c ⟨pt a.1, hSV a⟩
    have hf (c : F) : Continuous (f c) := (hξc c).comp (Continuous.subtype_mk (hpt.comp continuous_subtype_val) _)
    have hfp (c : F) (a : S) : W.proj (f c a) = pt a.1 := hξ c _
    let γ (c : F) (a : S) : FibrePath (toBase (n := n)) sec := r c ⟨f c a, hSA a c⟩
    have hγ (c : F) : Continuous (γ c) := (hr c).comp (Continuous.subtype_mk (hf c) _)
    have hγcl (c : F) (a : S) : W.cl (γ c a) = f c a := hcl c _
    have hγq (c : F) (a : S) : φ (p a.1.1).1.1 = (toBase ((γ c a).1 0)).1 :=
      hover a.1.1 a.1.2 _ ((congrArg W.proj (hγcl c a)).trans (hfp c a))
    let q (c : F) (a : S) : PathOver φ := ⟨((p a.1.1).1.1, γ c a), hγq c a⟩
    have hq (c : F) : Continuous (q c) := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ (hγ c)) _
      exact continuous_fst.comp (continuous_subtype_val.comp (hp.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
    have hqe (c : F) (a : S) : p a.1.1 = pathHomotopy (1, q c a) :=
      hend a.1.1 (γ c a) a.1.2 ((congrArg W.proj (hγcl c a)).trans (hfp c a)) (hγq c a)
    have hx₁S : x₁ ∈ S := ⟨⟨e₁, he₁V⟩, mem_iInter.mpr fun c ↦ mem_interior_iff_mem_nhds.mpr (hA' c), rfl⟩
    choose i hi using fun c : F ↦ move_surjective hφ hp s hs' hm hsi (q c ⟨x₁, hx₁S⟩) u₁ (hqe c ⟨x₁, hx₁S⟩)
    -- the set where the numbers do not change
    let L : Set S := ⋂ c : F, {a | X (i c) (1, q c a) = a.1.1}
    have hL : IsOpen L := isOpen_iInter_of_finite fun c ↦ by
      refine hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus ?_ ?_ (funext fun a ↦ ?_)
      · exact (X (i c)).continuous.comp (continuous_const.prodMk (hq c))
      · exact continuous_subtype_val.comp continuous_subtype_val
      · exact (proj_move hφ hp s hs' (i c) (1, q c a)).trans (hqe c a).symm
    let A : Set U := (↑) '' ((↑) '' L : Set O)
    have hA : A ∈ 𝓝 u₁ := by
      refine (hO.isOpenMap_subtype_val _ (hS.isOpenMap_subtype_val _ hL)).mem_nhds ⟨x₁, ⟨⟨x₁, hx₁S⟩, ?_, rfl⟩, rfl⟩
      exact mem_iInter.mpr fun c ↦ hi c
    have hAO (a : A) : (a : U) ∈ O := by
      obtain ⟨_, ⟨b, -, rfl⟩⟩ := a
      exact b.2
    have hAS (a : A) : (⟨a, hAO a⟩ : O) ∈ S := by
      obtain ⟨_, ⟨b, ⟨b', -, rfl⟩, rfl⟩⟩ := a
      exact b'.2
    let lift (a : A) : S := ⟨⟨a, hAO a⟩, hAS a⟩
    have hlift : Continuous lift := by fun_prop
    have hAL (a : A) : lift a ∈ L := by
      obtain ⟨_, ⟨b, ⟨b', hb', rfl⟩, rfl⟩⟩ := a
      exact hb'
    let k := Fintype.card F
    let ε : Fin k ≃ F := (Fintype.equivFin F).symm
    refine ⟨A, hA, k, fun j a ↦ W.t (f (ε j) (lift a)), fun j ↦ i (ε j), ?_, fun j ↦ (i (ε j)).2.le,
      fun j ↦ W.continuous_t.comp ((hf _).comp hlift), fun a ↦ ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩⟩
    · have h1 := W.card_le e₁
      rwa [Nat.card_eq_fintype_card] at h1
    · have h1 := W.root₀ (f (ε j) (lift a))
      rw [hfp] at h1
      exact h1
    · have h1 := W.root₁ (f (ε j) (lift a))
      rw [hfp] at h1
      exact h1
    · have h1 : θ a = ∑ c ∈ (W.finite (pt ⟨a, hAO a⟩)).toFinset, (num c a : ℂ) * g.eval (W.t c) := dite_eq_left (hAO a)
      have h2 : (W.finite (pt ⟨a, hAO a⟩)).toFinset = Finset.univ.image fun j : Fin k ↦ f (ε j) (lift a) := by
        ext c
        rw [Set.Finite.mem_toFinset, Finset.mem_image]
        constructor
        · intro hc
          obtain ⟨c', hc'⟩ := hξs ⟨pt ⟨a, hAO a⟩, hSV (lift a)⟩ c hc
          exact ⟨ε.symm c', Finset.mem_univ _, by rw [ε.apply_symm_apply]; exact hc'⟩
        · rintro ⟨j, -, rfl⟩
          exact hfp _ _
      rw [h1, h2, Finset.sum_image (fun j _ j' _ h ↦ ε.injective (hξi ⟨pt ⟨a, hAO a⟩, hSV (lift a)⟩ h))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hnum (f (ε j) (lift a)) a (i (ε j)) (γ (ε j) (lift a)) (hγq (ε j) (lift a)) (hγcl _ _) (mem_iInter.mp (hAL a) (ε j))]

end SGA.SGA1.ExposeXII.SheetSeparation
