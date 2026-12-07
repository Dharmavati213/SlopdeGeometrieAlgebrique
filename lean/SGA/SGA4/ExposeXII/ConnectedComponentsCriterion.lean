/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic

/-!
# SGA 4, Exposé XII, 5.6: constant sheaves and connected components

Let `f : X₀ → X` be a continuous map, for example the inclusion of a subscheme, and `T` a set with at least
two elements. The sections of the constant sheaf `T` are the locally constant functions to `T`.

* If `X₀` is compact or `T` is finite, then restriction of locally constant functions is bijective if and
  only if restriction of open and closed subsets is bijective
  (`bijective_locallyConstant_iff`).
* If `X₀` has finitely many connected components, this is so if and only if `f` gives a bijection between
  the sets of connected components (`bijective_clopen_iff_connectedComponents`).

SGA leaves out "`X₀` is compact or `T` is finite" in the first statement. In 5.5, where it is used, `X₀` is
quasi-compact. Without it the statement is false: take for `X₀` the natural numbers, for `X` their
Stone–Čech compactification, and `T = ℕ` (`exists_clopen_bijective_not_locallyConstant_bijective`).
-/

universe u v w

namespace SGA.SGA4.ExposeXII

variable {X₀ : Type u} {X : Type v} [TopologicalSpace X₀] [TopologicalSpace X]

/-- The map from the open and closed subsets of `X` to those of `X₀`. -/
def clopenPreimage (f : C(X₀, X)) (U : {U : Set X // IsClopen U}) : {U : Set X₀ // IsClopen U} :=
  ⟨f ⁻¹' U.1, U.2.preimage f.continuous⟩

theorem clopen_ext {f : C(X₀, X)} (h : Function.Injective (clopenPreimage f)) {U V : Set X}
    (hU : IsClopen U) (hV : IsClopen V) (hUV : f ⁻¹' U = f ⁻¹' V) : U = V :=
  congrArg Subtype.val (@h ⟨U, hU⟩ ⟨V, hV⟩ (Subtype.ext hUV))

open Classical in
/-- The function that is `a` on an open and closed subset and `b` elsewhere. -/
noncomputable def clopenFunction {T : Type w} (a b : T) {U : Set X} (hU : IsClopen U) :
    LocallyConstant X T where
  toFun x := if x ∈ U then a else b
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      rw [if_pos hx, if_pos hy]
    · filter_upwards [hU.compl.isOpen.mem_nhds hx] with y hy
      rw [if_neg hx, if_neg hy]

theorem clopenFunction_of_mem {T : Type w} (a b : T) {U : Set X} (hU : IsClopen U) {x : X} (hx : x ∈ U) :
    clopenFunction a b hU x = a := if_pos hx

theorem clopenFunction_of_notMem {T : Type w} (a b : T) {U : Set X} (hU : IsClopen U) {x : X}
    (hx : x ∉ U) : clopenFunction a b hU x = b := if_neg hx

theorem clopenFunction_eq_iff {T : Type w} {a b : T} (hab : a ≠ b) {U : Set X} (hU : IsClopen U)
    {x : X} : clopenFunction a b hU x = a ↔ x ∈ U := by
  refine ⟨fun h => ?_, clopenFunction_of_mem a b hU⟩
  by_contra hx
  exact hab (h.symm.trans (clopenFunction_of_notMem a b hU hx))

/-- XII.5.6, first statement, "only if": `T` has at least two elements. -/
theorem bijective_clopen_of_locallyConstant (f : C(X₀, X)) (T : Type w) [Nontrivial T]
    (h : Function.Bijective (LocallyConstant.comap f : LocallyConstant X T → LocallyConstant X₀ T)) :
    Function.Bijective (clopenPreimage f) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  constructor
  · rintro ⟨U, hU⟩ ⟨V, hV⟩ hUV
    have hUV' : f ⁻¹' U = f ⁻¹' V := congrArg Subtype.val hUV
    have e : clopenFunction a b hU = clopenFunction a b hV := by
      refine h.1 (LocallyConstant.ext fun x => ?_)
      have hx : f x ∈ U ↔ f x ∈ V := by
        rw [← Set.mem_preimage, hUV', Set.mem_preimage]
      change clopenFunction a b hU (f x) = clopenFunction a b hV (f x)
      by_cases h₁ : f x ∈ U
      · rw [clopenFunction_of_mem _ _ _ h₁, clopenFunction_of_mem _ _ _ (hx.1 h₁)]
      · rw [clopenFunction_of_notMem _ _ _ h₁, clopenFunction_of_notMem _ _ _ (mt hx.2 h₁)]
    refine Subtype.ext (Set.ext fun x => ?_)
    have hx : clopenFunction a b hU x = clopenFunction a b hV x :=
      congrArg (fun φ : LocallyConstant X T => φ x) e
    rw [← clopenFunction_eq_iff hab hU, ← clopenFunction_eq_iff hab hV, hx]
  · rintro ⟨U, hU⟩
    obtain ⟨φ, hφ⟩ := h.2 (clopenFunction a b hU)
    refine ⟨⟨φ ⁻¹' {a}, φ.isLocallyConstant.isClopen_fiber a⟩, Subtype.ext (Set.ext fun x => ?_)⟩
    have hx : φ (f x) = clopenFunction a b hU x := congrArg (fun ψ : LocallyConstant X₀ T => ψ x) hφ
    change φ (f x) = a ↔ x ∈ U
    rw [hx, clopenFunction_eq_iff hab hU]

/-- XII.5.6, first statement, "if": a locally constant function on `X₀` with finitely many values
extends. -/
theorem bijective_locallyConstant_of_clopen (f : C(X₀, X)) (T : Type w)
    (h : Function.Bijective (clopenPreimage f))
    (hfin : ∀ φ : LocallyConstant X₀ T, (Set.range φ).Finite) :
    Function.Bijective (LocallyConstant.comap f : LocallyConstant X T → LocallyConstant X₀ T) := by
  constructor
  · intro φ ψ hφψ
    refine LocallyConstant.ext fun x => ?_
    have e : (φ ⁻¹' {φ x} : Set X) = ψ ⁻¹' {φ x} :=
      clopen_ext h.1 (φ.isLocallyConstant.isClopen_fiber (φ x))
        (ψ.isLocallyConstant.isClopen_fiber (φ x)) (Set.ext fun y => by
          have hy : φ (f y) = ψ (f y) := congrArg (fun χ : LocallyConstant X₀ T => χ y) hφψ
          change φ (f y) = φ x ↔ ψ (f y) = φ x
          rw [hy])
    have hx : x ∈ (φ ⁻¹' {φ x} : Set X) := rfl
    rw [e] at hx
    exact Eq.symm hx
  · intro φ
    have hF := hfin φ
    -- the open and closed subsets that extend the fibres of `φ`
    choose U hU using fun t : T => h.2 ⟨φ ⁻¹' {t}, φ.isLocallyConstant.isClopen_fiber t⟩
    have hU' : ∀ t, f ⁻¹' (U t).1 = φ ⁻¹' {t} := fun t => congrArg Subtype.val (hU t)
    have hdisj : ∀ s t, s ≠ t → (U s).1 ∩ (U t).1 = ∅ := fun s t hst => by
      refine clopen_ext h.1 ((U s).2.inter (U t).2) isClopen_empty ?_
      rw [Set.preimage_inter, hU', hU', Set.preimage_empty]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl h'
      exact hst h'
    have hcover : (⋃ t ∈ Set.range φ, (U t).1) = Set.univ := by
      refine clopen_ext h.1 (hF.isClopen_biUnion fun t _ => (U t).2) isClopen_univ ?_
      rw [Set.preimage_iUnion₂, Set.preimage_univ]
      refine Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2 ⟨φ x, ⟨x, rfl⟩, ?_⟩
      rw [hU']
      rfl
    have hex : ∀ x : X, ∃ t, x ∈ (U t).1 := fun x => by
      have hx : x ∈ ⋃ t ∈ Set.range φ, (U t).1 := hcover ▸ Set.mem_univ x
      obtain ⟨t, _, ht⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨t, ht⟩
    choose g hg using hex
    have huniq : ∀ x t, x ∈ (U t).1 → g x = t := fun x t ht => by
      by_contra hne
      have : x ∈ (U (g x)).1 ∩ (U t).1 := ⟨hg x, ht⟩
      rw [hdisj _ _ hne] at this
      exact this
    refine ⟨⟨g, ?_⟩, LocallyConstant.ext fun x => ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [(U (g x)).2.isOpen.mem_nhds (hg x)] with y hy
      exact huniq y _ hy
    · refine huniq (f x) (φ x) ?_
      have : x ∈ f ⁻¹' (U (φ x)).1 := by
        rw [hU']
        rfl
      exact this

/-- XII.5.6, first statement: let `T` have at least two elements, and suppose that `X₀` is compact or `T`
is finite (SGA leaves this out, see the top of the file). The locally constant functions to `T` on `X` and
on `X₀` are the same, if and only if the open and closed subsets of `X` and of `X₀` are the same. -/
theorem bijective_locallyConstant_iff (f : C(X₀, X)) (T : Type w) [Nontrivial T]
    (hT : CompactSpace X₀ ∨ Finite T) :
    Function.Bijective (LocallyConstant.comap f : LocallyConstant X T → LocallyConstant X₀ T) ↔
      Function.Bijective (clopenPreimage f) := by
  refine ⟨bijective_clopen_of_locallyConstant f T, fun h =>
    bijective_locallyConstant_of_clopen f T h fun φ => ?_⟩
  rcases hT with _ | _
  · exact φ.range_finite
  · exact Set.toFinite _

/-! ### Connected components -/

/-- If a space has finitely many open and closed subsets, its connected components are open. -/
theorem isClopen_connectedComponent_of_finite_clopens (h : Finite {U : Set X // IsClopen U}) (x : X) :
    IsClopen (connectedComponent x) := by
  -- the smallest open and closed subset that contains `x`
  let V : Set X := ⋂ U : {U : {U : Set X // IsClopen U} // x ∈ U.1}, U.1.1
  have hV : IsClopen V := isClopen_iInter_of_finite fun U => U.1.2
  have hx : x ∈ V := Set.mem_iInter.2 fun U => U.2
  have hmin : ∀ W : Set X, IsClopen W → x ∈ W → V ⊆ W := fun W hW hxW =>
    Set.iInter_subset (fun U : {U : {U : Set X // IsClopen U} // x ∈ U.1} => U.1.1) ⟨⟨W, hW⟩, hxW⟩
  have hconn : IsPreconnected V := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hV.isClosed]
    intro u v hu hv huv hdisj
    have hd : Disjoint (V ∩ u) (V ∩ v) := hdisj.mono Set.inter_subset_right Set.inter_subset_right
    have hcu : V ∩ u = V ∩ vᶜ := by
      ext y
      refine ⟨fun hy => ⟨hy.1, fun hyv => Set.disjoint_left.1 hdisj hy.2 hyv⟩, fun hy =>
        ⟨hy.1, (huv hy.1).resolve_right hy.2⟩⟩
    have hcv : V ∩ v = V ∩ uᶜ := by
      ext y
      refine ⟨fun hy => ⟨hy.1, fun hyu => Set.disjoint_left.1 hdisj hyu hy.2⟩, fun hy =>
        ⟨hy.1, (huv hy.1).resolve_left hy.2⟩⟩
    have hou : IsClopen (V ∩ u) := ⟨hV.isClosed.inter hu, by
      rw [hcu]
      exact hV.isOpen.inter hv.isOpen_compl⟩
    have hov : IsClopen (V ∩ v) := ⟨hV.isClosed.inter hv, by
      rw [hcv]
      exact hV.isOpen.inter hu.isOpen_compl⟩
    rcases huv hx with hxu | hxv
    · exact Or.inl ((hmin _ hou ⟨hx, hxu⟩).trans Set.inter_subset_right)
    · exact Or.inr ((hmin _ hov ⟨hx, hxv⟩).trans Set.inter_subset_right)
  have e : connectedComponent x = V :=
    Set.Subset.antisymm (hV.connectedComponent_subset hx) (hconn.subset_connectedComponent hx)
  rw [e]
  exact hV

/-- If a space has finitely many connected components, they are open. -/
theorem isClopen_connectedComponent_of_finite_components (h : Finite (ConnectedComponents X)) (x : X) :
    IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent, ?_⟩
  have e : (connectedComponent x)ᶜ = ⋃ c : {c : ConnectedComponents X // c ≠ (x : ConnectedComponents X)},
      ((↑) : X → ConnectedComponents X) ⁻¹' {c.1} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      refine ⟨⟨(y : ConnectedComponents X), fun hyx => hy ?_⟩, rfl⟩
      rw [ConnectedComponents.coe_eq_coe] at hyx
      rw [← hyx]
      exact mem_connectedComponent
    · rintro ⟨c, hc⟩ hy
      refine c.2 ?_
      rw [← hc, ConnectedComponents.coe_eq_coe]
      exact (connectedComponent_eq hy).symm
  rw [← isClosed_compl_iff, e]
  refine isClosed_iUnion_of_finite fun c => ?_
  obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe c.1
  rw [← hy, connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

/-- XII.5.6, second statement: if `X₀` has finitely many connected components, then the open and closed
subsets of `X` and of `X₀` are the same if and only if `f` gives a bijection between the connected
components. -/
theorem bijective_clopen_iff_connectedComponents (f : C(X₀, X)) [hfin : Finite (ConnectedComponents X₀)] :
    Function.Bijective (clopenPreimage f) ↔
      Function.Bijective f.continuous.connectedComponentsMap := by
  have hop₀ := isClopen_connectedComponent_of_finite_components hfin
  constructor
  · intro h
    -- `X` has finitely many open and closed subsets
    have hinj : Function.Injective fun U : {U : Set X₀ // IsClopen U} =>
        ((↑) : X₀ → ConnectedComponents X₀) '' U.1 := by
      rintro ⟨U, hU⟩ ⟨V, hV⟩ hUV
      have key : ∀ (A B : Set X₀), IsClopen B → ((↑) : X₀ → ConnectedComponents X₀) '' A ⊆
          ((↑) : X₀ → ConnectedComponents X₀) '' B → A ⊆ B := fun A B hB hAB a ha => by
        obtain ⟨b, hb, hab⟩ := hAB ⟨a, ha, rfl⟩
        rw [ConnectedComponents.coe_eq_coe] at hab
        have := hB.connectedComponent_subset hb
        rw [hab] at this
        exact this mem_connectedComponent
      exact Subtype.ext (Set.Subset.antisymm (key U V hV hUV.le) (key V U hU hUV.ge))
    have hf₀ : Finite {U : Set X₀ // IsClopen U} := Finite.of_injective _ hinj
    have hfX : Finite {U : Set X // IsClopen U} := Finite.of_injective _ h.1
    have hop := isClopen_connectedComponent_of_finite_clopens hfX
    constructor
    · intro c d hcd
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
      obtain ⟨⟨U, hU⟩, hUx⟩ := h.2 ⟨connectedComponent x, hop₀ x⟩
      have hUx' : f ⁻¹' U = connectedComponent x := congrArg Subtype.val hUx
      have hfx : f x ∈ U := by
        have : x ∈ f ⁻¹' U := by
          rw [hUx']
          exact mem_connectedComponent
        exact this
      have hcd' : connectedComponent (f x) = connectedComponent (f y) :=
        ConnectedComponents.coe_eq_coe.1 hcd
      have hfy : y ∈ f ⁻¹' U := by
        have h₁ := hU.connectedComponent_subset hfx
        rw [hcd'] at h₁
        exact h₁ mem_connectedComponent
      rw [hUx'] at hfy
      rw [ConnectedComponents.coe_eq_coe]
      exact connectedComponent_eq hfy
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      by_contra hne
      have hemp : connectedComponent x = ∅ := by
        refine clopen_ext h.1 (hop x) isClopen_empty ?_
        rw [Set.preimage_empty, Set.eq_empty_iff_forall_notMem]
        intro y hy
        refine hne ⟨(y : ConnectedComponents X₀), ?_⟩
        change ((f y : X) : ConnectedComponents X) = x
        rw [ConnectedComponents.coe_eq_coe]
        exact (connectedComponent_eq hy).symm
      have hx : x ∈ connectedComponent x := mem_connectedComponent
      rw [hemp] at hx
      exact hx
  · intro h
    have hfX : Finite (ConnectedComponents X) := Finite.of_surjective _ h.2
    have hop := isClopen_connectedComponent_of_finite_components hfX
    constructor
    · rintro ⟨U, hU⟩ ⟨V, hV⟩ hUV
      have hUV' : f ⁻¹' U = f ⁻¹' V := congrArg Subtype.val hUV
      have key : ∀ A B : Set X, IsClopen A → IsClopen B → f ⁻¹' A ⊆ f ⁻¹' B → A ⊆ B := by
        intro A B hA hB hAB a ha
        obtain ⟨c, hc⟩ := h.2 (a : ConnectedComponents X)
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
        have hya : connectedComponent (f y) = connectedComponent a := ConnectedComponents.coe_eq_coe.1 hc
        have hyA : f y ∈ A := hA.connectedComponent_subset ha (hya ▸ mem_connectedComponent)
        have hyB : f y ∈ B := hAB hyA
        have h₁ := hB.connectedComponent_subset hyB
        rw [hya] at h₁
        exact h₁ mem_connectedComponent
      exact Subtype.ext (Set.Subset.antisymm (key U V hU hV hUV'.le) (key V U hV hU hUV'.ge))
    · rintro ⟨U₀, hU₀⟩
      -- the union of the components of `X` that contain the image of a point of `U₀`
      let U : Set X := ⋃ c : {c : ConnectedComponents X // ∃ y ∈ U₀, ((f y : X) : ConnectedComponents X) = c},
        ((↑) : X → ConnectedComponents X) ⁻¹' {c.1}
      have hU : IsClopen U := isClopen_iUnion_of_finite fun c => by
        obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe c.1
        rw [← hy, connectedComponents_preimage_singleton]
        exact hop y
      refine ⟨⟨U, hU⟩, Subtype.ext (Set.ext fun x => ?_)⟩
      change f x ∈ U ↔ x ∈ U₀
      constructor
      · intro hx
        obtain ⟨⟨c, y, hy, hyc⟩, hxc⟩ := Set.mem_iUnion.1 hx
        have hxy : ((f x : X) : ConnectedComponents X) = f y := hxc.trans hyc.symm
        have h₁ : (x : ConnectedComponents X₀) = y := h.1 hxy
        rw [ConnectedComponents.coe_eq_coe] at h₁
        have h₂ := hU₀.connectedComponent_subset hy
        rw [← h₁] at h₂
        exact h₂ mem_connectedComponent
      · intro hx
        exact Set.mem_iUnion.2 ⟨⟨_, x, hx, rfl⟩, rfl⟩

/-! ### A counterexample -/

/-- XII.5.6: the first statement is false if `X₀` is not compact and `T` is infinite. Here `X₀` is the set
of natural numbers and `X` its Stone–Čech compactification: their open and closed subsets are the same, but
the identity of `ℕ` is not the restriction of a locally constant function on `X`. -/
theorem exists_clopen_bijective_not_locallyConstant_bijective :
    ∃ f : C(ℕ, StoneCech ℕ), Function.Bijective (clopenPreimage f) ∧
      ¬ Function.Surjective
        (LocallyConstant.comap f : LocallyConstant (StoneCech ℕ) ℕ → LocallyConstant ℕ ℕ) := by
  let f : C(ℕ, StoneCech ℕ) := ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  have hf : DenseRange f := denseRange_stoneCechUnit
  refine ⟨f, ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro ⟨U, hU⟩ ⟨V, hV⟩ hUV
    have hUV' : f ⁻¹' U = f ⁻¹' V := congrArg Subtype.val hUV
    have key : ∀ A B : Set (StoneCech ℕ), IsClopen A → IsClopen B → f ⁻¹' A ⊆ f ⁻¹' B → A ⊆ B := by
      intro A B hA hB hAB
      rw [← Set.diff_eq_empty]
      by_contra hne
      obtain ⟨n, hn⟩ := hf.exists_mem_open (hA.isOpen.inter hB.compl.isOpen)
        (Set.nonempty_iff_ne_empty.2 hne)
      exact hn.2 (hAB hn.1)
    exact Subtype.ext (Set.Subset.antisymm (key U V hU hV hUV'.le) (key V U hV hU hUV'.ge))
  · rintro ⟨A, hA⟩
    classical
    let χ : ℕ → Bool := fun n => decide (n ∈ A)
    have hχ : Continuous χ := continuous_of_discreteTopology
    refine ⟨⟨stoneCechExtend hχ ⁻¹' {true}, (isClopen_discrete _).preimage
      (continuous_stoneCechExtend hχ)⟩, Subtype.ext (Set.ext fun n => ?_)⟩
    change stoneCechExtend hχ (stoneCechUnit n) = true ↔ n ∈ A
    rw [stoneCechExtend_stoneCechUnit]
    exact decide_eq_true_iff
  · obtain ⟨φ, hφ⟩ := h ⟨id, IsLocallyConstant.of_discrete _⟩
    have hfin : (Set.range φ).Finite := φ.range_finite
    refine Set.infinite_univ (α := ℕ) (hfin.subset fun n _ => ⟨f n, ?_⟩)
    exact congrArg (fun ψ : LocallyConstant ℕ ℕ => ψ n) hφ

end SGA.SGA4.ExposeXII
