/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.CoveringContractibleCover
import Weil.Topology.Sheaves.Cohomology.ContractibleCover
import Weil.Topology.Sheaves.Cohomology.FiniteAcyclicCover
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Cohomology of finite coverings of `ℂ` minus finitely many points

Let `R` be a finite subset of `ℂ` and `P` a finite covering of `ℂ ∖ R`. Then `Hⁿ(P, M) = 0` for `n ≥ 2`
(`PuncturedLine.subsingleton_H`), and `Hⁿ(P, M)` is finite for all `n` if `M` is finite
(`PuncturedLine.finite_H`).

Proof: `ℂ ∖ R` is covered by convex open sets (vertical strips between the points, and small rectangles above and
below the points), no three of which meet. The same is true of `P`, with contractible sets.
-/

open Topology Set CategoryTheory TopologicalSpace Opposite

namespace PuncturedLine

/-- The complement of a finite set of complex numbers. -/
abbrev Compl (R : Finset ℂ) : Type := {x : ℂ // x ∉ R}

/-- A real linear form on `ℂ` with different values at the points of a finite set. -/
theorem exists_slope (R : Finset ℂ) :
    ∃ ε : ℝ, ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.re + ε * a.im ≠ b.re + ε * b.im := by
  classical
  let bad : Finset ℝ := (R ×ˢ R).image fun z => (z.2.re - z.1.re) / (z.1.im - z.2.im)
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset bad
  refine ⟨ε, fun a ha b hb hab h => ?_⟩
  by_cases him : a.im = b.im
  · exact hab (Complex.ext (by rw [him] at h; linarith) him)
  · apply hε
    refine Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, ?_⟩
    have : a.im - b.im ≠ 0 := sub_ne_zero.2 him
    simp only
    field_simp
    linarith

/-- The index set of the cover: strips, and rectangles above and below the points. -/
abbrev Index (R : Finset ℂ) : Type := Set R ⊕ (R × Bool)

/-- The members of the cover of `ℂ ∖ R`. -/
def member (R : Finset ℂ) (ε δ : ℝ) : Index R → Set ℂ
  | .inl T => {x | ∀ r : R, (r ∈ T → (r : ℂ).re + ε * (r : ℂ).im < x.re + ε * x.im) ∧
      (r ∉ T → x.re + ε * x.im < (r : ℂ).re + ε * (r : ℂ).im)}
  | .inr (r, b) => {x | x.re + ε * x.im < (r : ℂ).re + ε * (r : ℂ).im + δ ∧
      (r : ℂ).re + ε * (r : ℂ).im - δ < x.re + ε * x.im ∧
      (if b then (r : ℂ).im < x.im else x.im < (r : ℂ).im)}

variable {R : Finset ℂ} {ε δ : ℝ}

theorem continuous_form (ε : ℝ) : Continuous fun x : ℂ => x.re + ε * x.im := by fun_prop

theorem isOpen_member (k : Index R) : IsOpen (member R ε δ k) := by
  rcases k with T | ⟨r, b⟩
  · have : member R ε δ (.inl T) = ⋂ r : R, {x : ℂ | (r ∈ T → (r : ℂ).re + ε * (r : ℂ).im < x.re + ε * x.im) ∧
      (r ∉ T → x.re + ε * x.im < (r : ℂ).re + ε * (r : ℂ).im)} := by
      ext x
      simp [member]
    rw [this]
    refine isOpen_iInter_of_finite fun r => ?_
    by_cases hr : r ∈ T
    · simpa [hr] using isOpen_lt continuous_const (continuous_form ε)
    · simpa [hr] using isOpen_lt (continuous_form ε) continuous_const
  · refine (isOpen_lt (continuous_form ε) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_form ε)).inter ?_)
    cases b
    · exact isOpen_lt Complex.continuous_im continuous_const
    · exact isOpen_lt continuous_const Complex.continuous_im

theorem convex_lt_form (ε c : ℝ) : Convex ℝ {x : ℂ | x.re + ε * x.im < c} :=
  convex_halfSpace_lt (f := fun x : ℂ => x.re + ε * x.im)
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ c

theorem convex_form_lt (ε c : ℝ) : Convex ℝ {x : ℂ | c < x.re + ε * x.im} :=
  convex_halfSpace_gt (f := fun x : ℂ => x.re + ε * x.im)
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ c

theorem convex_member (k : Index R) : Convex ℝ (member R ε δ k) := by
  rcases k with T | ⟨r, b⟩
  · have : member R ε δ (.inl T) = ⋂ r : R, {x : ℂ | (r ∈ T → (r : ℂ).re + ε * (r : ℂ).im < x.re + ε * x.im) ∧
      (r ∉ T → x.re + ε * x.im < (r : ℂ).re + ε * (r : ℂ).im)} := by
      ext x
      simp [member]
    rw [this]
    refine convex_iInter fun r => ?_
    by_cases hr : r ∈ T
    · simpa [hr] using convex_form_lt ε _
    · simpa [hr] using convex_lt_form ε _
  · refine (convex_lt_form ε _).inter ((convex_form_lt ε _).inter ?_)
    cases b
    · exact convex_halfSpace_lt (f := fun x : ℂ => x.im) ⟨fun x y => by simp, fun c x => by simp⟩ _
    · exact convex_halfSpace_gt (f := fun x : ℂ => x.im) ⟨fun x y => by simp, fun c x => by simp⟩ _

theorem disjoint_inl {T T' : Set R} (h : T ≠ T') :
    member R ε δ (.inl T) ∩ member R ε δ (.inl T') = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => h ?_
  ext r
  by_contra hr
  by_cases h1 : r ∈ T
  · have h2 : r ∉ T' := fun h2 => hr ⟨fun _ => h2, fun _ => h1⟩
    exact lt_asymm ((hx.1 r).1 h1) ((hx.2 r).2 h2)
  · have h2 : r ∈ T' := by
      by_contra h2
      exact hr ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact lt_asymm ((hx.1 r).2 h1) ((hx.2 r).1 h2)

/-- The number `δ` is small compared with the distances of the values of the linear form. -/
def IsSmall (R : Finset ℂ) (ε δ : ℝ) : Prop :=
  0 < δ ∧ ∀ r s : R, r ≠ s →
    2 * δ ≤ |((r : ℂ).re + ε * (r : ℂ).im) - ((s : ℂ).re + ε * (s : ℂ).im)|

theorem exists_isSmall (hε : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.re + ε * a.im ≠ b.re + ε * b.im) :
    ∃ δ, IsSmall R ε δ := by
  classical
  let d : R × R → ℝ := fun z =>
    if z.1 = z.2 then 1 else |((z.1 : ℂ).re + ε * (z.1 : ℂ).im) - ((z.2 : ℂ).re + ε * (z.2 : ℂ).im)|
  have hd : ∀ z, 0 < d z := by
    intro z
    by_cases h : z.1 = z.2
    · simp [d, h]
    · simp only [d, h, ite_false]
      exact abs_pos.2 (sub_ne_zero.2 (hε _ z.1.2 _ z.2.2 fun h' => h (Subtype.ext h')))
  rcases isEmpty_or_nonempty (R × R) with hR | hR
  · refine ⟨1, one_pos, fun r s _ => ?_⟩
    exact (hR.false (r, s)).elim
  · obtain ⟨z₀, hz₀⟩ := Finite.exists_min d
    refine ⟨d z₀ / 2, half_pos (hd z₀), fun r s hrs => ?_⟩
    have h := hz₀ (r, s)
    simp only [d, hrs, ite_false] at h ⊢
    linarith

theorem disjoint_inr (hδ : IsSmall R ε δ) {a b : R × Bool} (h : a ≠ b) :
    member R ε δ (.inr a) ∩ member R ε δ (.inr b) = ∅ := by
  obtain ⟨r, c⟩ := a
  obtain ⟨s, d⟩ := b
  refine eq_empty_of_forall_notMem fun x ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ => ?_
  by_cases hrs : r = s
  · subst hrs
    cases c <;> cases d
    · exact h rfl
    · exact lt_asymm (by simpa using h3) (by simpa using h6)
    · exact lt_asymm (by simpa using h3) (by simpa using h6)
    · exact h rfl
  · have h7 := hδ.2 r s hrs
    have h8 : |((r : ℂ).re + ε * (r : ℂ).im) - ((s : ℂ).re + ε * (s : ℂ).im)| < 2 * δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem member_subset (hδ : IsSmall R ε δ) (k : Index R) : ∀ x ∈ member R ε δ k, x ∉ R := by
  intro x hx hxR
  rcases k with T | ⟨r, b⟩
  · by_cases h : (⟨x, hxR⟩ : R) ∈ T
    · exact lt_irrefl _ ((hx ⟨x, hxR⟩).1 h)
    · exact lt_irrefl _ ((hx ⟨x, hxR⟩).2 h)
  · obtain ⟨h1, h2, h3⟩ := hx
    by_cases hr : r = ⟨x, hxR⟩
    · subst hr
      cases b <;> simp at h3
    · have h7 := hδ.2 r ⟨x, hxR⟩ hr
      have h8 : |((r : ℂ).re + ε * (r : ℂ).im) - (x.re + ε * x.im)| < δ := by
        rw [abs_lt]
        constructor <;> linarith
      have h9 := hδ.1
      linarith

theorem exists_mem_member (hδ : IsSmall R ε δ) (x : ℂ) (hx : x ∉ R) : ∃ k, x ∈ member R ε δ k := by
  by_cases h : ∃ r : R, (r : ℂ).re + ε * (r : ℂ).im = x.re + ε * x.im
  · obtain ⟨r, hr⟩ := h
    have him : (r : ℂ).im ≠ x.im := by
      intro him
      apply hx
      have : (r : ℂ) = x := Complex.ext (by rw [him] at hr; linarith) him
      exact this ▸ r.2
    have hpos := hδ.1
    rcases lt_or_gt_of_ne him with h1 | h1
    · exact ⟨.inr (r, true), by rw [hr]; linarith, by rw [hr]; linarith, by simpa using h1⟩
    · exact ⟨.inr (r, false), by rw [hr]; linarith, by rw [hr]; linarith, by simpa using h1⟩
  · push Not at h
    refine ⟨.inl {r | (r : ℂ).re + ε * (r : ℂ).im < x.re + ε * x.im}, fun r => ⟨fun hr => hr, fun hr => ?_⟩⟩
    exact lt_of_le_of_ne (not_lt.1 hr) (h r).symm

/-- A finite covering of `ℂ ∖ R` has a finite open cover whose members and nonempty intersections are contractible,
and no three members meet. -/
theorem exists_cover (R : Finset ℂ) {P : Type} [TopologicalSpace P] {p : P → Compl R} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) :
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Set P), (∀ k, IsOpen (V k)) ∧ (⋃ k, V k) = univ ∧
      (∀ S : Finset κ, 2 < S.card → ⋂ k ∈ S, V k = ∅) ∧
      ∀ S : Finset κ, S.Nonempty → (⋂ k ∈ S, V k).Nonempty → ContractibleSpace ↥(⋂ k ∈ S, V k) := by
  obtain ⟨ε, hε⟩ := exists_slope R
  obtain ⟨δ, hδ⟩ := exists_isSmall hε
  have hopen : IsOpen {x : ℂ | x ∉ R} := R.finite_toSet.isClosed.isOpen_compl
  have : LocallyPathConnectedSpace (Compl R) := hopen.locallyPathConnectedSpace
  have hcontr : ∀ W : Set ℂ, Convex ℝ W → (∀ x ∈ W, x ∉ R) →
      ((Subtype.val : Compl R → ℂ) ⁻¹' W).Nonempty →
      ContractibleSpace ↥((Subtype.val : Compl R → ℂ) ⁻¹' W) := by
    intro W hW hWR hne
    obtain ⟨x, hx⟩ := hne
    have hc : ContractibleSpace W := hW.contractibleSpace ⟨x.1, hx⟩
    let e : ↥((Subtype.val : Compl R → ℂ) ⁻¹' W) ≃ₜ W :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, hWR _ y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.contractibleSpace_iff.2 hc
  refine hp.exists_contractible_cover hfin (ι := Index R)
    (fun k => Subtype.val ⁻¹' member R ε δ k)
    (fun k => (isOpen_member k).preimage continuous_subtype_val) ?_
    (fun k hk => hcontr _ (convex_member k) (member_subset hδ k) hk)
    (fun k l _ hkl => hcontr _ ((convex_member k).inter (convex_member l))
      (fun x hx => member_subset hδ k x hx.1) hkl) ?_
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨k, hk⟩ := exists_mem_member hδ y.1 y.2
    exact mem_iUnion.2 ⟨k, hk⟩
  · intro k l m hkl hlm hkm
    refine eq_empty_of_forall_notMem fun y ⟨⟨h1, h2⟩, h3⟩ => ?_
    rcases k with T | a <;> rcases l with T' | b <;> rcases m with T'' | c
    · exact (disjoint_inl (δ := δ) (fun h => hkl (by rw [h]))).subset ⟨h1, h2⟩
    · exact (disjoint_inl (δ := δ) (fun h => hkl (by rw [h]))).subset ⟨h1, h2⟩
    · exact (disjoint_inl (δ := δ) (fun h => hkm (by rw [h]))).subset ⟨h1, h3⟩
    · exact (disjoint_inr hδ (fun h => hlm (by rw [h]))).subset ⟨h2, h3⟩
    · exact (disjoint_inl (δ := δ) (fun h => hlm (by rw [h]))).subset ⟨h2, h3⟩
    · exact (disjoint_inr hδ (fun h => hkm (by rw [h]))).subset ⟨h1, h3⟩
    · exact (disjoint_inr hδ (fun h => hkl (by rw [h]))).subset ⟨h1, h2⟩
    · exact (disjoint_inr hδ (fun h => hkl (by rw [h]))).subset ⟨h1, h2⟩

/-- The cohomology of a finite covering of `ℂ ∖ R` vanishes in degrees `≥ 2`. -/
theorem subsingleton_H (R : Finset ℂ) {P : Type} [TopologicalSpace P] {p : P → Compl R} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (M : AddCommGrpCat.{0}) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} ((constantSheaf (Opens.grothendieckTopology (TopCat.of P))
      AddCommGrpCat.{0}).obj M) n) := by
  obtain ⟨κ, _, V, hVo, hcov, horder, hcontr⟩ := exists_cover R hp hfin
  exact TopCat.SheafCohomology.subsingleton_H_constantSheaf_of_contractible_cover (TopCat.of P) V hVo hcov 2
    horder hcontr M hn

/-- If `m M = 0` then `m` kills the cohomology of the constant sheaf `M`. -/
theorem nsmul_H_eq_zero (Z : TopCat.{0}) (M : AddCommGrpCat.{0}) (m : ℕ) (hm : ∀ a : M, m • a = 0) (n : ℕ)
    (x : CategoryTheory.Sheaf.H.{0} ((constantSheaf (Opens.grothendieckTopology Z)
      AddCommGrpCat.{0}).obj M) n) : m • x = 0 := by
  have h1 : m • 𝟙 M = 0 := by
    ext a
    exact hm a
  have h2 : m • 𝟙 ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h1, Functor.map_zero]
  have h3 : ∀ k : ℕ, k • x = x.comp (Abelian.Ext.mk₀
      (k • 𝟙 ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M))) (add_zero n) := by
    intro k
    induction k with
    | zero => rw [zero_smul, zero_smul, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, ← ih,
        Abelian.Ext.comp_mk₀_id]
  rw [h3, h2, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- The cohomology of a finite covering of `ℂ ∖ R` with finite coefficients is finite. -/
theorem finite_H (R : Finset ℂ) {P : Type} [TopologicalSpace P] {p : P → Compl R} (hp : IsCoveringMap p)
    (hfin : ∀ y, (p ⁻¹' {y}).Finite) (M : AddCommGrpCat.{0}) [Finite M] (n : ℕ) :
    Finite (CategoryTheory.Sheaf.H.{0} ((constantSheaf (Opens.grothendieckTopology (TopCat.of P))
      AddCommGrpCat.{0}).obj M) n) := by
  classical
  obtain ⟨κ, _, V, hVo, hcov, -, hcontr⟩ := exists_cover R hp hfin
  let Z : TopCat.{0} := TopCat.of P
  let F := (constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M
  let W : κ → Opens Z := fun k => ⟨V k, hVo k⟩
  have hinf : ∀ S : Finset κ, ((⨅ k ∈ S, W k : Opens Z) : Set Z) = ⋂ k ∈ S, V k := by
    intro S
    rw [← Finset.inf_eq_iInf, Opens.coe_finset_inf, Finset.inf_eq_iInf]
    rfl
  have hW : ⨆ k, W k = ⊤ := by
    refine Opens.ext ?_
    rw [Opens.coe_iSup, Opens.coe_top]
    exact hcov
  have hcontr' : ∀ S : Finset κ, S.Nonempty → ((⨅ k ∈ S, W k : Opens Z) : Set Z).Nonempty →
      ContractibleSpace (⨅ k ∈ S, W k : Opens Z) := by
    intro S hS hne
    rw [hinf] at hne
    have hc := hcontr S hS hne
    have e : ↥(⋂ k ∈ S, V k) ≃ₜ (⨅ k ∈ S, W k : Opens Z) := Homeomorph.setCongr (hinf S).symm
    exact (e.toHomotopyEquiv).contractibleSpace_iff.1 hc
  have hempty : ∀ S : Finset κ, ¬ ((⨅ k ∈ S, W k : Opens Z) : Set Z).Nonempty →
      IsEmpty (TopCat.of (⨅ k ∈ S, W k : Opens Z)) := fun S hne =>
    ⟨fun x => hne ⟨x.1, x.2⟩⟩
  have hfg : Module.Finite ℤ (CategoryTheory.Sheaf.H.{0} F n) := by
    refine TopologicalSpace.Opens.CechAcyclic.finite_sheafH W F hW ?_ ?_ n
    · intro S hS q hq
      refine (TopCat.SheafCohomology.subsingleton_H'_constantSheaf_iff (⨅ k ∈ S, W k) M q).2 ?_
      by_cases hne : ((⨅ k ∈ S, W k : Opens Z) : Set Z).Nonempty
      · have : ContractibleSpace (TopCat.of (⨅ k ∈ S, W k : Opens Z)) := hcontr' S hS hne
        exact TopCat.SheafCohomology.subsingleton_H_of_contractibleSpace _ M q hq
      · have := hempty S hne
        exact TopCat.SheafCohomology.subsingleton_H_of_isEmpty _ q
    · intro S hS
      have hfinite : Finite (F.obj.obj (op (⨅ k ∈ S, W k))) := by
        refine Finite.of_surjective (Weil.ConstantSheafSections.constSection (X := Z) M (⨅ k ∈ S, W k)) ?_
        intro s
        have hpre : IsPreconnected ((⨅ k ∈ S, W k : Opens Z) : Set Z) := by
          by_cases hne : ((⨅ k ∈ S, W k : Opens Z) : Set Z).Nonempty
          · have := hcontr' S hS hne
            exact isPreconnected_iff_preconnectedSpace.2 inferInstance
          · rw [Set.not_nonempty_iff_eq_empty.1 hne]
            exact isPreconnected_empty
        obtain ⟨a, ha⟩ := Weil.ConstantSheafSections.exists_eq_constSection M hpre s
        exact ⟨a, ha.symm⟩
      exact Module.Finite.of_finite
  refine Module.finite_of_fg_torsion _ fun x => ?_
  have hcard : Nat.card M ≠ 0 := Nat.card_pos.ne'
  refine ⟨⟨(Nat.card M : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hcard)⟩, ?_⟩
  change (Nat.card M : ℤ) • x = 0
  rw [natCast_zsmul]
  exact nsmul_H_eq_zero Z M (Nat.card M) (fun a => card_nsmul_eq_zero') n x

end PuncturedLine
