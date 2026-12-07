/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherPolyFamily
import SGA.SGA1.ExposeXII.RiemannHigherProductCovering
import SGA.Foundations.Topology.PuncturedLineCohomology
import SGA.Foundations.Topology.SheafCohomologyHomotopy

/-!
# Families of punctured lines and their coverings

Let `G` be a continuous family of monic polynomials without multiple roots over a base `B`, and let `Z` be a finite
covering of `{(b, x) | G_b(x) ≠ 0}`. If the points of `B` have arbitrarily small contractible open neighbourhoods,
then `Z → B` is a *curve fibration* (`TopCat.SheafH.IsCurveFibration`): it is locally trivial, and its fibres have
the cohomology of a curve (`isCurveFibration_of_covering`). This replaces the elementary fibrations of SGA 4 XI 3.1
in the proof of XI 4.5.
-/

open CategoryTheory Topology Set Polynomial TopologicalSpace unitInterval
open SGA.SGA1.ExposeXII.RiemannHigher

namespace SGA.SGA4.ExposeXI

/-- Every point of `B` has arbitrarily small contractible open neighbourhoods. -/
def HasContractibleBasis (B : Type*) [TopologicalSpace B] : Prop :=
  ∀ (b : B) (V : Set B), IsOpen V → b ∈ V → ∃ D : Set B, IsOpen D ∧ b ∈ D ∧ D ⊆ V ∧ ContractibleSpace D

/-- A space with a local homeomorphism to a normed space has a basis of contractible open sets. -/
theorem hasContractibleBasis_of_isLocalHomeomorph {B E : Type*} [TopologicalSpace B] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : B → E} (hf : IsLocalHomeomorph f) : HasContractibleBasis B := by
  intro b V hV hb
  obtain ⟨e, hbe, he⟩ := hf b
  have h1 : IsOpen (e '' (e.source ∩ V)) := e.isOpen_image_source_inter hV
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h1 (e b) ⟨b, ⟨hbe, hb⟩, rfl⟩
  have hsub : Metric.ball (e b) ρ ⊆ e.target := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hball hy
    exact e.map_source hx.1
  refine ⟨e.symm '' Metric.ball (e b) ρ, ?_, ⟨e b, Metric.mem_ball_self hρ, e.left_inv hbe⟩, ?_, ?_⟩
  · have := e.symm.isOpen_image_source_inter (s := Metric.ball (e b) ρ) Metric.isOpen_ball
    rwa [e.symm_source, inter_eq_right.2 hsub] at this
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hball hy
    rw [e.left_inv hx.1]
    exact hx.2
  · have hc : ContractibleSpace (Metric.ball (e b) ρ) :=
      (convex_ball (e b) ρ).contractibleSpace ⟨e b, Metric.mem_ball_self hρ⟩
    let φ : Metric.ball (e b) ρ ≃ₜ ↥(e.symm '' Metric.ball (e b) ρ) :=
      { toFun := fun y => ⟨e.symm y.1, y.1, y.2, rfl⟩
        invFun := fun x => ⟨e x.1, by
          obtain ⟨y, hy, hx⟩ := x.2
          rw [← hx, e.right_inv (hsub hy)]
          exact hy⟩
        left_inv := fun y => Subtype.ext (e.right_inv (hsub y.2))
        right_inv := fun x => Subtype.ext (by
          obtain ⟨y, hy, hx⟩ := x.2
          change e.symm (e x.1) = x.1
          rw [← hx, e.right_inv (hsub hy)])
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact e.continuousOn_symm.comp_continuous continuous_subtype_val fun y => hsub y.2
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          refine e.continuousOn.comp_continuous continuous_subtype_val fun x => ?_
          obtain ⟨y, hy, hx⟩ := x.2
          rw [← hx]
          exact e.map_target (hsub hy) }
    exact φ.symm.contractibleSpace_iff.2 hc

theorem HasContractibleBasis.locallyPathConnectedSpace {B : Type*} [TopologicalSpace B]
    (h : HasContractibleBasis B) : LocallyPathConnectedSpace B := by
  refine LocallyPathConnectedSpace.of_bases (p := fun (b : B) (D : Set B) => IsOpen D ∧ b ∈ D ∧ ContractibleSpace D)
    (s := fun _ D => D) (fun b => ?_) (fun b D hD => ?_)
  · refine ⟨fun V => ⟨fun hV => ?_, fun ⟨D, ⟨hD, hb, _⟩, hDV⟩ => Filter.mem_of_superset (hD.mem_nhds hb) hDV⟩⟩
    obtain ⟨V', hV'V, hV', hb⟩ := mem_nhds_iff.1 hV
    obtain ⟨D, hD, hbD, hDV', hc⟩ := h b V' hV' hb
    exact ⟨D, ⟨hD, hbD, hc⟩, hDV'.trans hV'V⟩
  · have := hD.2.2
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance

theorem isCoveringMap_homeomorph_comp {X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {p : X → Y} (hp : IsCoveringMap p) (e : Y ≃ₜ Y') : IsCoveringMap (e ∘ p) := by
  intro y
  have h := (hp (e.symm y)).homeomorph_comp e
  rw [e.apply_symm_apply] at h
  exact h.to_isEvenlyCovered_preimage

section Covering

variable {B Z : Type} [TopologicalSpace B] [TopologicalSpace Z] {G : B → ℂ[X]} {r : ℕ}

/-- The roots of a polynomial, as a finite set. -/
noncomputable def rootSet' (g : ℂ[X]) : Finset ℂ := g.roots.toFinset

theorem notMem_rootSet' {g : ℂ[X]} (hg : g ≠ 0) (x : ℂ) : x ∉ rootSet' g ↔ g.eval x ≠ 0 := by
  classical
  rw [rootSet', Multiset.mem_toFinset, mem_roots hg, IsRoot.def]

/-- The fibre of `Z` over a point of the base. -/
abbrev Fibre (q : Z → PolyComplement G) (b : B) : Type := {z : Z // (q z).1.1 = b}

/-- The fibre of `Z` over a point is a covering of `ℂ` minus finitely many points. -/
theorem isCoveringMap_fibre {q : Z → PolyComplement G} (hq : IsCoveringMap q) (hmonic : ∀ b, (G b).Monic)
    (b : B) : IsCoveringMap fun z : Fibre q b => (⟨(q z.1).1.2, by
      rw [notMem_rootSet' (hmonic b).ne_zero]
      have := (q z.1).2
      rw [z.2] at this
      exact this⟩ : PuncturedLine.Compl (rootSet' (G b))) := by
  let Y : Set (PolyComplement G) := {x | x.1.1 = b}
  have h1 : IsCoveringMap (Y.restrictPreimage q) :=
    (hq.isCoveringMapOn.mono (subset_univ Y)).isCoveringMap_restrictPreimage
  let e : Y ≃ₜ PuncturedLine.Compl (rootSet' (G b)) :=
    { toFun := fun x => ⟨x.1.1.2, by
        rw [notMem_rootSet' (hmonic b).ne_zero]
        have := x.1.2
        rw [show x.1.1.1 = b from x.2] at this
        exact this⟩
      invFun := fun y => ⟨⟨(b, y.1), (notMem_rootSet' (hmonic b).ne_zero y.1).1 y.2⟩, rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨⟨b', x⟩, hx⟩, hb⟩ := x
        obtain rfl : b' = b := hb
        rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isCoveringMap_homeomorph_comp h1 e

omit [TopologicalSpace B] [TopologicalSpace Z] in
theorem finite_fibre {q : Z → PolyComplement G} (hfin : ∀ y, (q ⁻¹' {y}).Finite) (hmonic : ∀ b, (G b).Monic)
    (b : B) (y : PuncturedLine.Compl (rootSet' (G b))) :
    ((fun z : Fibre q b => (⟨(q z.1).1.2, by
      rw [notMem_rootSet' (hmonic b).ne_zero]
      have := (q z.1).2
      rw [z.2] at this
      exact this⟩ : PuncturedLine.Compl (rootSet' (G b)))) ⁻¹' {y}).Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine (hfin ⟨(b, y.1), (notMem_rootSet' (hmonic b).ne_zero y.1).1 y.2⟩).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : (q z.1).1.2 = y.1 := congrArg Subtype.val hz
  exact Subtype.ext (Prod.ext z.2 hz')

/-- Local triviality of `Z → B`: over a small contractible open set, `Z` is the product with a fibre. -/
theorem exists_trivialization (hB : HasContractibleBasis B) (hmonic : ∀ b, (G b).Monic)
    (hdeg : ∀ b, (G b).natDegree = r) (hcont : ∀ i, Continuous fun b => (G b).coeff i)
    (hsep : ∀ b, (G b).Separable) {q : Z → PolyComplement G} (hq : IsCoveringMap q) (b₀ : B) :
    ∃ D : Set B, IsOpen D ∧ b₀ ∈ D ∧ ∃ φ : D × Fibre q b₀ → Z, IsOpenEmbedding φ ∧
      range φ = {z | (q z).1.1 ∈ D} ∧ ∀ x, (q (φ x)).1.1 = x.1 := by
  have := hB.locallyPathConnectedSpace
  obtain ⟨N, hN, -, F, _, Θ, hΘ⟩ := exists_trivialization_polyComplement hmonic hdeg hcont hsep b₀
  obtain ⟨N', hN'N, hN', hb₀⟩ := mem_nhds_iff.1 hN
  obtain ⟨D, hD, hbD, hDN', hc⟩ := hB b₀ N' hN' hb₀
  have hDN : D ⊆ N := hDN'.trans hN'N
  -- the part of the complement over `D` is a product
  let U : Set (PolyComplement G) := {x | x.1.1 ∈ D}
  have hU : IsOpen U := hD.preimage (continuous_fst.comp continuous_subtype_val)
  have hΘsymm : ∀ y : N × F, ((Θ.symm y).1.1.1 : B) = y.1 := fun y => by
    rw [← hΘ, Θ.apply_symm_apply]
  let Θ₀ : U ≃ₜ D × F :=
    { toFun := fun u => (⟨u.1.1.1, u.2⟩, (Θ ⟨u.1, hDN u.2⟩).2)
      invFun := fun y => ⟨(Θ.symm (⟨y.1.1, hDN y.1.2⟩, y.2)).1, by
        change _ ∈ D
        rw [hΘsymm]
        exact y.1.2⟩
      left_inv := fun u => by
        apply Subtype.ext
        have h1 : ((⟨u.1.1.1, hDN u.2⟩ : N), (Θ ⟨u.1, hDN u.2⟩).2) = Θ ⟨u.1, hDN u.2⟩ :=
          Prod.ext (Subtype.ext (hΘ ⟨u.1, hDN u.2⟩).symm) rfl
        change (Θ.symm ((⟨u.1.1.1, hDN u.2⟩ : N), (Θ ⟨u.1, hDN u.2⟩).2)).1 = u.1
        rw [h1, Θ.symm_apply_apply]
      right_inv := fun y => by
        refine Prod.ext (Subtype.ext (hΘsymm _)) ?_
        change (Θ ⟨(Θ.symm (⟨y.1.1, hDN y.1.2⟩, y.2)).1, _⟩).2 = y.2
        have h1 : (⟨(Θ.symm (⟨y.1.1, hDN y.1.2⟩, y.2)).1, by
            rw [hΘsymm]; exact hDN y.1.2⟩ : {x : PolyComplement G // x.1.1 ∈ N}) =
            Θ.symm (⟨y.1.1, hDN y.1.2⟩, y.2) := Subtype.ext rfl
        rw [h1, Θ.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.prodMk (by fun_prop) ?_
        exact continuous_snd.comp (Θ.continuous.comp (by fun_prop))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (Θ.symm.continuous.comp (by fun_prop)) }
  have hres : IsCoveringMap (U.restrictPreimage q) :=
    (hq.isCoveringMapOn.mono (subset_univ U)).isCoveringMap_restrictPreimage
  let p : q ⁻¹' U → D × F := Θ₀ ∘ U.restrictPreimage q
  have hp : IsCoveringMap p := isCoveringMap_homeomorph_comp hres Θ₀
  have hpfst : ∀ z, ((p z).1 : B) = (q z.1).1.1 := fun z => rfl
  -- a contraction of `D` to `b₀`
  let d₀ : D := ⟨b₀, hbD⟩
  obtain ⟨h, h₀, h₁⟩ : ∃ h : C(I × D, D), (∀ b, h (0, b) = d₀) ∧ ∀ b, h (1, b) = b := by
    obtain ⟨x₀, hx₀⟩ := id_nullhomotopic D
    have h2 : ContinuousMap.Homotopic (ContinuousMap.const D d₀) (ContinuousMap.id D) := by
      refine ContinuousMap.Homotopic.trans ?_ hx₀.symm
      obtain ⟨γ⟩ := PathConnectedSpace.joined d₀ x₀
      exact ⟨{ toFun := fun z => γ z.1
               continuous_toFun := by fun_prop
               map_zero_left := fun _ => γ.source
               map_one_left := fun _ => γ.target }⟩
    obtain ⟨H⟩ := h2
    exact ⟨H.toContinuousMap, fun b => H.apply_zero b, fun b => H.apply_one b⟩
  let Ψ := sliceHomeomorph hp h h₀ h₁
  have hΨ : ∀ x, ((p (Ψ x)).1 : B) = x.1 := fun x => by
    rw [proj_sliceHomeomorph hp h h₀ h₁]
  -- the slice is the fibre
  let τ₀ : Fibre q b₀ ≃ₜ SliceSpace p d₀ :=
    { toFun := fun z => ⟨⟨z.1, by change (q z.1).1.1 ∈ D; rw [z.2]; exact hbD⟩, Subtype.ext z.2⟩
      invFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨D, hD, hbD, fun x => (Ψ (x.1, τ₀ x.2)).1, ?_, ?_, fun x => (hΨ _)⟩
  · have h1 : IsOpen (q ⁻¹' U) := hU.preimage hq.continuous
    exact h1.isOpenEmbedding_subtypeVal.comp
      (Ψ.isOpenEmbedding.comp ((Homeomorph.refl D).prodCongr τ₀).isOpenEmbedding)
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (Ψ (x.1, τ₀ x.2)).2
    · intro hz
      let z' : q ⁻¹' U := ⟨z, hz⟩
      refine ⟨((Ψ.symm z').1, τ₀.symm (Ψ.symm z').2), ?_⟩
      change (Ψ ((Ψ.symm z').1, τ₀ (τ₀.symm (Ψ.symm z').2))).1 = z
      rw [τ₀.apply_symm_apply]
      change (Ψ (Ψ.symm z')).1 = z
      rw [Ψ.apply_symm_apply]

/-- A map of spaces, moved to `Type 1`. -/
def upMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) :
    TopCat.of (ULift.{1} X) ⟶ TopCat.of (ULift.{1} Y) :=
  TopCat.ofHom ⟨fun x => ⟨f x.down⟩, by fun_prop⟩

/-- A finite covering of a family of punctured lines is a curve fibration over the base. -/
theorem isCurveFibration_of_covering (hB : HasContractibleBasis B) (hmonic : ∀ b, (G b).Monic)
    (hdeg : ∀ b, (G b).natDegree = r) (hcont : ∀ i, Continuous fun b => (G b).coeff i)
    (hsep : ∀ b, (G b).Separable) {q : Z → PolyComplement G} (hq : IsCoveringMap q)
    (hfin : ∀ y, (q ⁻¹' {y}).Finite) (f : Z → B) (hf : Continuous f) (hfq : ∀ z, f z = (q z).1.1)
    (A : AddCommGrpCat.{1}) [Finite A] : TopCat.SheafH.IsCurveFibration (upMap f hf) A where
  prodInvariant := TopCat.SheafH.prodInvariant A
  exists_contractible := by
    rintro ⟨b⟩ V hb
    obtain ⟨D, hD, hbD, hDV, hc⟩ := hB b (ULift.up ⁻¹' V) (V.2.preimage continuous_uliftUp) hb
    refine ⟨⟨ULift.down ⁻¹' D, hD.preimage continuous_uliftDown⟩, hbD, fun x hx => hDV hx, ?_⟩
    let e : ↥(ULift.down.{1} ⁻¹' D) ≃ₜ D :=
      { toFun := fun x => ⟨x.1.down, x.2⟩
        invFun := fun x => ⟨⟨x.1⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.contractibleSpace_iff.2 hc
  exists_trivialOver := by
    rintro ⟨b₀⟩
    obtain ⟨D, hD, hbD, φ, hφ, hrange, hproj⟩ := exists_trivialization hB hmonic hdeg hcont hsep hq b₀
    let D₀ : Opens (TopCat.of (ULift.{1} B)) := ⟨ULift.down ⁻¹' D, hD.preimage continuous_uliftDown⟩
    let P : TopCat.{1} := TopCat.of (ULift.{1} (Fibre q b₀))
    let ψ : D₀ × ULift.{1} (Fibre q b₀) ≃ₜ D × Fibre q b₀ :=
      { toFun := fun x => (⟨x.1.1.down, x.1.2⟩, x.2.down)
        invFun := fun x => (⟨⟨x.1.1⟩, x.1.2⟩, ⟨x.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let Φ : TopCat.SheafH.TrivialOver (upMap f hf) D₀ P :=
      { map := TopCat.ofHom ⟨fun x => ⟨φ (ψ x)⟩, continuous_uliftUp.comp (hφ.continuous.comp ψ.continuous)⟩
        isOpenEmbedding := Homeomorph.ulift.symm.isOpenEmbedding.comp (hφ.comp ψ.isOpenEmbedding)
        range_eq := by
          ext z
          constructor
          · rintro ⟨x, rfl⟩
            change f (φ (ψ x)) ∈ D
            rw [hfq, hproj]
            exact (ψ x).1.2
          · intro hz
            have hz' : f z.down ∈ D := hz
            have h1 : z.down ∈ range φ := by
              rw [hrange]
              rw [hfq] at hz'
              exact hz'
            obtain ⟨x, hx⟩ := h1
            refine ⟨ψ.symm x, ?_⟩
            change (⟨φ (ψ (ψ.symm x))⟩ : ULift Z) = z
            rw [ψ.apply_symm_apply, hx]
        proj := fun d x => by
          change (⟨f (φ (ψ (d, x)))⟩ : ULift B) = d.1
          rw [hfq, hproj]
          rfl }
    have hcov := isCoveringMap_fibre hq hmonic b₀
    have hfinite := finite_fibre hfin hmonic b₀
    refine ⟨D₀, hbD, P, Φ, fun n hn => ?_, fun n hn => ?_⟩
    · exact TopCat.SheafH.subsingleton_H_ulift (Fibre q b₀) A n fun M =>
        PuncturedLine.subsingleton_H _ hcov hfinite M n hn
    · obtain ⟨M, ⟨e⟩⟩ := TopCat.SheafH.exists_iso_uliftFunctor A
      have hM : Finite M := Finite.of_injective (fun m : M => e.hom (ULift.up m)) fun a b hab => by
        have h1 := (ConcreteCategory.bijective_of_isIso e.hom).1 hab
        exact ULift.up_injective h1
      have h1 := PuncturedLine.finite_H _ hcov hfinite M n
      have h2 := Finite.of_equiv _ (TopCat.SheafH.hULiftAddEquiv (Fibre q b₀) M n).toEquiv
      exact Finite.of_equiv _ (Equiv.ofBijective _ (TopCat.SheafH.constant_map_bijective e n))

end Covering

end SGA.SGA4.ExposeXI
