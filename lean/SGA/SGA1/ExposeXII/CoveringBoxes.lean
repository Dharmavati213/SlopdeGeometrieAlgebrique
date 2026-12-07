/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GrauertRemmertCodimTwo

/-!
# Coverings of a box with a thin set removed

Let `A` and `B` be convex open sets. Let `T ⊆ A × B` be open. Assume that `T` contains `A × B₀`, where `B₀ ⊆ B` is open and does not disconnect small convex
sets, and that `T` contains one slice `{a₀} × B`. Then every covering of `T` with finite fibres is trivial (`exists_homeomorph_prod_of_slice`).

This is a more general form of `exists_homeomorph_prod_of_box`: there `A` is an open subset of `ℂ`, and `B₀` is the set where a holomorphic function is not
zero.

`exists_trivial_normalExtension` is `nonempty_normalExtension_of_homeomorph` with one more conclusion: the extension of a trivial covering is étale.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section Topology

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂]

/-- Coverings of an open subset `T` of a box are trivial, if `T` contains a slice `a = a₀` and the part of the box over a set `B₀` that does not disconnect
small convex sets. -/
theorem exists_homeomorph_prod_of_slice {A : Set E₁} {B B₀ : Set E₂} (hA : IsOpen A) (hAc : Convex ℝ A) (hB : IsOpen B) (hBc : Convex ℝ B)
    (hBne : B.Nonempty) (hB₀ : IsOpen B₀) (htr : ∀ B₁ : Set E₂, IsOpen B₁ → Convex ℝ B₁ → B₁.Nonempty → B₁ ⊆ B → IsConnected (B₁ ∩ B₀))
    {T : Set (E₁ × E₂)} (hT : IsOpen T) (hTs : T ⊆ A ×ˢ B) (hTg : ∀ z ∈ A ×ˢ B, z.2 ∈ B₀ → z ∈ T)
    {a₀ : E₁} (ha₀ : a₀ ∈ A) (hTw : ∀ z ∈ B, (a₀, z) ∈ T) {E : Type*} [TopologicalSpace E] [T2Space E]
    {p : E → T} (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    ∃ (F : Set E) (_ : Finite F) (Φ : T × F → E), (letI : TopologicalSpace F := ⊥; IsHomeomorph Φ) ∧ ∀ u i, p (Φ (u, i)) = u := by
  obtain ⟨b, hb, hb₀⟩ := (htr B hB hBc hBne subset_rfl).nonempty
  have hAcon : IsConnected A := ⟨⟨a₀, ha₀⟩, hAc.isPreconnected⟩
  let Ω : Set T := {u | u.1.2 ∈ B₀}
  have htailB (u : T) : u.1.2 ∈ B := (hTs u.2).2
  have hΩ : IsOpen Ω := hB₀.preimage (continuous_snd.comp continuous_subtype_val)
  -- the trace of `Ω` on small boxes is connected
  have htrace {A₁ : Set E₁} {B₁ : Set E₂} (hA₁ : IsPreconnected A₁) (hB₁ : IsOpen B₁) (hB₁c : Convex ℝ B₁) (hB₁n : B₁.Nonempty) (hB₁B : B₁ ⊆ B)
      (hsub : A₁ ×ˢ B₁ ⊆ A ×ˢ B) : IsPreconnected (Subtype.val ⁻¹' (A₁ ×ˢ B₁) ∩ Ω : Set T) := by
    have h2 := hA₁.prod (htr B₁ hB₁ hB₁c hB₁n hB₁B).isPreconnected
    have h3 : (Subtype.val : T → E₁ × E₂) '' (Subtype.val ⁻¹' (A₁ ×ˢ B₁) ∩ Ω) = A₁ ×ˢ (B₁ ∩ B₀) := by
      ext z
      constructor
      · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
        exact ⟨hu.1, hu.2, hu'⟩
      · rintro ⟨hz0, hzB, hzg⟩
        have hzbox : z ∈ A₁ ×ˢ B₁ := ⟨hz0, hzB⟩
        exact ⟨⟨z, hTg z (hsub hzbox) hzg⟩, ⟨hzbox, hzg⟩, rfl⟩
    rw [← h3] at h2
    exact (IsInducing.subtypeVal.isPreconnected_image).mp h2
  have hd : Dense Ω := by
    intro u
    rw [mem_closure_iff]
    intro O hO huO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp (hO'.inter hT) u.1 ⟨huO, u.2⟩
    have hsub : Metric.ball u.1.2 ε ⊆ B := fun z hz ↦ by
      have h1 : (u.1.1, z) ∈ Metric.ball u.1 ε := by
        rw [← Prod.mk.eta (p := u.1), ← ball_prod_same]
        exact ⟨Metric.mem_ball_self hε, hz⟩
      exact (hTs (hεO h1).2).2
    obtain ⟨z, hz, hz₀⟩ := (htr _ Metric.isOpen_ball (convex_ball _ _) ⟨_, Metric.mem_ball_self hε⟩ hsub).nonempty
    have h1 : (u.1.1, z) ∈ Metric.ball u.1 ε := by
      rw [← Prod.mk.eta (p := u.1), ← ball_prod_same]
      exact ⟨Metric.mem_ball_self hε, hz⟩
    exact ⟨⟨(u.1.1, z), (hεO h1).2⟩, (hεO h1).1, hz₀⟩
  have hTcon : IsPreconnected T := by
    have h1 : IsPreconnected (Subtype.val ⁻¹' (A ×ˢ B) ∩ Ω : Set T) := htrace hAcon.isPreconnected hB hBc hBne subset_rfl subset_rfl
    have h2 : (Subtype.val ⁻¹' (A ×ˢ B) : Set T) = Set.univ := Set.eq_univ_of_forall fun u ↦ hTs u.2
    rw [h2, Set.univ_inter] at h1
    have h3 : IsPreconnected (Set.univ : Set T) := h1.subset_closure (Set.subset_univ _) fun u _ ↦ hd u
    have h4 := h3.image _ continuous_subtype_val.continuousOn
    rwa [Set.image_univ, Subtype.range_coe] at h4
  -- the base point
  have hqT : (a₀, b) ∈ T := hTw b hb
  let q : T := ⟨(a₀, b), hqT⟩
  have hqΩ : q ∈ Ω := hb₀
  have hpath : IsPathConnected T := (hT.isConnected_iff_isPathConnected).mp ⟨⟨_, hqT⟩, hTcon⟩
  have hTpath : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp hpath
  have hTlc : LocallyCompactSpace T := hT.locallyCompactSpace
  have := weaklyLocallyCompactSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  -- small neighbourhoods
  have htr' : ∀ u ∉ Ω, RiemannExtension.HasPreconnectedTraces Ω u := by
    intro u _ W hW
    obtain ⟨W', hW', hWW'⟩ := mem_nhds_subtype T u W |>.mp hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hW' ((hA.prod hB).mem_nhds (hTs u.2)))
    have hball : Metric.ball u.1.1 ε ×ˢ Metric.ball u.1.2 ε = Metric.ball u.1 ε := ball_prod_same _ _ _
    have hsub : Metric.ball u.1.1 ε ×ˢ Metric.ball u.1.2 ε ⊆ A ×ˢ B := fun z hz ↦ (hεW (hball ▸ hz)).2
    refine ⟨Subtype.val ⁻¹' (Metric.ball u.1.1 ε ×ˢ Metric.ball u.1.2 ε),
      (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage continuous_subtype_val,
      ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, fun x hx ↦ hWW' (hεW (hball ▸ hx)).1, ?_⟩
    refine htrace (convex_ball _ _).isPreconnected Metric.isOpen_ball (convex_ball _ _) ⟨_, Metric.mem_ball_self hε⟩ (fun z hz ↦ ?_) hsub
    exact (hsub (Set.mk_mem_prod (Metric.mem_ball_self hε) hz)).2
  -- the contraction
  let a : unitInterval → ℝ := fun t ↦ max 0 (2 * (t : ℝ) - 1)
  let a' : unitInterval → ℝ := fun t ↦ min 1 (2 * (t : ℝ))
  have ha (t) : 0 ≤ a t ∧ a t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (by have := t.2.2; linarith)⟩
  have ha' (t) : 0 ≤ a' t ∧ a' t ≤ 1 := ⟨le_min zero_le_one (by have := t.2.1; linarith), min_le_left _ _⟩
  let h (t : unitInterval) (z : E₁ × E₂) : E₁ × E₂ := (a₀ + (a t) • (z.1 - a₀), b + (a' t) • (z.2 - b))
  have hmemA (t) {z} (hz : z ∈ A ×ˢ B) : a₀ + (a t) • (z.1 - a₀) ∈ A := hAc.add_smul_sub_mem ha₀ hz.1 ⟨(ha t).1, (ha t).2⟩
  have hmemB (t) {z} (hz : z ∈ A ×ˢ B) : b + (a' t) • (z.2 - b) ∈ B := hBc.add_smul_sub_mem hb hz.2 ⟨(ha' t).1, (ha' t).2⟩
  have hmemT (t : unitInterval) (u : Ω) : h t u.1.1 ∈ T := by
    rcases le_total (2 * (t : ℝ)) 1 with ht | ht
    · have h1 : a t = 0 := max_eq_left (by linarith)
      have h2 : h t u.1.1 = (a₀, b + (a' t) • (u.1.1.2 - b)) := by
        simp only [h, h1, zero_smul, add_zero]
      rw [h2]
      exact hTw _ (hmemB t (hTs u.1.2))
    · have h1 : a' t = 1 := min_eq_left ht
      have h2 : (h t u.1.1).2 = u.1.1.2 := by
        simp only [h, h1, one_smul, add_sub_cancel]
      refine hTg _ ⟨hmemA t (hTs u.1.2), ?_⟩ ?_
      · rw [h2]
        exact htailB u.1
      · rw [h2]
        exact u.2
  have hcont : Continuous fun x : unitInterval × Ω ↦ h x.1 x.2.1.1 := by
    have hz : Continuous fun x : unitInterval × Ω ↦ (x.2.1.1 : E₁ × E₂) := by fun_prop
    have hac : Continuous fun x : unitInterval × Ω ↦ a x.1 := continuous_const.max (by fun_prop)
    have hac' : Continuous fun x : unitInterval × Ω ↦ a' x.1 := continuous_const.min (by fun_prop)
    refine Continuous.prodMk ?_ ?_
    · exact continuous_const.add (hac.smul ((continuous_fst.comp hz).sub continuous_const))
    · exact continuous_const.add (hac'.smul ((continuous_snd.comp hz).sub continuous_const))
  let H : C(unitInterval × Ω, T) := ⟨fun x ↦ ⟨h x.1 x.2.1.1, hmemT x.1 x.2⟩, hcont.subtype_mk _⟩
  refine exists_homeomorph_prod_of_nullHomotopic hp hfin hΩ hd htr' q hqΩ H (fun z ↦ Subtype.ext ?_) (fun z ↦ Subtype.ext ?_)
    fun t ↦ Subtype.ext ?_
  · have h1 : a 0 = 0 := by simp [a]
    have h2 : a' 0 = 0 := by simp [a']
    change h 0 z.1.1 = (a₀, b)
    simp only [h, h1, h2, add_zero, zero_smul]
  · have h1 : a 1 = 1 := by simp [a]; norm_num
    have h2 : a' 1 = 1 := by simp [a']
    change h 1 z.1.1 = z.1.1
    simp only [h, h1, h2, one_smul, add_sub_cancel]
  · change h t (a₀, b) = (a₀, b)
    simp only [h, sub_self, add_zero, smul_zero]

end Topology

/-- A trivial covering of the complement of `Y` extends to an étale covering. -/
lemma exists_trivial_normalExtension {X₁ U'₁ : LocallyRingedSpace.{0}} [T2Space X₁.toPresheafedSpace]
    {s₁ : X₁ ⟶ specField ℂ} (hX₁ : IsAnalyticSpaceOver ℂ X₁ s₁) (hn : IsNormalSpace X₁) {Y₁ : Set X₁} (hY₁ : IsClosed Y₁)
    (r₁ : U'₁ ⟶ X₁) (hl : IsLocalIsomorphism r₁) {F : Type} [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (Φ : {x : X₁ // x ∉ Y₁} × F → U'₁) (hΦ : IsHomeomorph Φ) (hΦr : ∀ x i, r₁.base (Φ (x, i)) = x.1) :
    ∃ N : NormalExtension s₁ r₁ hY₁, IsLocalIsomorphism N.p := by
  let p : C(X₁.toTopCat × F, X₁.toTopCat) := ⟨Prod.fst, continuous_fst⟩
  have hpfin : ∀ x, (p ⁻¹' {x}).Finite := fun x ↦ by
    have h1 : (p ⁻¹' {x}) = (fun i : F ↦ ((x, i) : X₁.toTopCat × F)) '' Set.univ := by
      ext ⟨x', i⟩
      constructor
      · rintro (rfl : x' = x)
        exact ⟨i, trivial, rfl⟩
      · rintro ⟨i', -, h⟩
        exact (congrArg Prod.fst h).symm
    rw [h1]
    exact Set.finite_univ.image _
  have hploc : IsLocalHomeomorph p := by
    refine IsLocalHomeomorph.mk _ fun x ↦ ?_
    have h2 : IsOpenEmbedding fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F) := by
      refine ⟨.of_comp (by fun_prop) continuous_fst .id, ?_⟩
      have h3 : Set.range (fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F)) = Prod.snd ⁻¹' {x.2} := by
        ext ⟨u, e⟩
        simp [eq_comm]
      rw [h3]
      exact (isOpen_discrete _).preimage continuous_snd
    have h4 : IsLocalHomeomorphOn p ((fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F)) '' Set.univ) :=
      IsLocalHomeomorphOn.of_comp_right (f := fun u : X₁.toTopCat ↦ ((u, x.2) : X₁.toTopCat × F))
        (Homeomorph.refl X₁.toTopCat).isLocalHomeomorph.isLocalHomeomorphOn h2.isLocalHomeomorph.isLocalHomeomorphOn
    obtain ⟨φ, hφ, hφ'⟩ := h4 x ⟨x.1, Set.mem_univ _, rfl⟩
    exact ⟨φ, hφ, fun y _ ↦ congrFun hφ' y⟩
  have hpclosed : IsClosedMap p := by
    have : CompactSpace F := Finite.compactSpace
    exact isClosedMap_fst_of_compactSpace
  let Z := ofLocalHomeomorph p
  let pZ : Z ⟶ X₁ := toBaseOfLocalHomeomorph p
  have hpZl : IsLocalIsomorphism pZ := isLocalIsomorphism_toBaseOfLocalHomeomorph hploc
  have hpZf : IsFiniteMap pZ := isFiniteMap_of_isClosedMap pZ hpclosed hpfin
  have hX2 : T2Space X₁.toTopCat := ‹T2Space X₁.toPresheafedSpace›
  -- the part over the complement
  let P := Z.restrict (partOver pZ hY₁).isOpenEmbedding
  let w : P → X₁.toTopCat × F := fun z ↦ (partOverι pZ hY₁).base z
  have hwc : Continuous w := (partOverι pZ hY₁).base.hom.continuous
  let Ψ : P → U'₁ := fun z ↦ Φ (⟨(w z).1, z.2⟩, (w z).2)
  have hΨr (z : P) : r₁.base (Ψ z) = (partOverι pZ hY₁ ≫ pZ).base z := hΦr _ _
  have hΨc : Continuous Ψ := by
    refine hΦ.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_fst.comp hwc).subtype_mk _
    · exact continuous_snd.comp hwc
  have hPl : IsLocalIsomorphism (partOverι pZ hY₁ ≫ pZ) := (isLocalIsomorphism_of_isOpenImmersion _).comp hpZl
  have hΨl : IsLocalHomeomorph Ψ := by
    refine IsLocalHomeomorph.of_comp (g := r₁.base) ?_ (LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hl) hΨc
    have h1 : ⇑r₁.base ∘ Ψ = ⇑(partOverι pZ hY₁ ≫ pZ).base := funext hΨr
    rw [h1]
    exact LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hPl
  have hΨinj : Function.Injective Ψ := by
    intro z z' h
    have h1 := hΦ.injective h
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h2) h3)
  have hΨsurj : Function.Surjective Ψ := by
    intro x
    obtain ⟨⟨u, i⟩, rfl⟩ := hΦ.surjective x
    exact ⟨⟨(u.1, i), u.2⟩, rfl⟩
  have hΨ : IsHomeomorph Ψ := ⟨hΨc, hΨl.isOpenMap, hΨinj, hΨsurj⟩
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hl
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hPl
  obtain ⟨e, he⟩ := exists_iso_of_homeomorph (partOverι pZ hY₁ ≫ pZ) r₁ (hΨ.homeomorph Ψ) hΨr
  exact ⟨
    { X' := Z
      p := pZ
      t2 := inferInstanceAs (T2Space (X₁.toTopCat × F))
      isAnalytic := hX₁.of_isLocalIsomorphism hpZl
      isNormal := hn.of_isLocalIsomorphism hpZl
      isFiniteCovering := ⟨hpZf, fun _ _ hY ↦ interior_preimage_of_isLocalIsomorphism hpZl hY⟩
      e := e
      e_comp := he }, hpZl⟩

end SGA.SGA1.ExposeXII
