/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.FundamentalGroupFP
import SGA.SGA1.ExposeIX.DescentFinitePresentation
import SGA.SGA1.ExposeX.TopologicallyFiniteCharZeroDescent
import SGA.SGA1.ExposeXII.RiemannHigherNormal

/-!
# SGA 1, IX.5.7: the fundamental group of a proper scheme in characteristic `0`

IX.5.7: in characteristic `0` the fundamental group of a proper scheme over an algebraically closed
field is topologically finitely presented.

* `isTopologicallyFP_completion`: the profinite completion of a finitely presented group is
  topologically finitely presented.
* `isTopologicallyFP_etaleFundamentalGroup_complex`: IX.5.7 over `ℂ`.
* `isTopologicallyFP_etaleFundamentalGroup_of_charZero`: IX.5.7.

SGA reduces to smooth surfaces by IX.5.3, hyperplane sections and the resolution of surfaces, to
avoid the triangulation of singular varieties. Here there is no reduction: for every proper `X` over
`ℂ`, the space `X(ℂ)` is compact, locally path-connected and semilocally simply connected, so
`π₁(X(ℂ))` is finitely presented (`FundamentalGroup.isFinitelyPresented_of_compactSpace`), and
`π₁(X)` is its profinite completion (XII.5.2). Other fields are reached as in X.2.9: `X` comes
from a countable algebraically closed field, which embeds into `ℂ` (X.1.8).

Universe `0`, because the comparison with `X(ℂ)` is for `Scheme.{0}`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Cardinal

namespace SGA.SGA1.ExposeIX

section Completion

open ProfiniteGrp ProfiniteCompletion

variable (G : Type) [Group G]

/-- The profinite completion of a finitely presented group is topologically finitely presented. -/
theorem isTopologicallyFP_completion [hG : Group.IsFinitelyPresented G] :
    IsTopologicallyFP (completion (GrpCat.of G)) := by
  obtain ⟨n, φ, hφ, R, hR, hker⟩ := hG.out
  let η : G →* completion (GrpCat.of G) := (eta (GrpCat.of G)).hom
  let π : FreeProfiniteGroup (Fin n) →ₜ* completion (GrpCat.of G) :=
    FreeProfiniteGroup.lift fun i ↦ η (φ (FreeGroup.of i))
  let ψ : FreeGroup (Fin n) →* FreeProfiniteGroup (Fin n) := FreeGroup.lift FreeProfiniteGroup.of
  have hψ (x : FreeGroup (Fin n)) : π (ψ x) = η (φ x) := by
    have : π.toMonoidHom.comp ψ = η.comp φ := FreeGroup.ext_hom _ _ fun i ↦ by
      change π (ψ (FreeGroup.of i)) = _
      rw [FreeGroup.lift_apply_of]
      exact FreeProfiniteGroup.lift_of _ i
    exact DFunLike.congr_fun this x
  refine ⟨n, π, ψ '' R, hR.image _, isProfinitePresentation_of_forall ?_ ?_ ?_⟩
  · -- the image is dense and closed
    have hcl : IsClosed (Set.range π) := (isCompact_range π.continuous_toFun).isClosed
    have hd : Dense (Set.range π) := by
      refine (denseRange (GrpCat.of G)).mono ?_
      rintro _ ⟨g, rfl⟩
      obtain ⟨x, rfl⟩ := hφ g
      exact ⟨ψ x, hψ x⟩
    exact Set.range_eq_univ.1 (hcl.closure_eq ▸ hd.closure_eq)
  · rintro _ ⟨r, hr, rfl⟩
    have : r ∈ φ.ker := hker ▸ Subgroup.subset_normalClosure hr
    rw [hψ, show φ r = 1 from this, map_one]
  · intro U hU hUo hRU x hx
    -- the finite quotient by `U` is a quotient of `G`
    have hfin : Finite (FreeProfiniteGroup (Fin n) ⧸ U) := U.quotient_finite_of_isOpen hUo
    let _ : TopologicalSpace (FreeProfiniteGroup (Fin n) ⧸ U) := ⊥
    have : DiscreteTopology (FreeProfiniteGroup (Fin n) ⧸ U) := ⟨rfl⟩
    let q : FreeProfiniteGroup (Fin n) →* FreeProfiniteGroup (Fin n) ⧸ U := QuotientGroup.mk' U
    have hqc : Continuous q := by
      rw [continuous_discrete_rng]
      intro b
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective U b
      have : q ⁻¹' {q y} = (fun z ↦ y⁻¹ * z) ⁻¹' (U : Set (FreeProfiniteGroup (Fin n))) := by
        ext z
        change QuotientGroup.mk z = (QuotientGroup.mk y : FreeProfiniteGroup (Fin n) ⧸ U) ↔ _
        rw [eq_comm, QuotientGroup.eq]
        rfl
      rw [this]
      exact hUo.preimage (continuous_const_mul _)
    have hkill : φ.ker ≤ (q.comp ψ).ker := by
      rw [← hker]
      refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
      exact (QuotientGroup.eq_one_iff _).2 (hRU ⟨r, hr, rfl⟩)
    let f : G →* FreeProfiniteGroup (Fin n) ⧸ U := φ.liftOfSurjective hφ ⟨q.comp ψ, hkill⟩
    have hf (y) : f (φ y) = q (ψ y) :=
      MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hφ)
        ⟨q.comp ψ, hkill⟩ y
    let P : ProfiniteGrp.{0} := ProfiniteGrp.of (FreeProfiniteGroup (Fin n) ⧸ U)
    let F : completion (GrpCat.of G) ⟶ P := lift (GrpCat.ofHom f)
    have hF (g : G) : F.hom (η g) = f g :=
      congr($(lift_eta (P := P) (GrpCat.ofHom f)).hom g)
    let F' : completion (GrpCat.of G) →ₜ* FreeProfiniteGroup (Fin n) ⧸ U := F.hom
    have hcomp : F'.comp π = ⟨q, hqc⟩ := FreeProfiniteGroup.hom_ext fun i ↦ by
      change F' (π (.of i)) = q (.of i)
      have h₁ : ψ (FreeGroup.of i) = FreeProfiniteGroup.of i := FreeGroup.lift_apply_of
      rw [← h₁, hψ, ← hf]
      exact hF _
    have h₁ : F' (π x) = q x := DFunLike.congr_fun hcomp x
    rw [show π x = 1 from hx, map_one] at h₁
    exact (QuotientGroup.eq_one_iff x).1 h₁.symm

end Completion

/-- IX.5.7 over `ℂ`: the fundamental group of a proper connected scheme over `ℂ` (with arbitrary
singularities) is topologically finitely presented, at every geometric point. Universe `0`. -/
theorem isTopologicallyFP_etaleFundamentalGroup_complex (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [ConnectedSpace X] (Ω : Type) [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω x) := by
  have : ConnectedSpace (ExposeXII.SchemePoints ℂ X) :=
    ExposeXII.SchemePoints.connectedComparison X ‹_›
  have := ExposeXII.SchemePoints.locallyPathConnectedSpace X
  have : PathConnectedSpace (ExposeXII.SchemePoints ℂ X) := .of_locallyPathConnectedSpace
  have : CompactSpace (ExposeXII.SchemePoints ℂ X) :=
    ExposeXII.SchemePoints.compactSpace_of_isProper
  have : T2Space (ExposeXII.SchemePoints ℂ X) := ExposeXII.SchemePoints.t2Space ℂ X
  have : SemilocallySimplyConnectedSpace (ExposeXII.SchemePoints ℂ X) :=
    ExposeXII.SchemePoints.semilocallySimplyConnectedSpace X
  let p : ExposeXII.SchemePoints ℂ X := Classical.arbitrary _
  have : Group.IsFinitelyPresented (FundamentalGroup (ExposeXII.SchemePoints ℂ X) p) :=
    FundamentalGroup.isFinitelyPresented_of_compactSpace p
  obtain ⟨e⟩ := ExposeXII.schemeFundamentalGroupComparisonStatement X ‹_› p
  obtain ⟨e'⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv ℂ Ω p.1 x
  exact ((isTopologicallyFP_completion _).congr e.symm).congr e'

/-- For `X` proper and connected over an algebraically closed field `k`, and `K` an algebraically
closed extension of `k`, `π₁(X_K)` is topologically finitely presented if and only if `π₁(X)` is
(X.1.8). -/
theorem isTopologicallyFP_etaleFundamentalGroup_pullback_iff.{u} (k K : Type u)
    [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [ConnectedSpace X] {Ω₀ : Type u} [Field Ω₀]
    [IsSepClosed Ω₀] (x : Spec (.of Ω₀) ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω y) ↔
      IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω₀ x) := by
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let φ := ExposeV.etaleFundamentalGroup.map Ω (pullback.fst s ρ) y
  have hφ : Continuous φ := ExposeV.etaleFundamentalGroup.continuous_map Ω (pullback.fst s ρ) y
  have hb := ExposeX.bijective_map_pullback_fst k K s Ω y
  let E : ExposeV.etaleFundamentalGroup Ω y ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω (y ≫ pullback.fst s ρ) :=
    { toMulEquiv := MulEquiv.ofBijective φ hb
      continuous_toFun := hφ
      continuous_invFun :=
        (hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hb)).symm.continuous }
  obtain ⟨e⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv Ω Ω₀
    (y ≫ pullback.fst s ρ) x
  exact ⟨fun h ↦ (h.congr E).congr e, fun h ↦ (h.congr e.symm).congr E.symm⟩

/-- IX.5.7 for fields of characteristic `0` and cardinality `≤ 𝔠`. Universe `0`. -/
theorem isTopologicallyFP_etaleFundamentalGroup_of_mk_le_continuum (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] (hk : #k ≤ 𝔠) {X : Scheme.{0}} (s : X ⟶ Spec (.of k))
    [IsProper s] [ConnectedSpace X] (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) :
    IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω x) := by
  obtain ⟨φ⟩ := Complex.nonempty_ringHom_of_mk_le_continuum k hk
  let _ : Algebra k ℂ := φ.toAlgebra
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k ℂ))
  have : GeometricallyConnected s := geometricallyConnected_of_isAlgClosed s
  have : ConnectedSpace ↥(pullback s ρ) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd s ρ)
  let _ : (pullback s ρ).Over (Spec (.of ℂ)) := ⟨pullback.snd s ρ⟩
  have : IsProper (pullback s ρ ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (pullback.snd s ρ))
  obtain ⟨y⟩ : Nonempty ↥(pullback s ρ) := inferInstance
  let t := ExposeV.geometricPointAt _ y
  exact (isTopologicallyFP_etaleFundamentalGroup_pullback_iff k ℂ s x t).1
    (isTopologicallyFP_etaleFundamentalGroup_complex (pullback s ρ) _ t)

/-- **IX.5.7**: let `k` be an algebraically closed field of characteristic `0` and `X` a proper
connected `k`-scheme. The fundamental group of `X` is topologically finitely presented, at every
geometric point. Universe `0`. -/
theorem isTopologicallyFP_etaleFundamentalGroup_of_charZero (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) [IsProper s] [ConnectedSpace X]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsTopologicallyFP (ExposeV.etaleFundamentalGroup Ω x) := by
  obtain ⟨k₀, X₀, q₀, e, hk₀, hc, hq₀, -, -, h⟩ :=
    Scheme.exists_isPullback_of_isAlgClosed_countable k s
  have : IsAlgClosed k₀ := hk₀
  let ρ : Spec (.of k) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ k))
  have : Flat ρ := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  have : Surjective ρ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  have : UniversallySubmersive ρ := inferInstance
  have h' : IsPullback e s q₀ ρ := h
  have : IsProper q₀ := isProper_of_isPullback h'.flip ‹_›
  have he : Surjective e := MorphismProperty.of_isPullback h'.flip ‹Surjective ρ›
  have : ConnectedSpace X₀ := he.surj.connectedSpace e.continuous
  have hk₀c : #k₀ ≤ 𝔠 := (Cardinal.mk_le_aleph0_iff.mpr hc).trans Cardinal.aleph0_le_continuum
  have h₀ := isTopologicallyFP_etaleFundamentalGroup_of_mk_le_continuum k₀ hk₀c q₀ Ω (x ≫ e)
  -- `X` is isomorphic to `X₀ ⊗_{k₀} k`
  have : ConnectedSpace ↥(pullback q₀ ρ) :=
    h'.isoPullback.hom.surjective.connectedSpace h'.isoPullback.hom.continuous
  have h₁ := (isTopologicallyFP_etaleFundamentalGroup_pullback_iff k₀ k q₀ (x ≫ e)
    (x ≫ h'.isoPullback.hom)).2 h₀
  have hb : Function.Bijective (ExposeV.etaleFundamentalGroup.map Ω h'.isoPullback.hom x) :=
    bijective_etaleFundamentalGroup_map_of_isFinite h'.isoPullback.hom Ω x
  have hφ : Continuous (ExposeV.etaleFundamentalGroup.map Ω h'.isoPullback.hom x) :=
    ExposeV.etaleFundamentalGroup.continuous_map Ω h'.isoPullback.hom x
  let E : ExposeV.etaleFundamentalGroup Ω x ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω (x ≫ h'.isoPullback.hom) :=
    { toMulEquiv := MulEquiv.ofBijective _ hb
      continuous_toFun := hφ
      continuous_invFun :=
        (hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)).symm.continuous }
  exact h₁.congr E.symm

end SGA.SGA1.ExposeIX
