/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupSystemExists
import SGA.SGA1.ExposeXIII.RigidPrincipalCoverings

/-!
# SGA 1, Exposé XIII, 4.5: `π₁^L(X/S, g)` as a system of finite étale group schemes

Let `o` be a section of `f : X ⟶ S`, and suppose that `1 → π₁^L(X_s) → π'₁(X) → π₁(S) → 1` is exact (XIII 4.3). The group `π₁(S)` acts on `π₁^L(X_s)` by the section.

* `continuous_action_of_section`: this action is continuous (group theory).
* `exists_fundamentalGroupSystem`: there is a strict projective system of finite étale group schemes over `S` whose limit of points is `π₁^L(X_s)`, with this action. SGA writes
  `π₁^L(X/S, g)` for this system.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

attribute [local instance] SGA.SGA1.ExposeXI.instTopologicalSpacePts SGA.SGA1.ExposeXI.instDiscreteTopologyPts

section Groups

/-- Let `j : N → P` be an injective continuous homomorphism, with `N` compact and `P` separated. If `Γ` acts on `N` by conjugation with the values of a continuous map `Γ → P`,
the action is continuous. -/
theorem continuous_action_of_section {Γ N P : Type*} [Group Γ] [TopologicalSpace Γ] [Group N] [TopologicalSpace N] [CompactSpace N] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [T2Space P] {j : N →* P} (hj : Continuous j) (hinj : Function.Injective j) {w : Γ → P} (hw : Continuous w) (φ : Γ →* MulAut N)
    (hφ : ∀ γ n, j (φ γ n) = w γ * j n * (w γ)⁻¹) : Continuous fun q : Γ × N ↦ φ q.1 q.2 := by
  have hemb : Topology.IsClosedEmbedding j := hj.isClosedEmbedding hinj
  rw [hemb.isInducing.continuous_iff]
  have h₁ : (j ∘ fun q : Γ × N ↦ φ q.1 q.2) = fun q ↦ w q.1 * j q.2 * (w q.1)⁻¹ := funext fun q ↦ hφ q.1 q.2
  rw [h₁]
  exact ((hw.comp continuous_fst).mul (hj.comp continuous_snd)).mul (hw.comp continuous_fst).inv

/-- In the maximal pro-`L` quotient, the open subgroups have intersection `1`. -/
lemma exists_openSubgroup_proLQuotient {L : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ProLQuotient L G) (hn : n ≠ 1) :
    ∃ V : Subgroup (ProLQuotient L G), IsOpen (V : Set (ProLQuotient L G)) ∧ n ∉ V := by
  induction n using QuotientGroup.induction_on with
  | H x =>
    have hx : x ∉ proLKernel L G := fun h ↦ hn ((QuotientGroup.eq_one_iff x).2 h)
    rw [proLKernel, Subgroup.mem_iInf] at hx
    push Not at hx
    obtain ⟨M, hM⟩ := hx
    rw [Subgroup.mem_iInf] at hM
    push Not at hM
    obtain ⟨h, hxM⟩ := hM
    have hle : proLKernel L G ≤ M := iInf₂_le M h
    refine ⟨M.map (QuotientGroup.mk' _), ?_, ?_⟩
    · exact QuotientGroup.isOpenMap_coe _ h.2.1
    · rintro ⟨y, hy, hyx⟩
      have h₁ : y⁻¹ * x ∈ proLKernel L G := QuotientGroup.eq.1 hyx
      have h₂ : y * (y⁻¹ * x) ∈ M := mul_mem hy (hle h₁)
      rw [mul_inv_cancel_left] at h₂
      exact hxM h₂

end Groups

section Scheme

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {L : Set ℕ} [ConnectedSpace X] [ConnectedSpace S]

/-- **XIII 4.5**: let `o` be a section of `f : X ⟶ S`, and `a` a geometric point of a fibre `X_s` which lies on the section. Suppose that
`1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact (XIII 4.3). There is a strict projective system of finite étale group schemes over `S`, such that the limit of the groups of
points over the base point is `π₁^L(X_s, a)`. The action of `π₁(S, a)` on this limit is the action given by the section: `w` is a section of `π₁(X) → π₁(S)` with the same image as
the map given by `o`, and `γ` sends the class of `y` to the class of `y'`, if `y'` is equal to `w(γ) y w(γ)⁻¹` in `π'₁(X)`. This system is `π₁^L(X/S, o)`.

(That the system is determined by its limit is `FiniteEtaleGroupSystem.exists_hom_of_continuous` and `FiniteEtaleGroupSystem.comp_eq_of_points_eq`.) -/
theorem exists_fundamentalGroupSystem (ho : o ≫ f = 𝟙 S) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)]
    (a : Spec (.of Ω) ⟶ pullback f s) (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s))) :
    ∃ w : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* FundamentalGroup (a ≫ pullback.fst f s), Continuous w ∧
      (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω ha).conjAut.toMonoidHom.comp (FundamentalGroup.map o ((a ≫ pullback.fst f s) ≫ f))).range ∧
      ∃ (I : Type (u + 1)) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (T : FiniteEtaleGroupSystem S I)
        (ε : ProLQuotient L (FundamentalGroup a) ≃* T.points ((a ≫ pullback.fst f s) ≫ f)), IsHomeomorph ε ∧
        ∀ (γ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) (y y' : FundamentalGroup a),
          (FundamentalGroup.map (pullback.fst f s) a y')⁻¹ * (w γ * FundamentalGroup.map (pullback.fst f s) a y * (w γ)⁻¹) ∈
            primeKernel L (FundamentalGroup.map f (a ≫ pullback.fst f s)) → ε (QuotientGroup.mk y') = γ • ε (QuotientGroup.mk y) := by
  obtain ⟨w, hwc, hw, hr⟩ := exists_continuous_section_fundamentalGroup ho (a ≫ pullback.fst f s) ha
  refine ⟨w, hwc, hw, hr, ?_⟩
  let x := a ≫ pullback.fst f s
  let Γ := FundamentalGroup (x ≫ f)
  let N := ProLQuotient L (FundamentalGroup a)
  let h := FundamentalGroup.map f x
  let h' := FundamentalGroup.map (pullback.fst f s) a
  have hh' : Continuous h' := FundamentalGroup.continuous_map _ _
  obtain ⟨φ, e, he, he'⟩ := exists_semidirectProduct_of_isProLShortExact h' h hh' hex w hw
  let j : N →* PrimeQuotient L h := proLToPrimeQuotient L h' h hh' hex.1.1
  have hinj : Function.Injective j := ((isProLShortExact_iff h' h hh' hex.1.1).1 hex).1
  have hjc : Continuous j := continuous_quot_lift _ ((continuous_quot_mk (r := _)).comp hh')
  have hcl : IsClosed (primeKernel L h : Set (FundamentalGroup x)) := isClosed_primeKernel L h (FundamentalGroup.continuous_map _ _)
  have hT3 : T3Space (PrimeQuotient L h) := inferInstance
  have hφ (γ : Γ) (n : N) : j (φ γ n) = (w γ : PrimeQuotient L h) * j n * (w γ : PrimeQuotient L h)⁻¹ := by
    rw [← he, ← he, ← he', SemidirectProduct.inl_aut, map_mul, map_mul, map_inv, map_inv]
  let _ : MulDistribMulAction Γ N := MulDistribMulAction.compHom N φ
  have hact : ContinuousSMul Γ N := ⟨continuous_action_of_section hjc hinj ((continuous_quot_mk (r := _)).comp hwc) φ hφ⟩
  obtain ⟨I, hI₁, hI₂, hI₃, T, ε, hε, hεs⟩ := exists_finiteEtaleGroupSystem (x ≫ f) N exists_openSubgroup_proLQuotient
  refine ⟨I, hI₁, hI₂, hI₃, T, ε, hε, fun γ y y' hy ↦ ?_⟩
  rw [← hεs]
  congr 1
  refine hinj ?_
  refine Eq.trans ?_ (hφ γ (QuotientGroup.mk y)).symm
  exact QuotientGroup.eq.2 hy

end Scheme

end SGA.SGA1.ExposeXIII
