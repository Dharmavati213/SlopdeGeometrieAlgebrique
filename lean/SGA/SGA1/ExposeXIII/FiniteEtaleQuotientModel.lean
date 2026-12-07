/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FiniteEtaleGroupOfAction

/-!
# SGA 1, Exposé XIII, 4.5: two lemmas about finite étale schemes and their points

* `surjective_left_of_pts`: a map of finite étale schemes over a connected scheme is surjective if it is surjective on the points over `s`.
* `exists_finiteEtaleGroup_pts_of_finite`: a finite group, in any universe, with a continuous action of `π₁(S, s)` is the group of points of a finite étale group scheme.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj PreGaloisCategory AlgebraicGeometry
open SGA.SGA1.ExposeXI

namespace SGA.SGA1.ExposeXIII

variable {S : Scheme.{u}} [ConnectedSpace S] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- A finite étale scheme over a connected scheme is empty if it has no points over `s`. -/
lemma isEmpty_of_forall_point {C : Scheme.{u}} (g : C ⟶ S) (h₁ : IsFinite g) (h₂ : Etale g) (h : ∀ c : Spec (.of Ω) ⟶ C, c ≫ g ≠ s) : IsEmpty C := by
  let E : ExposeV.FEt S := MorphismProperty.Over.mk ⊤ g ⟨h₁, h₂⟩
  have hE : IsEmpty ((ExposeV.FEt.fiber Ω s).obj E) := ⟨fun z ↦ h (ExposeV.FEt.fiberPoint Ω z) (ExposeV.FEt.fiberPoint_comp Ω z)⟩
  exact ExposeV.FEt.isEmpty_of_isEmpty_fiber Ω s E hE

/-- A finite étale map to a finite étale scheme over a connected scheme is surjective, if it is surjective on the points over `s`. -/
lemma surjective_of_points {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Etale f] (g : Y ⟶ S) [IsFinite g] [Etale g]
    (h : ∀ p : Spec (.of Ω) ⟶ Y, p ≫ g = s → ∃ q : Spec (.of Ω) ⟶ X, q ≫ f = p) : Surjective f := by
  -- the complement of the image is open and closed
  let C : Y.Opens := ⟨(Set.range f)ᶜ, f.isClosedMap.isClosed_range.isOpen_compl⟩
  have hCr : Set.range C.ι = (Set.range f)ᶜ := Scheme.Opens.range_ι C
  have hCc : IsClosedImmersion C.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [hCr]
    exact f.isOpenMap.isOpen_range.isClosed_compl)
  have hem : IsEmpty (C : Scheme.{u}) := by
    refine isEmpty_of_forall_point s (C.ι ≫ g) inferInstance inferInstance fun c hc ↦ ?_
    obtain ⟨q, hq⟩ := h (c ≫ C.ι) ((Category.assoc _ _ _).trans hc)
    have h₃ : C.ι (c (IsLocalRing.closedPoint Ω)) ∈ Set.range f :=
      ⟨q (IsLocalRing.closedPoint Ω), (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($hq (IsLocalRing.closedPoint Ω))).trans (Scheme.Hom.comp_apply _ _ _))⟩
    have h₄ : C.ι (c (IsLocalRing.closedPoint Ω)) ∈ Set.range C.ι := ⟨_, rfl⟩
    rw [hCr] at h₄
    exact h₄ h₃
  refine ⟨fun y ↦ ?_⟩
  by_contra hy
  exact hem.elim ⟨y, hy⟩

/-- A map of finite étale schemes over a connected scheme is surjective, if it is surjective on the points over `s`. -/
theorem surjective_left_of_pts {X Y : Over S} [hX : IsFiniteEtale X] [hY : IsFiniteEtale Y] (f : X ⟶ Y) (h : ∀ p : Pts s Y, ∃ q : Pts s X, q ≫ f = p) :
    Surjective f.left := by
  have hw : f.left ≫ Y.hom = X.hom := Over.w f
  have hXf : IsFinite X.hom := hX.out.1
  have hXe : Etale X.hom := hX.out.2
  have hYf : IsFinite Y.hom := hY.out.1
  have hYe : Etale Y.hom := hY.out.2
  have hfin : IsFinite (f.left ≫ Y.hom) := by rw [hw]; exact hXf
  have hfe : Etale (f.left ≫ Y.hom) := by rw [hw]; exact hXe
  have hff : IsFinite f.left := IsFinite.of_comp f.left Y.hom
  have het : Etale f.left := Etale.of_comp f.left Y.hom
  refine surjective_of_points s f.left Y.hom fun p hp ↦ ?_
  obtain ⟨q, hq⟩ := h (Over.homMk p hp)
  exact ⟨q.left, congrArg (·.left) hq⟩

/-- **XIII 4.5**: a finite group, in any universe, with a continuous action of `π₁(S, s)` is the group of the points over `s` of a finite étale group scheme over `S`. -/
theorem exists_finiteEtaleGroup_pts_of_finite (N : Type v) [Group N] [Finite N] [MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) N] [TopologicalSpace N]
    [DiscreteTopology N] [ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) N] :
    ∃ (G : Over S) (_ : GrpObj G) (_ : IsFiniteEtale G) (e : Pts s G ≃* N), ∀ (σ : Aut (ExposeV.FEt.fiber Ω s)) (p : Pts s G), e (σ • p) = σ • e p := by
  have hsmall : Small.{u} N := Countable.toSmall N
  obtain ⟨M, hM, ⟨ε⟩⟩ : ∃ (M : Type u) (_ : Group M), Nonempty (M ≃* N) := ⟨Shrink.{u} N, inferInstance, ⟨Shrink.mulEquiv⟩⟩
  let _ : MulDistribMulAction (Aut (ExposeV.FEt.fiber Ω s)) M :=
    { smul := fun σ n ↦ ε.symm (σ • ε n)
      one_smul := fun n ↦ by
        change ε.symm ((1 : Aut (ExposeV.FEt.fiber Ω s)) • ε n) = n
        rw [one_smul, ε.symm_apply_apply]
      mul_smul := fun σ τ n ↦ by
        change ε.symm ((σ * τ) • ε n) = ε.symm (σ • ε (ε.symm (τ • ε n)))
        rw [ε.apply_symm_apply, mul_smul]
      smul_mul := fun σ n n' ↦ by
        change ε.symm (σ • ε (n * n')) = ε.symm (σ • ε n) * ε.symm (σ • ε n')
        rw [map_mul, smul_mul', map_mul]
      smul_one := fun σ ↦ by
        change ε.symm (σ • ε 1) = 1
        rw [map_one, smul_one, map_one] }
  let _ : TopologicalSpace M := ⊥
  have hd : DiscreteTopology M := ⟨rfl⟩
  have hf : Finite M := Finite.of_equiv N ε.symm.toEquiv
  have hc : ContinuousSMul (Aut (ExposeV.FEt.fiber Ω s)) M := by
    refine ⟨continuous_prod_of_discrete_right.2 fun n ↦ ?_⟩
    have h₁ : Continuous fun σ : Aut (ExposeV.FEt.fiber Ω s) ↦ σ • ε n := continuous_id.smul continuous_const
    exact (continuous_of_discreteTopology (f := ε.symm)).comp h₁
  obtain ⟨G, hG, hGf, e, he⟩ := exists_finiteEtaleGroup_pts s M
  refine ⟨G, hG, hGf, e.trans ε, fun σ p ↦ ?_⟩
  change ε (e (σ • p)) = σ • ε (e p)
  rw [he]
  exact ε.apply_symm_apply _

end SGA.SGA1.ExposeXIII
