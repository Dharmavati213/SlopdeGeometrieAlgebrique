/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.NormalizationFinite
import SGA.Foundations.Projective.BertiniDimension
import SGA.SGA1.ExposeVIII.FreeInvolution
import SGA.SGA1.ExposeVIII.HironakaFreeChart
import SGA.SGA1.ExposeVIII.NonEffectiveDescent
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField

/-!
# SGA 1, Exposé VIII.7.10 (i): the dimension is 3

`NonEffectiveDescent` gives a descent datum that is not effective, for every quadratic Galois extension `k'` of a field `k`. The
scheme is `V ⊗ k'`, where `V` is Hironaka's threefold. SGA says that its dimension is `3`. We add this here.

* `topologicalKrullDim_hironakaThreefold`: `V` has dimension `3`.
* `topologicalKrullDim_pullback_specMap`: a finite extension of the field does not change the dimension.
* `exists_not_isEffective_topologicalKrullDim`: VIII.7.10 (i), with the dimension.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.HironakaConicIdealSheaf Stacks.Examples.HironakaThreefold
open Stacks.Examples.HironakaNotProjective Stacks.Examples.HironakaConicChart

namespace SGA.SGA1.ExposeVIII

open ExposeV (IsRightAction specMap specAction specAction_comp_specMap isRightAction_specAction)

section Dimension

variable (k : Type u) [Field k]

/-- The projective space of dimension `3` has dimension `3`. -/
lemma topologicalKrullDim_projectiveThreeSpace : topologicalKrullDim (projectiveThreeSpace k) = 3 := by
  have hprop : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  rw [← topologicalKrullDim_opens_eq_of_isIntegral (threeSpaceToSpec k) (chartP k).opensRange ⟨_, origin k, rfl⟩]
  have h₁ : topologicalKrullDim (chartP k).opensRange = topologicalKrullDim (Spec (.of (ModelRing k))) :=
    (IsHomeomorph.topologicalKrullDim_eq _ (chartP k).isoOpensRange.hom.homeomorph.isHomeomorph).symm
  have h₂ : topologicalKrullDim (Spec (.of (ModelRing k))) = ringKrullDim (ModelRing k) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  rw [h₁, h₂, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  rfl

/-- VIII.7.10: Hironaka's threefold has dimension `3`. -/
theorem topologicalKrullDim_hironakaThreefold : topologicalKrullDim (hironakaThreefold k) = 3 := by
  have hprop : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  have hη : IsProper (hironakaMorphism k) := isProper_hironakaMorphism k
  rw [topologicalKrullDim_eq_of_isIso_morphismRestrict' (threeSpaceToSpec k) (hironakaMorphism k ≫ threeSpaceToSpec k)
    (hironakaMorphism k) (U := goodOpen k) ⟨_, genericPoint_mem_goodOpen k⟩, topologicalKrullDim_projectiveThreeSpace]

/-- A finite extension of fields does not change the dimension. -/
lemma topologicalKrullDim_pullback_specMap {k} {k' : Type u} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    {V : Scheme.{u}} (p : V ⟶ Spec (.of k)) :
    topologicalKrullDim ↥(pullback p (specMap (.of k') (.of k))) = topologicalKrullDim V := by
  have hfin : IsFinite (specMap (.of k') (.of k)) := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)
  have hfin' : IsFinite (pullback.fst p (specMap (.of k') (.of k))) := inferInstance
  have hsurj : Surjective (specMap (.of k') (.of k)) := inferInstance
  have hsurj' : Surjective (pullback.fst p (specMap (.of k') (.of k))) := inferInstance
  exact le_antisymm (Scheme.Hom.topologicalKrullDim_le_of_isIntegralHom (pullback.fst p (specMap (.of k') (.of k))))
    (topologicalKrullDim_le_of_surjective_of_isClosedMap _ hsurj'.surj (pullback.fst p (specMap (.of k') (.of k))).isClosedMap)

end Dimension

section Main

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']

/-- **VIII.7.10 (i)** (Serre): let `k'` be a quadratic Galois extension of a field `k`. There is a proper and smooth scheme `X'`
over `k'`, of dimension `3`, with a descent datum relative to `Spec k' ⟶ Spec k`, which is not effective.

This is `exists_not_isEffective_of_finrank_eq_two` with the dimension. Here `X'` is `V ⊗ k'`, where `V` is Hironaka's threefold.
SGA says "one can find" an extension: it holds for every quadratic Galois extension. SGA asks for a free action on `V`; this is
not needed, because the action on `V ⊗ k'` is free. -/
theorem exists_not_isEffective_topologicalKrullDim (h2 : Module.finrank k k' = 2) :
    ∃ D : DescentDatum (specMap (.of k') (.of k)), IsProper D.a ∧ Smooth D.a ∧ topologicalKrullDim D.X' = 3 ∧
      ¬ D.IsEffective := by
  have hfd : FiniteDimensional k k' := Module.finite_of_finrank_pos (by omega)
  have hiso := isIso_actionGraph_galois k k'
  have hcard : Nat.card Gal(k'/k) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨γ, hγ1, hγ, hγγ⟩ := exists_of_card_eq_two hcard
  let p : hironakaThreefold k ⟶ Spec (.of k) := hironakaMorphism k ≫ threeSpaceToSpec k
  have hsm : Smooth p := smooth_hironakaThreefold k
  have hprop : IsProper p := by
    have := isProper_hironakaMorphism k
    have : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
    infer_instance
  let w : Gal(k'/k) → (hironakaThreefold k ⟶ hironakaThreefold k) := involutionAct (swapThreefold k)
  have hwγ : w γ = swapThreefold k := involutionAct_of_ne _ hγ1
  have hw (δ : Gal(k'/k)) : w δ ≫ p = p := involutionAct_comp_eq (swapThreefold_comp_toSpec k) δ
  have hwact : IsRightAction w := isRightAction_involutionAct hcard (swapThreefold_comp_swapThreefold k)
  have ht : IsRightAction (twistedAct p w hw) := isRightAction_twistedAct hw hwact.map_one hwact.map_mul
  let D := DescentDatum.ofAction (g := specMap (.of k') (.of k)) (T := specAction (.of k') Gal(k'/k))
    specAction_comp_specMap (a := pullback.snd p (specMap (.of k') (.of k))) (fun δ ↦ twistedAct_snd hw δ)
    isRightAction_specAction ht
  refine ⟨D, inferInstanceAs (IsProper (pullback.snd p _)), inferInstanceAs (Smooth (pullback.snd p _)),
    (topologicalKrullDim_pullback_specMap p).trans (topologicalKrullDim_hironakaThreefold k), fun heff ↦ ?_⟩
  have hfin : IsFinite (specMap (.of k') (.of k)) := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfd)
  -- a rational point of the special line
  obtain ⟨L, g, e, he, j, s, hs, hj, hnot⟩ := exists_line_not_exists_isAffineOpen k
  let v₁ : Spec (.of k) ⟶ hironakaThreefold k := s ≫ j
  have hv₁ : v₁ ≫ p = 𝟙 _ := by rw [Category.assoc, hj, hs]
  let v₂ : Spec (.of k) ⟶ hironakaThreefold k := v₁ ≫ swapThreefold k
  have hv₂ : v₂ ≫ p = 𝟙 _ := by
    rw [Category.assoc]
    exact (congrArg (v₁ ≫ ·) (swapThreefold_comp_toSpec k)).trans hv₁
  -- the points of `V ⊗ k'` over it
  let y₁ : Spec (.of k') ⟶ pullback p (specMap (.of k') (.of k)) :=
    pullback.lift (specMap (.of k') (.of k) ≫ v₁) (𝟙 _) (by rw [Category.assoc, hv₁]; simp)
  let o : Spec (.of k') := IsLocalRing.closedPoint k'
  obtain ⟨U, hU, hUorb⟩ := D.exists_isAffineOpen_orbit_subset_of_isEffective heff (y₁ o)
  have hcl (x : Spec (.of k)) : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  have hfst₁ : pullback.fst p (specMap (.of k') (.of k)) (y₁ o) = v₁ (IsLocalRing.closedPoint k) := by
    have h := congr($(pullback.lift_fst (f := p) (g := specMap (.of k') (.of k)) (specMap (.of k') (.of k) ≫ v₁) (𝟙 _)
      (by rw [Category.assoc, hv₁]; simp)) o)
    exact h.trans (congrArg v₁ (hcl _))
  have huniq (v : Spec (.of k) ⟶ hironakaThreefold k) (hv : v ≫ p = 𝟙 _) (y z : ↥(pullback p (specMap (.of k') (.of k))))
      (hy : pullback.fst p (specMap (.of k') (.of k)) y = v (IsLocalRing.closedPoint k))
      (hz : pullback.fst p (specMap (.of k') (.of k)) z = v (IsLocalRing.closedPoint k)) : y = z := by
    obtain ⟨a, ha, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_point (k' := k') v hv) y _ hy
    obtain ⟨b, hb, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_point (k' := k') v hv) z _ hz
    rw [← ha, ← hb, Subsingleton.elim a b]
  have horb (δ : Gal(k'/k)) : twistedAct p w hw δ (y₁ o) ∈ U := hUorb (act_mem_orbit_ofAction
    (g := specMap (.of k') (.of k)) (T := specAction (.of k') Gal(k'/k)) specAction_comp_specMap
    (a := pullback.snd p (specMap (.of k') (.of k))) (fun δ ↦ twistedAct_snd hw δ) isRightAction_specAction ht (y₁ o) δ)
  have hmem₁ : y₁ o ∈ U := by
    have h := horb 1
    rwa [ht.map_one] at h
  have hfst₂ : pullback.fst p (specMap (.of k') (.of k)) (twistedAct p w hw γ (y₁ o)) = v₂ (IsLocalRing.closedPoint k) := by
    refine (congr($(twistedAct_fst hw γ) (y₁ o))).trans ?_
    change w γ (pullback.fst p (specMap (.of k') (.of k)) (y₁ o)) = _
    rw [hfst₁, hwγ]
    rfl
  obtain ⟨W, hW, hWv⟩ := exists_isAffineOpen_of_galois (p := p) hγ U hU (fun b : Bool ↦ if b then v₁ else v₂)
    (fun b ↦ by cases b <;> simp [hv₁, hv₂]) (fun b y hy ↦ by
      cases b
      · rw [huniq v₂ hv₂ y _ hy hfst₂]
        exact horb γ
      · rw [huniq v₁ hv₁ y _ hy hfst₁]
        exact hmem₁)
  exact hnot (s (IsLocalRing.closedPoint k)) ⟨W, hW, hWv true, hWv false⟩

end Main

end SGA.SGA1.ExposeVIII
