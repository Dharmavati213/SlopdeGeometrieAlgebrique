/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EquivariantFundamentalGroup

/-!
# SGA 1, IX.5.8: `π₁(S', Γ; a') → Γ` is surjective

* `isConnected_induced_trivialCovering`: if `S'` is connected, `S' × Γ` is a connected object of the
  category of equivariant coverings of `S'`, because `Γ` permutes its components transitively;
* `surjective_toGroup`: hence `π₁(S', Γ; a') → Γ` is surjective.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV EquivariantCovering

variable {S' : Scheme.{u}} {Γ : Type u} [Group Γ] {T : Γ → (S' ⟶ S')} [Finite Γ]
  (hT : IsRightAction T) [ConnectedSpace S']

omit [Finite Γ] in
/-- A nonempty open and closed subset of `S' × Γ` which is stable under `Γ` is everything. -/
lemma eq_univ_of_stable (U : Set (sumCopies S' Γ)) (hU : IsClopen U) (hne : U.Nonempty)
    (hst : ∀ (γ : Γ) (x), x ∈ U → sumCopiesRightAction S' Γ γ x ∈ U) : U = Set.univ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨γ, y, rfl⟩ := exists_sigmaι_eq x
  have h1 : Sigma.ι (fun _ : Γ ↦ S') γ ⁻¹' U = Set.univ :=
    (hU.preimage (Sigma.ι (fun _ : Γ ↦ S') γ).continuous).eq_univ ⟨y, hx⟩
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨δ, w, rfl⟩ := exists_sigmaι_eq z
  have h2 : Sigma.ι (fun _ : Γ ↦ S') γ w ∈ U := (Set.eq_univ_iff_forall.1 h1) w
  have h3 := hst (γ⁻¹ * δ) _ h2
  rwa [← Scheme.Hom.comp_apply, ι_sumCopiesRightAction, mul_inv_cancel_left] at h3

/-- IX.5.8: if `S'` is connected, `S' × Γ` is a connected equivariant covering of `S'`. -/
theorem isConnected_induced_trivialCovering :
    IsConnected (induced hT (trivialCovering S')) := by
  have := preGaloisCategory hT
  obtain ⟨s⟩ : Nonempty S' := inferInstance
  let Ω := AlgebraicClosure (S'.residueField s)
  let a : Spec (.of Ω) ⟶ S' := geometricPointAt S' s
  have : FiberFunctor (fiber T Ω a) := fiberFunctor_fiber hT Ω a
  refine ⟨fun h ↦ not_initial_of_inhabited (fiber T Ω a) (trivialFiberPoint hT Ω a) h,
    fun Y i _ hY ↦ ?_⟩
  -- a nonempty subobject is everything
  have hne : Nonempty ((fiber T Ω a).obj Y) := by
    by_contra h
    have : IsEmpty ((fiber T Ω a).obj Y) := not_nonempty_iff.1 h
    exact hY ((initial_iff_fiber_empty (fiber T Ω a) Y).2 this).some
  obtain ⟨y⟩ := hne
  let b : Y.X.left ⟶ sumCopies S' Γ := base i
  have hYne : (Set.range b).Nonempty := by
    obtain ⟨t⟩ : Nonempty (Spec (CommRingCat.of Ω)) := inferInstance
    exact ⟨_, ⟨FEt.fiberPoint Ω (X := Y.X) y t, rfl⟩⟩
  have hcl : IsClopen (Set.range b) :=
    ⟨(base i).isClosedMap.isClosed_range, (base i).isOpenMap.isOpen_range⟩
  have huniv : Set.range b = Set.univ :=
    eq_univ_of_stable _ hcl hYne fun γ x hx ↦ act_mem_range i γ hx
  have hs : Surjective (base i) := ⟨Set.range_eq_univ.1 huniv⟩
  have hsurj : Function.Surjective ((fiber T Ω a).map i) := by
    have h : Epi ((geometricPoints a).map (Hom.hom i)) := (epi_iff_surjective _).mpr
      (FEt.surjective_geometricPoints_of_surjective Ω a (Hom.hom i) hs)
    have : Epi ((FEt.fiber Ω a ⋙ FintypeCat.incl).map (Hom.hom i)) := by
      rw [← NatIso.naturality_2 (FEt.fiberInclIso Ω a) (Hom.hom i)]
      infer_instance
    exact (epi_iff_surjective ((FEt.fiber Ω a ⋙ FintypeCat.incl).map (Hom.hom i))).1 this
  have hinj : Function.Injective ((fiber T Ω a).map i) :=
    ConcreteCategory.injective_of_mono_of_preservesPullback ((fiber T Ω a).map i)
  have : IsIso ((fiber T Ω a).map i) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
  exact isIso_of_reflects_iso i (fiber T Ω a)

variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (a : Spec (.of Ω) ⟶ S')

/-- **IX.5.8**: if `S'` is connected, the homomorphism `π₁(S', Γ; a') → Γ` is surjective. With
`range_ofFundamentalGroup` and `injective_and_range_ofFundamentalGroup` this is the exact sequence
`e → π₁(S', a') → π₁(S', Γ; a') → Γ → e`. -/
theorem surjective_toGroup : Function.Surjective (toGroup hT Ω a) := by
  have := galoisCategory hT
  have : FiberFunctor (fiber T Ω a) := fiberFunctor_fiber hT Ω a
  have := isConnected_induced_trivialCovering hT
  intro γ
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut (fiber T Ω a)) (trivialFiberPoint hT Ω a)
    ((fiber T Ω a).map (principalAction hT γ).unop.hom (trivialFiberPoint hT Ω a))
  exact ⟨σ, (torsorHom_eq_iff _ _ σ γ).2 hσ.symm⟩

end SGA.SGA1.ExposeIX
