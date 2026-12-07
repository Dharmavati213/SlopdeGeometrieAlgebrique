/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.QuotientFundamentalGroup

/-!
# SGA 1, IX.5.8: the inertia groups and the homomorphism `π₁(S', Γ; a') → Γ`

* `toGroup_inertiaHomAt`: the composite `Γ_{b'} → π₁(S', Γ; a') → Γ` is the inclusion;
* `exists_section_toGroup`: if `a'` is fixed by `Γ`, the sequence
  `e → π₁(S', a') → π₁(S', Γ; a') → Γ → e` splits.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt IsRightAction)
open EquivariantCovering

variable {S' : Scheme.{u}} {Γ : Type u} [Group Γ] {T : Γ → (S' ⟶ S')} [Finite Γ]
  (hT : IsRightAction T) (b : InertiaPoint S')

/-- `γ⁻¹` acts on the point `(b', 1)` of the fibre of `S' × Γ` like the automorphism `γ` of
`S' × Γ`. -/
lemma inertiaMap_inducedPoint (γ : b.inertia T hT) :
    inertiaMap b (γ : Γ)⁻¹ ((b.inertia T hT).inv_mem γ.2) (induced hT (trivialCovering S'))
      (inducedPoint hT b.Ω b.pt) =
      (FEt.fiber b.Ω b.pt).map (Hom.hom (principalHom hT (γ : Γ))) (inducedPoint hT b.Ω b.pt) := by
  have hγ : b.pt ≫ T (γ : Γ) = b.pt := γ.2
  apply ExposeV.FEt.fiber_ext_point
  rw [fiberPoint_map_principalHom]
  refine (fiberPoint_inertiaMap b _ ((b.inertia T hT).inv_mem γ.2) _ _).trans ?_
  rw [fiberPoint_inducedPoint]
  refine Eq.trans ?_ (comp_ι_principalBase b.Ω (γ : Γ) 1 b.pt).symm
  have h1 : (b.pt ≫ Sigma.ι (fun _ : Γ ↦ S') 1) ≫ ExposeV.sumCopiesRightAction S' Γ (γ : Γ)⁻¹ =
      b.pt ≫ Sigma.ι (fun _ : Γ ↦ S') ((γ : Γ)⁻¹ * 1) := by
    rw [Category.assoc, ExposeV.ι_sumCopiesRightAction, one_mul, mul_one]
  rw [hγ]
  exact h1

variable (Ω : Type u) [Field Ω] (a : Spec (.of Ω) ⟶ S')

/-- **IX.5.8**: the composite of `u_{b'} : Γ_{b'} → π₁(S', Γ; a')` with `π₁(S', Γ; a') → Γ` is the
inclusion of the inertia group. -/
theorem toGroup_inertiaHomAt (path : FEt.fiber b.Ω b.pt ≅ FEt.fiber Ω a) (γ : b.inertia T hT) :
    toGroup hT Ω a (inertiaHomAt hT b Ω a path γ) = γ := by
  refine (ExposeV.torsorHom_eq_iff _ _ _ _).2 ?_
  have hp : path.hom.app _ (inducedPoint hT b.Ω b.pt) = inducedPoint hT Ω a := by
    have h1 : path.hom.app _ (trivialPoint b.Ω b.pt) = trivialPoint Ω a := eq_trivialPoint Ω a _
    have h2 := FunctorToFintypeCat.naturality _ _ path.hom (inducedUnit hT (trivialCovering S'))
      (trivialPoint b.Ω b.pt)
    rw [h1] at h2
    exact h2
  have hp' : path.inv.app _ (inducedPoint hT Ω a) = inducedPoint hT b.Ω b.pt := by
    rw [← hp]
    exact FintypeCat.hom_inv_id_apply (path.app (induced hT (trivialCovering S')).X) _
  have h3 : (FEt.fiber Ω a).map (Hom.hom (principalHom hT (γ : Γ))) (inducedPoint hT Ω a) =
      path.hom.app _ (inertiaMap b (γ : Γ)⁻¹ ((b.inertia T hT).inv_mem γ.2)
        (induced hT (trivialCovering S')) (path.inv.app _ (inducedPoint hT Ω a))) := by
    rw [hp', inertiaMap_inducedPoint, FunctorToFintypeCat.naturality _ _ path.hom, hp]
  exact h3

/-- **IX.5.8**: if the geometric point `a'` is fixed by `Γ`, the homomorphism
`π₁(S', Γ; a') → Γ` has a section: `π₁(S', Γ; a')` is a semidirect product of `π₁(S', a')`
and `Γ`. -/
theorem exists_section_toGroup [IsAlgClosed Ω] (ha : ∀ γ, a ≫ T γ = a) :
    ∃ s : Γ →* equivariantFundamentalGroup T Ω a, (toGroup hT Ω a).comp s = MonoidHom.id Γ := by
  let b : InertiaPoint S' := ⟨Ω, a⟩
  let i : Γ →* b.inertia T hT :=
    { toFun := fun γ ↦ ⟨γ, ha γ⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨(inertiaHomAt hT b Ω a (Iso.refl _)).comp i, MonoidHom.ext fun γ ↦
    toGroup_inertiaHomAt hT b Ω a (Iso.refl _) (i γ)⟩

end SGA.SGA1.ExposeIX
