/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.SteinEtale
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected
import SGA.SGA1.ExposeXI.SymmetricPower

/-!
# SGA 1, IX.5.8, last sentence: the fundamental group of a jacobian

SGA: let `X` be a smooth curve of genus `g`, `J` its jacobian and `n ≥ 2 g - 1`. The symmetric power `Symⁿ(X)` is a bundle over `J` whose
fibres are projective spaces. So `J` and `Symⁿ(X)` have the same fundamental group, and it is the abelianization of `π₁(X)`.

* `nonempty_mulEquiv_of_isSimplyConnected_fibre`: a proper separable morphism `f : S ⟶ J` with `f_* 𝒪_S = 𝒪_J`, one of whose geometric
  fibres is simply connected, gives an isomorphism of fundamental groups (from X.1.4).
* `nonempty_jacobian_equiv`: the theorem of SGA, for every `J` that has such a morphism from a symmetric power.

The jacobian and the morphism `Symⁿ(X) ⟶ J` are not constructed here. They are part of the hypotheses.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI.SymmetricPower

section Fibre

variable {S J : Scheme.{u}} (f : S ⟶ J) [IsProper f] [ExposeX.IsSeparable f] [IsLocallyNoetherian J] [ConnectedSpace J]
  (hf : ∀ U : J.Opens, IsIso (f.app U))

include hf in
/-- A proper separable morphism `f : S ⟶ J` with `f_* 𝒪_S = 𝒪_J`, one of whose geometric fibres is simply connected, induces an
isomorphism of fundamental groups (X.1.4). -/
theorem nonempty_mulEquiv_of_isSimplyConnected_fibre [ConnectedSpace S] (y : J)
    (hy : IsSimplyConnected (pullback f (ExposeX.geometricPoint J y))) {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
    [IsSepClosed Ω'] (s : Spec (.of Ω) ⟶ S) (j : Spec (.of Ω') ⟶ J) :
    Nonempty (ExposeV.etaleFundamentalGroup Ω s ≃ₜ* ExposeV.etaleFundamentalGroup Ω' j) := by
  -- a geometric point of the geometric fibre
  have hcon := hy.1
  obtain ⟨z⟩ : Nonempty ↥(pullback f (ExposeX.geometricPoint J y)) := inferInstance
  let Z := pullback f (ExposeX.geometricPoint J y)
  let Ω₁ := AlgebraicClosure (Z.residueField z)
  let a : Spec (.of Ω₁) ⟶ Z :=
    Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField z) Ω₁)) ≫ Z.fromSpecResidueField z
  obtain ⟨h₁, h₂⟩ := ExposeX.homotopyExactSequence ExposeX.steinFactorizationEtaleStatement f hf y Ω₁ a
  have hsub : Subsingleton (ExposeV.etaleFundamentalGroup Ω₁ a) := (isSimplyConnected_iff_subsingleton Ω₁ a).1 hy
  let b : Spec (.of Ω₁) ⟶ S := a ≫ pullback.fst f (ExposeX.geometricPoint J y)
  let φ := ExposeV.etaleFundamentalGroup.map Ω₁ f b
  have hker : φ.ker = ⊥ := by
    rw [← h₁, eq_bot_iff]
    rintro _ ⟨σ, rfl⟩
    rw [Subsingleton.elim σ 1, map_one]
    exact Subgroup.one_mem _
  have hbij : Function.Bijective φ := ⟨(MonoidHom.ker_eq_bot_iff φ).mp hker, h₂⟩
  have hcont : Continuous φ := ExposeV.etaleFundamentalGroup.continuous_map Ω₁ f b
  let e := MulEquiv.ofBijective φ hbij
  let E : ExposeV.etaleFundamentalGroup Ω₁ b ≃ₜ* ExposeV.etaleFundamentalGroup Ω₁ (b ≫ f) :=
    { e with
      continuous_toFun := hcont
      continuous_invFun := (hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_symm }
  obtain ⟨E₁⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv Ω Ω₁ s b
  obtain ⟨E₂⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv Ω₁ Ω' (b ≫ f) j
  exact ⟨(E₁.trans E).trans E₂⟩

end Fibre

section Jacobian

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsProper sX] [ConnectedSpace X]

/-- **IX.5.8, last sentence.** Let `X` be a proper connected scheme over an algebraically closed field, `n ≥ 2`, and `g : Xⁿ ⟶ S` a
quotient by the symmetric group, as in `nonempty_symmetricPower_equiv`. Let `φ : S ⟶ J` be proper and separable with `φ_* 𝒪_S = 𝒪_J`,
where `J` is connected and locally noetherian, and assume that a geometric fibre of `φ` is a projective space. Then the fundamental group
of `J` is the abelianization of `π₁(X)`.

Difference from SGA: in SGA `X` is a smooth curve of genus `g`, `n ≥ 2 g - 1` and `J` is the jacobian; then `φ` is the map of
Abel–Jacobi. Here `J` and `φ` are given. -/
theorem nonempty_jacobian_equiv {n : ℕ} (hn : 2 ≤ n) {S : Scheme.{u}}
    (g : (power sX n).left ⟶ S) (hg : ∀ γ, permute sX n γ ≫ g = g) [IsFinite g] [Surjective g]
    [LocallyOfFinitePresentation g] (hsec : ∀ U, ExposeV.SectionsAreInvariant (permute sX n) g hg U)
    {J : Scheme.{u}} [ConnectedSpace J] [IsLocallyNoetherian J] (φ : S ⟶ J) [IsProper φ] [ExposeX.IsSeparable φ]
    (hφ : ∀ U : J.Opens, IsIso (φ.app U)) (y : J) (r : ℕ)
    (e : pullback φ (ExposeX.geometricPoint J y) ≅ projectiveSpace (AlgebraicClosure (J.residueField y)) r)
    (b : ExposeIX.InertiaPoint (power sX n).left) (a : Spec (.of b.Ω) ⟶ X) (ha : ∀ i, b.pt ≫ proj sX n i = a)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (j : Spec (.of Ω') ⟶ J) :
    Nonempty (TopologicalAbelianization (ExposeV.etaleFundamentalGroup b.Ω a) ≃ₜ* ExposeV.etaleFundamentalGroup Ω' j) := by
  have hcon := connectedSpace_power sX n
  have hconS : ConnectedSpace S := g.surjective.connectedSpace g.continuous
  obtain ⟨E⟩ := nonempty_symmetricPower_equiv sX hn g hg hsec b a ha
  have hy : IsSimplyConnected (pullback φ (ExposeX.geometricPoint J y)) :=
    ProjectiveSpace.isSimplyConnected_of_iso e.symm (ProjectiveSpace.isSimplyConnected_projectiveSpace _ r)
  obtain ⟨E'⟩ := nonempty_mulEquiv_of_isSimplyConnected_fibre φ hφ y hy (b.pt ≫ g) j
  exact ⟨E.trans E'⟩

end Jacobian

end SGA.SGA1.ExposeXI.SymmetricPower
