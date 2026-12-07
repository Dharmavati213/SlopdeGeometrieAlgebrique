/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.PicardLifting
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.FormalGeometry.GrothendieckAlgebraization
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity

/-!
# Algebraization of a proper flat formal scheme with projective closed fibre (III.7.2)

SGA 1 III.7.2: let `A` be a complete local ring and `𝔛` a proper and flat formal scheme over `A`
such that `X₀` is projective and `H²(X₀, 𝒪_{X₀}) = 0`. Then there is a scheme `X` projective over
`A` whose `𝔪`-adic completion is isomorphic to `𝔛`.

A formal scheme over `A` is given, as elsewhere in this exposé, by its truncations: schemes `Xₙ`
over `Spec (A ⧸ 𝔪ⁿ⁺¹)` with cartesian transition squares.

The proof is SGA's. By `H²(X₀, 𝒪_{X₀}) = 0` and flatness an ample invertible sheaf on `X₀` extends
step by step to invertible sheaves on the `Xₙ` (`surjective_schemePullbackClass_tower`, from
`SGA.SGA1.ExposeIII.surjective_schemePullbackClass_of_flat`, the case of III.7.1 that is needed),
and Grothendieck's algebraization theorem (EGA III 5.4.5; Stacks Project, Tag 089A, from the Stacks
Project in Lean) algebraizes the formal scheme with this invertible sheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction

namespace SGA.SGA1.ExposeIII

open Stacks.Picard

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- An invertible sheaf whose Picard class is a pullback is, up to isomorphism, the pullback of an
invertible sheaf. -/
theorem exists_isInvertibleModule_pullback_iso {X X' : Scheme.{u}} (i : X ⟶ X')
    (hi : Function.Surjective (schemePullbackClass i)) (L : X.Modules)
    (hL : Stacks.Ample.IsInvertibleModule X L) :
    ∃ (L' : X'.Modules) (_ : Stacks.Ample.IsInvertibleModule X' L'),
      Nonempty ((Scheme.Modules.pullback i).obj L' ≅ L) := by
  obtain ⟨c, hc⟩ := hi (Stacks.SheafOfModules.picardClass X.presheaf
    (Stacks.RingedSpace.structureIsSheaf X.toRingedSpace) L hL)
  exact ⟨(picardRepresentative X'.toRingedSpace c).obj,
    (picardRepresentative X'.toRingedSpace c).property,
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 hc⟩

section Tower

variable {A : Type u} [CommRing A] (𝔪 : Ideal A) {X : ℕ → Scheme.{u}}
  (q : ∀ n, X n ⟶ adicThickening A 𝔪 n) (i : ∀ n, X n ⟶ X (n + 1))

/-- The composite `X₀ ⟶ X₁ ⟶ ⋯ ⟶ Xₙ` of the transition morphisms of a tower. -/
noncomputable def towerHom : ∀ n, X 0 ⟶ X n
  | 0 => 𝟙 _
  | n + 1 => towerHom n ≫ i n

/-- In a tower over the thickenings `Spec (A ⧸ 𝔪ⁿ⁺¹)` with cartesian transition squares, `X₀` is
the base change of `Xₙ` to `Spec (A ⧸ 𝔪)`. -/
lemma isPullback_towerHom
    (hcart : ∀ n, IsPullback (i n) (q n) (q (n + 1)) (adicThickeningSucc A 𝔪 n)) (n : ℕ) :
    IsPullback (towerHom i n) (q 0) (q n) (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n))))) := by
  induction n with
  | zero =>
    have h : Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le 0)))) = 𝟙 _ := by
      rw [show Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le 0)) = RingHom.id _ from
        Ideal.Quotient.factor_eq]
      exact Spec.map_id _
    rw [h]
    exact IsPullback.id_horiz (q 0)
  | succ n ih =>
    have h := ih.paste_horiz (hcart n)
    have hcomp : Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n)))) ≫
          adicThickeningSucc A 𝔪 n = Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le (n + 1))))) := by
      rw [adicThickeningSucc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact Ideal.Quotient.factor_comp _ _
    rw [hcomp] at h
    exact h

/-- III.7.1 for invertible sheaves along a flat tower over a noetherian ring `A` with a maximal
ideal `𝔪`: if `H²(X₀, 𝒪_{X₀}) = 0`, every invertible sheaf on `Xₙ` extends to `Xₙ₊₁`. See
`surjective_schemePullbackClass_of_flat` for what is and is not proved of III.7.1. -/
theorem surjective_schemePullbackClass_tower [IsNoetherianRing A] [h𝔪 : 𝔪.IsMaximal]
    (hcart : ∀ n, IsPullback (i n) (q n) (q (n + 1)) (adicThickeningSucc A 𝔪 n))
    [∀ n, Flat (q n)]
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj
      (SheafOfModules.unit (X 0).ringCatSheaf)) 2, y = 0)
    (n : ℕ) : Function.Surjective (schemePullbackClass (i n)) := by
  let π := Ideal.Quotient.mk (𝔪 ^ (n + 1 + 1))
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let ψ := Ideal.Quotient.factorPow 𝔪 (Nat.le_succ (n + 1))
  let ψ₀ := Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le (n + 1)))
  have hψ : Function.Surjective ψ := Ideal.Quotient.factor_surjective _
  have hψ₀ : Function.Surjective ψ₀ := Ideal.Quotient.factor_surjective _
  have hkerψ : RingHom.ker ψ = (𝔪 ^ (n + 1)).map π := Ideal.Quotient.factor_ker _
  have hkerψ₀ : RingHom.ker ψ₀ = 𝔪.map π := by
    have h : RingHom.ker ψ₀ = (𝔪 ^ (0 + 1)).map π := Ideal.Quotient.factor_ker _
    exact h.trans (by rw [zero_add, pow_one])
  have hmax : (RingHom.ker ψ₀).IsMaximal := by
    rw [hkerψ₀]
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective π hπ h𝔪).resolve_left fun htop ↦ ?_
    have h1 := Ideal.comap_map_of_surjective π hπ 𝔪
    rw [htop, Ideal.comap_top] at h1
    have h2 : Ideal.comap π ⊥ ≤ 𝔪 := by
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact Ideal.pow_le_self (Nat.succ_ne_zero _)
    exact h𝔪.ne_top (by rw [← sup_eq_left.mpr h2]; exact h1.symm)
  have hJfg : (RingHom.ker ψ).FG := by
    rw [hkerψ]
    exact Ideal.FG.map (IsNoetherian.noetherian (𝔪 ^ (n + 1))) π
  have hJle : RingHom.ker ψ ≤ RingHom.ker ψ₀ := by
    rw [hkerψ, hkerψ₀]
    exact Ideal.map_mono (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have hJ0 : RingHom.ker ψ₀ * RingHom.ker ψ = ⊥ := by
    rw [hkerψ, hkerψ₀, ← Ideal.map_mul, ← pow_succ', Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  have hpb₀ := isPullback_towerHom 𝔪 q i hcart (n + 1)
  have : IsClosedImmersion (towerHom i (n + 1)) :=
    MorphismProperty.of_isPullback hpb₀.flip (IsClosedImmersion.spec_of_surjective _ hψ₀)
  have : IsClosedImmersion (i n) :=
    MorphismProperty.of_isPullback (hcart n).flip
      (show IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ)) from
        IsClosedImmersion.spec_of_surjective _ hψ)
  exact surjective_schemePullbackClass_of_flat (q (n + 1)) hmax (towerHom i (n + 1))
    (ker_eq_idealSheafOfBase_of_isPullback (q (n + 1)) hψ₀ hpb₀) h0 hJfg hJle hJ0 (i n)
    (ker_eq_idealSheafOfBase_of_isPullback (q (n + 1)) hψ (hcart n))

end Tower

/-- III.7.2: let `A` be a complete noetherian local ring with maximal ideal `𝔪`, and `𝔛` a flat
formal scheme over `A`, given by schemes `qₙ : Xₙ ⟶ Spec (A ⧸ 𝔪ⁿ⁺¹)`, flat, with cartesian
transition squares. If `X₀` is projective over the residue field and `H²(X₀, 𝒪_{X₀}) = 0`, there is
a scheme `Y` projective over `A` whose formal completion is `𝔛`: `Xₙ = Y ×_A Spec (A ⧸ 𝔪ⁿ⁺¹)`,
compatibly with the transition morphisms.

This is SGA's statement, with these conventions. "Projective" is
`AlgebraicGeometry.IsProjectiveMorphism` of the Stacks Project in Lean (Tag 01W8, a closed immersion
into some `ℙⁿ` over the base; over an affine base this is EGA's notion). SGA's "proper" is implied
by `X₀` projective. `H²` is `CategoryTheory.Sheaf.H` of the abelian sheaf underlying `𝒪_{X₀}`. SGA's
complete local rings are noetherian. -/
theorem exists_isProjectiveMorphism_algebraization (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : ℕ → Scheme.{u}}
    (q : ∀ n, X n ⟶ adicThickening A (IsLocalRing.maximalIdeal A) n) (i : ∀ n, X n ⟶ X (n + 1))
    (hcart : ∀ n, IsPullback (i n) (q n) (q (n + 1))
      (adicThickeningSucc A (IsLocalRing.maximalIdeal A) n))
    [∀ n, Flat (q n)] (hproj : IsProjectiveMorphism (q 0))
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj
      (SheafOfModules.unit (X 0).ringCatSheaf)) 2, y = 0) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of A)), IsProjectiveMorphism f ∧
      ∃ k : ∀ n, X n ⟶ Y, (∀ n, i n ≫ k (n + 1) = k n) ∧
        ∀ n, IsPullback (k n) (q n) f (adicThickeningι A (IsLocalRing.maximalIdeal A) n) := by
  -- an ample invertible sheaf on the projective `X₀`
  obtain ⟨L₀, hL₀, hample⟩ := exists_isAmple_of_isProjectiveMorphism (q 0)
    (Stacks.Ample.unitModule _) (Stacks.Ample.isAmple_unitModule_of_isAffine _) hproj
  -- it extends to invertible sheaves on all the `Xₙ`
  have step : ∀ n (L : (X n).Modules) (hL : Stacks.Ample.IsInvertibleModule (X n) L),
      ∃ (L' : (X (n + 1)).Modules) (_ : Stacks.Ample.IsInvertibleModule (X (n + 1)) L'),
        Nonempty ((Scheme.Modules.pullback (i n)).obj L' ≅ L) := fun n L hL ↦
    exists_isInvertibleModule_pullback_iso (i n)
      (surjective_schemePullbackClass_tower (IsLocalRing.maximalIdeal A) q i hcart h0 n) L hL
  choose L' hL' e using step
  let seq : ∀ n, Σ' L : (X n).Modules, Stacks.Ample.IsInvertibleModule (X n) L := fun n ↦
    Nat.rec ⟨L₀, hL₀⟩ (fun n p ↦ ⟨L' n p.1 p.2, hL' n p.1 p.2⟩) n
  have hproper : IsProper (q 0) := isProper_of_isProjectiveMorphism (q 0) hproj
  -- Grothendieck's algebraization theorem
  obtain ⟨Y, f, hf, M, hM, hMample, k, hk, hkcart, -⟩ :=
    Stacks.GrothendieckAlgebraization.exists_isProper_isAmple_algebraization A
      (IsLocalRing.maximalIdeal A) q i hcart (fun n ↦ (seq n).1) (fun n ↦ (seq n).2)
      (fun n ↦ (e n (seq n).1 (seq n).2).some) hproper hample
  have := hf
  have := hM
  exact ⟨Y, f, Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple f M
    hMample, k, hk, hkcart⟩

end SGA.SGA1.ExposeIII
