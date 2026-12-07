/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.GroupTheory.FiniteAbelian.Duality
import SGA.SGA1.ExposeX.CurveGenus
import SGA.SGA1.ExposeXI.MulNIsogeny
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree

/-!
# SGA 1, X.2.8: elliptic curves in characteristic `p`

X.2.8 says that the last assertion of X.2.6 is false in characteristic `p > 0`, already for elliptic
curves: the fundamental group is not the whole profinite surface group. This is
`not_isProLSurfaceGroup_abelianVariety`, for every abelian variety of dimension `≥ 1` over an
algebraically closed field of characteristic `p`, and `not_isProLSurfaceGroup_ellipticCurve` for
elliptic curves.

Proof: by XI.2.1 (Serre–Lang), `π₁(A)` is the Tate module `T(A) = lim A(k)[n]`. Its homomorphisms to
`ℤ/ℓ` are the homomorphisms from `A(k)[ℓ]` to `ℤ/ℓ`. If `d = dim A`, there are `ℓ ^ (2d)` of them for a
prime number `ℓ ≠ p`, but at most `p ^ d` for `ℓ = p`. A surface group with `2g` generators has
`ℓ ^ (2g)` homomorphisms to `ℤ/ℓ` for every `ℓ`.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXI ExposeXIII

section TateModule

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] {G : C}
  [GrpObj G] [IsCommMonObj G]

/-- The component `T(G) → K_ℓ` of the Tate module. -/
def tateModuleEval (G : C) [GrpObj G] [IsCommMonObj G] (ℓ : ℕ+) :
    tateModule G →* torsionPoints G ℓ :=
  (Pi.evalMonoidHom (fun n : ℕ+ ↦ torsionPoints G n) ℓ).comp (tateModule G).subtype

/-- An element of the Tate module whose component in `K_ℓ` is trivial is an `ℓ`-th power. -/
theorem exists_pow_eq_of_tateModuleEval_eq_one {ℓ : ℕ+} (x : tateModule G)
    (hx : tateModuleEval G ℓ x = 1) : ∃ y : tateModule G, y ^ (ℓ : ℕ) = x := by
  have hx' : ((x.1 ℓ : torsionPoints G ℓ) : 𝟙_ C ⟶ G) = 1 := congrArg Subtype.val hx
  have hcongr {a b : ℕ+} (h : a = b) :
      ((x.1 a : torsionPoints G a) : 𝟙_ C ⟶ G) = (x.1 b : torsionPoints G b) := by
    subst h
    rfl
  refine ⟨⟨fun n ↦ ⟨(x.1 (ℓ * n) : 𝟙_ C ⟶ G), ?_⟩, fun n s ↦ ?_⟩, ?_⟩
  · rw [mem_torsionPoints, pow_tateModule x ℓ n, hx']
  · change ((x.1 (ℓ * (n * s)) : torsionPoints G _) : 𝟙_ C ⟶ G) ^ (s : ℕ) = x.1 (ℓ * n)
    rw [hcongr (mul_assoc ℓ n s).symm]
    exact pow_tateModule x (ℓ * n) s
  · refine Subtype.ext (funext fun n ↦ Subtype.ext ?_)
    change ((x.1 (ℓ * n) : torsionPoints G _) : 𝟙_ C ⟶ G) ^ (ℓ : ℕ) = x.1 n
    rw [hcongr (mul_comm ℓ n)]
    exact pow_tateModule x n ℓ

omit [CartesianMonoidalCategory C] [BraidedCategory C] in
/-- An embedding of the cyclic group of order `ℓ` in `ℂˣ`, and its image. -/
lemma exists_hom_complexUnits (ℓ : ℕ) [NeZero ℓ] {A : Type*} [CommGroup A]
    (eA : A ≃* Multiplicative (ZMod ℓ)) :
    ∃ j : A →* ℂˣ, Function.Injective j ∧ ∀ z : ℂˣ, z ^ ℓ = 1 → ∃ a, j a = z := by
  let j : A →* ℂˣ := (AddChar.toMonoidHom (ZMod.stdAddChar (N := ℓ))).toHomUnits.comp eA.toMonoidHom
  have hj : Function.Injective j := by
    intro a b hab
    apply eA.injective
    apply Multiplicative.toAdd.injective
    exact ZMod.injective_stdAddChar (congrArg Units.val hab)
  refine ⟨j, hj, fun z hz ↦ ?_⟩
  have hA (a : A) : a ^ ℓ = 1 := by
    apply eA.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let j' : A → rootsOfUnity ℓ ℂ := fun a ↦ ⟨j a, by
    rw [mem_rootsOfUnity, ← map_pow, hA, map_one]⟩
  have hj' : Function.Injective j' := fun a b h ↦ hj (congrArg Subtype.val h)
  have : Finite A := Finite.of_equiv _ eA.toEquiv.symm
  have hcard : Nat.card (rootsOfUnity ℓ ℂ) ≤ Nat.card A := by
    rw [Nat.card_congr eA.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ ℓ]
  obtain ⟨a, ha⟩ := (hj'.bijective_of_nat_card_le hcard).2 ⟨z, hz⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- The Tate module has at most as many homomorphisms to a cyclic group of order `ℓ` as there are
elements in `K_ℓ`. -/
theorem natCard_hom_tateModule_le {ℓ : ℕ+} [Finite (torsionPoints G ℓ)] {A : Type*} [CommGroup A]
    (eA : A ≃* Multiplicative (ZMod ℓ)) :
    Finite (tateModule G →* A) ∧ Nat.card (tateModule G →* A) ≤ Nat.card (torsionPoints G ℓ) := by
  let H := (tateModuleEval G ℓ).range
  let ev : tateModule G →* H := (tateModuleEval G ℓ).rangeRestrict
  have hev : Function.Surjective ev := (tateModuleEval G ℓ).rangeRestrict_surjective
  have hA (a : A) : a ^ (ℓ : ℕ) = 1 := by
    apply eA.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  -- homomorphisms factor through the image of `T(G)` in `K_ℓ`
  have hfac (φ : tateModule G →* A) : ev.ker ≤ φ.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := exists_pow_eq_of_tateModuleEval_eq_one x (congrArg Subtype.val hx)
    rw [MonoidHom.mem_ker, map_pow, hA]
  have hℓ : NeZero (ℓ : ℕ) := ⟨ℓ.ne_zero⟩
  obtain ⟨j, hj, -⟩ := exists_hom_complexUnits (ℓ : ℕ) eA
  let Φ (φ : tateModule G →* A) : H →* ℂˣ := j.comp (ev.liftOfSurjective hev ⟨φ, hfac φ⟩)
  have hΦ : Function.Injective Φ := by
    intro φ ψ h
    ext x
    have h1 : j (φ x) = j (ψ x) := by
      have h2 := DFunLike.congr_fun h (ev x)
      simpa [Φ, MonoidHom.liftOfRightInverse_comp_apply] using h2
    exact hj h1
  have hcard : Nat.card (H →* ℂˣ) = Nat.card H :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hfin : Finite (H →* ℂˣ) := Nat.finite_of_card_ne_zero (hcard ▸ hpos.ne')
  refine ⟨Finite.of_injective Φ hΦ, ?_⟩
  calc Nat.card (tateModule G →* A) ≤ Nat.card (H →* ℂˣ) := Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card H := hcard
    _ ≤ Nat.card (torsionPoints G ℓ) := Subgroup.card_le_card_group H

/-- If `T(G) → K_ℓ` is surjective, the Tate module has at least as many continuous homomorphisms to a
cyclic group of order `ℓ` as there are elements in `K_ℓ`. -/
theorem natCard_le_natCard_hom_tateModule {ℓ : ℕ+} [Finite (torsionPoints G ℓ)] {A : Type*}
    [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] (eA : A ≃* Multiplicative (ZMod ℓ))
    (hev : Function.Surjective (tateModuleEval G ℓ)) :
    Nat.card (torsionPoints G ℓ) ≤ Nat.card {ρ : tateModule G →* A // Continuous ρ} := by
  have hℓ : NeZero (ℓ : ℕ) := ⟨ℓ.ne_zero⟩
  obtain ⟨j, hj, hjs⟩ := exists_hom_complexUnits (ℓ : ℕ) eA
  have hfin := (natCard_hom_tateModule_le (G := G) eA).1
  have hc : Continuous (tateModuleEval G ℓ) :=
    (continuous_apply ℓ).comp continuous_subtype_val
  have hdisc (χ : torsionPoints G ℓ →* A) : Continuous χ := continuous_of_discreteTopology
  -- a character of `K_ℓ` has values in the image of `A`
  have hχ (χ : torsionPoints G ℓ →* ℂˣ) : ∃ χ' : torsionPoints G ℓ →* A, j.comp χ' = χ := by
    have hmem (x : torsionPoints G ℓ) : χ x ∈ j.range := by
      obtain ⟨a, ha⟩ := hjs (χ x) (by
        rw [← map_pow, show x ^ (ℓ : ℕ) = 1 from Subtype.ext ((mem_torsionPoints G).1 x.2), map_one])
      exact ⟨a, ha⟩
    refine ⟨(MonoidHom.ofInjective hj).symm.toMonoidHom.comp (χ.codRestrict j.range hmem), ?_⟩
    ext x
    have := (MonoidHom.ofInjective hj).apply_symm_apply (χ.codRestrict j.range hmem x)
    exact congrArg (fun z : j.range ↦ ((z : ℂˣ) : ℂ)) this
  choose F hF using hχ
  let Ψ (χ : torsionPoints G ℓ →* ℂˣ) : {ρ : tateModule G →* A // Continuous ρ} :=
    ⟨(F χ).comp (tateModuleEval G ℓ), (hdisc (F χ)).comp hc⟩
  have hΨ : Function.Injective Ψ := by
    intro χ χ' h
    have h1 : F χ = F χ' := (MonoidHom.cancel_right hev).1 (congrArg Subtype.val h)
    rw [← hF χ, ← hF χ', h1]
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (torsionPoints G ℓ) ℂ]
  exact Nat.card_le_card_of_injective Ψ hΨ

end TateModule

section AbelianVariety

variable (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] (hp : p.Prime)
  (A : Over (Spec (.of k))) [GrpObj A] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

include hp in
/-- X.2.8, for abelian varieties: let `A` be an abelian variety of dimension `≥ 1` over an algebraically
closed field of characteristic `p > 0` (a proper, smooth and connected group scheme). Then `π₁(A)` is
not the profinite group with generators `sᵢ, tᵢ` (`i < g`) and the only relation
`∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`, for any number `g`. -/
theorem not_isProLSurfaceGroup_abelianVariety
    (hd : topologicalKrullDim A.left ≠ 0) (g : ℕ)
    (x y : Fin g → ExposeV.etaleFundamentalGroup k (unitSection A)) :
    ¬ IsProLSurfaceGroup.{u} Set.univ x y (Fin.elim0 : Fin 0 → _) := by
  intro h
  have hcomm := isCommMonObj_of_smooth A
  have hab : AlgebraicGeometry.IsAbelianVariety k A := isAbelianVariety_of_smooth A
  obtain ⟨φ, -⟩ := abelianVarietyFundamentalGroupStatement k A
  have hfin (n : ℕ+) : Finite (torsionPoints A n) := finite_torsionPoints_of_pos A n.pos
  let d := Stacks.Groupoids.abelianVarietyDimension A
  have hd' : d ≠ 0 := fun h0 ↦ hd (by
    rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension]
    exact_mod_cast h0)
  -- counting homomorphisms to `ℤ/ℓ`
  have hcount (ℓ : ℕ) (hℓ : ℓ.Prime) : ∃ (B : Type u) (_ : CommGroup B) (_ : TopologicalSpace B)
      (_ : DiscreteTopology B), Nonempty (B ≃* Multiplicative (ZMod ℓ)) ∧
        Nat.card {ρ : tateModule A →* B // Continuous ρ} = ℓ ^ (2 * g) := by
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let B := ULift.{u} (Multiplicative (ZMod ℓ))
    let _ : TopologicalSpace B := ⊥
    have hB : DiscreteTopology B := ⟨rfl⟩
    have hcard : Nat.card B = ℓ := by
      rw [Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    refine ⟨B, inferInstance, inferInstance, hB, ⟨MulEquiv.ulift⟩, ?_⟩
    have h1 := natCard_monoidHom_of_isProLSurfaceGroup h B ⟨inferInstance, fun _ _ _ ↦ trivial⟩
    rw [hcard] at h1
    rw [← h1]
    refine Nat.card_congr
      { toFun ρ := ⟨ρ.1.comp φ.symm.toMulEquiv.toMonoidHom, ρ.2.comp φ.symm.continuous⟩
        invFun ρ := ⟨ρ.1.comp φ.toMulEquiv.toMonoidHom, ρ.2.comp φ.continuous⟩
        left_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (φ.symm_apply_apply x))
        right_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (φ.apply_symm_apply x)) }
  have hcardK (n : ℕ) : Nat.card (torsionPoints A n) = Nat.card (AddSubgroup.torsionBy
      (Additive (𝟙_ (Over (Spec (.of k))) ⟶ A)) (n : ℤ)) := by
    refine Nat.card_congr (Additive.ofMul.subtypeEquiv fun x ↦ ?_)
    rw [AddSubgroup.torsionBy.nsmul_iff]
    exact mem_torsionPoints A
  -- `ℓ = p`
  have h1 : 2 * g ≤ d := by
    obtain ⟨B, _, _, _, ⟨eB⟩, hB⟩ := hcount p hp
    let p' : ℕ+ := ⟨p, hp.pos⟩
    have := hfin p'
    obtain ⟨hf, hle⟩ := natCard_hom_tateModule_le (G := A) (ℓ := p') eB
    obtain ⟨f, hfd, hf'⟩ := Stacks.Groupoids.exists_torsionBy_char_pow_addEquiv k A p hp.pos
    obtain ⟨e⟩ := hf' 1
    have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
    have hK : Nat.card (torsionPoints A (p' : ℕ)) = p ^ f := by
      have h2 := Nat.card_congr e.toEquiv
      rw [← hcardK, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one] at h2
      exact h2
    have h3 : p ^ (2 * g) ≤ p ^ f := by
      rw [← hB, ← hK]
      exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hle
    exact ((Nat.pow_le_pow_iff_right hp.one_lt).1 h3).trans hfd
  -- `ℓ ≠ p`
  have h2 : d ≤ g := by
    obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
    have hℓk : (ℓ : k) ≠ 0 := fun h0 ↦ by
      rcases (Nat.dvd_prime hℓ).1 ((CharP.cast_eq_zero_iff k p ℓ).1 h0) with h1 | h1
      · exact hp.one_lt.ne' h1
      · omega
    obtain ⟨B, _, _, _, ⟨eB⟩, hB⟩ := hcount ℓ hℓ
    let ℓ' : ℕ+ := ⟨ℓ, hℓ.pos⟩
    have := hfin ℓ'
    have hev : Function.Surjective (tateModuleEval A ℓ') := fun a ↦
      exists_tateModule_apply_eq hfin
        (fun n hn a ↦ Stacks.Groupoids.exists_pow_eq k A n hn.ne' a) ℓ' a
    have hle' := natCard_le_natCard_hom_tateModule (G := A) (ℓ := ℓ') eB hev
    obtain ⟨e⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k A ℓ
      (isUnit_iff_ne_zero.2 hℓk)
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hK : Nat.card (torsionPoints A (ℓ' : ℕ)) = ℓ ^ (2 * d) := by
      have h2 := Nat.card_congr e.toEquiv
      rw [← hcardK, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h2
      exact h2
    rw [hB, hK, Nat.pow_le_pow_iff_right hℓ.one_lt] at hle'
    omega
  omega

include hp in
/-- X.2.8: let `A` be an elliptic curve over an algebraically closed field of characteristic `p > 0`
(a proper, smooth and connected group scheme of relative dimension `1`). The last assertion of X.2.6
is false for `A`: `π₁(A)` is not the profinite group with generators `sᵢ, tᵢ` (`i < g`) and the only
relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`, for `g` the genus and also for any other number `g`. -/
theorem not_isProLSurfaceGroup_ellipticCurve [SmoothOfRelativeDimension 1 A.hom] (g : ℕ)
    (x y : Fin g → ExposeV.etaleFundamentalGroup k (unitSection A)) :
    ¬ IsProLSurfaceGroup.{u} Set.univ x y (Fin.elim0 : Fin 0 → _) := by
  have : Nonempty A.left := ConnectedSpace.toNonempty
  refine not_isProLSurfaceGroup_abelianVariety k p hp A ?_ g x y
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 A.hom]
  exact one_ne_zero

end AbelianVariety

end SGA.SGA1.ExposeX
