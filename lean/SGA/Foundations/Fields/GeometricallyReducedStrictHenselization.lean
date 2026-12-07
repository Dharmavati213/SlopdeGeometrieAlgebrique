/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Fields.GeometricallyReduced
import SGA.Foundations.Henselization
import StacksFrontier.RingTheory.Smooth.Reduced

/-!
# Strict henselizations of geometrically reduced algebras

Let `k` be a field and `R` a local `k`-algebra which is geometrically reduced over `k`
(`Algebra.IsGeometricallyReduced`, e.g. a local ring of a smooth `k`-scheme). Then every
(strict) henselization `StrictHenselization R K` of `R` is geometrically reduced over `k`
(`IsLocalRing.StrictHenselization.isGeometricallyReduced`; cf. EGA IV 18.8): it is the colimit
of the local rings of étale neighbourhoods, each of which stays reduced after base change to a
field (an étale algebra over a reduced ring is reduced, Stacks 033B, `Algebra.isReduced_of_smooth`),
and base change to a field commutes with the colimit (computed in coordinates with respect to a
basis of the field).

* `IsLocalRing.EtaleNbhd.isReduced_stalk_tensorProduct`;
* `IsLocalRing.StrictHenselization.isGeometricallyReduced`.
-/

universe u

open TensorProduct

namespace IsLocalRing

variable {k : Type*} [Field k] {R : Type u} [CommRing R] [Algebra k R] {K : Type u} [Field K]
  [Algebra R K]

namespace EtaleNbhd

variable (k) in
/-- The `k`-algebra structure on the ring of a standard étale neighbourhood, through `R`. -/
noncomputable abbrev ringAlgebra (N : EtaleNbhd R K) : Algebra k N.pair.Ring :=
  ((algebraMap R N.pair.Ring).comp (algebraMap k R)).toAlgebra

attribute [local instance] ringAlgebra

lemma isScalarTower_ring (N : EtaleNbhd R K) : IsScalarTower k R N.pair.Ring :=
  .of_algebraMap_eq fun _ ↦ rfl

attribute [local instance] isScalarTower_ring

lemma isScalarTower_stalk (N : EtaleNbhd R K) : IsScalarTower k R N.Stalk :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k N.pair.Ring N.Stalk,
      IsScalarTower.algebraMap_apply k R N.pair.Ring, ← IsScalarTower.algebraMap_apply]

/-- The local ring of a pointed standard étale neighbourhood of a geometrically reduced
`k`-algebra stays reduced after base change to any field over `k`. -/
theorem isReduced_stalk_tensorProduct [Algebra.IsGeometricallyReduced k R] (N : EtaleNbhd R K)
    (L : Type*) [Field L] [Algebra k L] : IsReduced (N.Stalk ⊗[k] L) := by
  have : IsReduced (R ⊗[k] L) := Algebra.IsGeometricallyReduced.isReduced_tensorProduct_right L
  have : IsReduced ((R ⊗[k] L) ⊗[R] N.pair.Ring) :=
    Algebra.isReduced_of_smooth (R ⊗[k] L) ((R ⊗[k] L) ⊗[R] N.pair.Ring)
  have : IsReduced (N.pair.Ring ⊗[R] (R ⊗[k] L)) :=
    isReduced_of_injective (Algebra.TensorProduct.comm R N.pair.Ring (R ⊗[k] L)).toAlgHom
      (AlgEquiv.injective _)
  have : IsReduced (N.pair.Ring ⊗[k] L) :=
    isReduced_of_injective
      (Algebra.TensorProduct.cancelBaseChange k R R N.pair.Ring L).symm.toAlgHom
      (AlgEquiv.injective _)
  exact Algebra.isReduced_tensorProduct_of_isLocalization L N.prime.primeCompl N.Stalk

end EtaleNbhd

attribute [local instance] EtaleNbhd.ringAlgebra EtaleNbhd.isScalarTower_ring
  EtaleNbhd.isScalarTower_stalk

namespace StrictHenselization

/-- The coordinates of `(χ ⊗ id)(w)` in the basis `(1 ⊗ bᵢ)` are the images under `χ` of the
coordinates of `w`. -/
lemma basis_repr_map {A₁ A₂ M ι : Type*} [CommRing A₁] [CommRing A₂] [Algebra k A₁] [Algebra k A₂]
    [AddCommGroup M] [Module k M] (b : Module.Basis ι k M) (χ : A₁ →ₐ[k] A₂) (w : A₁ ⊗[k] M) :
    (Algebra.TensorProduct.basis A₂ b).repr (TensorProduct.map χ.toLinearMap LinearMap.id w) =
      Finsupp.mapRange χ (map_zero χ) ((Algebra.TensorProduct.basis A₁ b).repr w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    ext i
    simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add χ)]

variable [Algebra k (StrictHenselization R K)] [IsScalarTower k R (StrictHenselization R K)]

/-- If the local `k`-algebra `R` is geometrically reduced over `k`, so is its strict henselization
`StrictHenselization R K` (cf. EGA IV 18.8): base change to a field commutes with the colimit over
the étale neighbourhoods, whose local rings stay reduced after base change. -/
theorem isGeometricallyReduced [Algebra.IsGeometricallyReduced k R] :
    Algebra.IsGeometricallyReduced k (StrictHenselization R K) := by
  classical
  let L := AlgebraicClosure k
  let SH := StrictHenselization R K
  let b := Module.Free.chooseBasis k L
  let ofk (N : EtaleNbhd R K) : N.Stalk →ₐ[k] SH := (of N).restrictScalars k
  let tr {N N' : EtaleNbhd R K} (h : N ≤ N') : N.Stalk →ₐ[k] N'.Stalk :=
    (EtaleNbhd.transition N N' h).restrictScalars k
  let Φ (N : EtaleNbhd R K) : N.Stalk ⊗[k] L →ₐ[k] SH ⊗[k] L :=
    Algebra.TensorProduct.map (ofk N) (AlgHom.id k L)
  let Ψ {N N' : EtaleNbhd R K} (h : N ≤ N') : N.Stalk ⊗[k] L →ₐ[k] N'.Stalk ⊗[k] L :=
    Algebra.TensorProduct.map (tr h) (AlgHom.id k L)
  have hΦΨ {N N' : EtaleNbhd R K} (h : N ≤ N') (w : N.Stalk ⊗[k] L) : Φ N' (Ψ h w) = Φ N w := by
    rw [← AlgHom.comp_apply]
    congr 1
    refine Algebra.TensorProduct.ext' fun x l ↦ ?_
    simp [Φ, Ψ, ofk, tr]
  -- every element comes from a neighbourhood
  have hsurj (z : SH ⊗[k] L) : ∃ (N : EtaleNbhd R K) (w : N.Stalk ⊗[k] L), Φ N w = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨EtaleNbhd.trivial, 0, map_zero _⟩
    | tmul s l =>
      obtain ⟨N, x, rfl⟩ := exists_of s
      exact ⟨N, x ⊗ₜ l, rfl⟩
    | add x y hx hy =>
      obtain ⟨N₁, w₁, rfl⟩ := hx
      obtain ⟨N₂, w₂, rfl⟩ := hy
      obtain ⟨N, h₁, h₂⟩ := exists_ge_ge N₁ N₂
      exact ⟨N, Ψ h₁ w₁ + Ψ h₂ w₂, by rw [map_add, hΦΨ, hΦΨ]⟩
  -- an element killed in the colimit is killed in some neighbourhood
  have hker {N : EtaleNbhd R K} (w : N.Stalk ⊗[k] L) (hw : Φ N w = 0) :
      ∃ (N' : EtaleNbhd R K) (h : N ≤ N'), Ψ h w = 0 := by
    have hcoord (i : Module.Free.ChooseBasisIndex k L) :
        of N ((Algebra.TensorProduct.basis N.Stalk b).repr w i) = 0 := by
      have := congrArg (fun z ↦ (Algebra.TensorProduct.basis SH b).repr z i) hw
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      rw [← this]
      exact (congrArg (· i) (basis_repr_map b (ofk N) w)).symm
    choose Nf hNf hzero using fun i ↦ (of_eq_zero_iff _).mp (hcoord i)
    obtain ⟨M, hM⟩ := (insert N (((Algebra.TensorProduct.basis N.Stalk b).repr w).support.image
      Nf)).exists_le
    have hNM : N ≤ M := hM N (Finset.mem_insert_self _ _)
    refine ⟨M, hNM, (Algebra.TensorProduct.basis M.Stalk b).repr.injective ?_⟩
    rw [map_zero]
    have := basis_repr_map b (tr hNM) w
    change (Algebra.TensorProduct.basis M.Stalk b).repr
      (TensorProduct.map (tr hNM).toLinearMap LinearMap.id w) = 0
    rw [this]
    ext i
    simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ ((Algebra.TensorProduct.basis N.Stalk b).repr w).support
    · have hle : Nf i ≤ M := hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
      change EtaleNbhd.transition N M hNM _ = 0
      rw [← DirectedSystem.map_map' (f := EtaleNbhd.transition (R := R) (K := K)) (hNf i) hle,
        hzero i, map_zero]
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  -- `SH ⊗_k L` is reduced
  have : IsReduced (SH ⊗[k] L) := by
    refine ⟨fun z ⟨m, hm⟩ ↦ ?_⟩
    obtain ⟨N, w, rfl⟩ := hsurj z
    obtain ⟨N', h, hw⟩ := hker (w ^ m) (by rw [map_pow, hm])
    have := EtaleNbhd.isReduced_stalk_tensorProduct (k := k) N' L
    have h0 : Ψ h w = 0 := IsReduced.eq_zero _ ⟨m, by rw [← map_pow, hw]⟩
    rw [← hΦΨ h, h0, map_zero]
  exact (Algebra.isGeometricallyReduced_field_iff k SH).mpr
    (isReduced_of_injective (Algebra.TensorProduct.comm k L SH).toAlgHom (AlgEquiv.injective _))

end StrictHenselization

end IsLocalRing
