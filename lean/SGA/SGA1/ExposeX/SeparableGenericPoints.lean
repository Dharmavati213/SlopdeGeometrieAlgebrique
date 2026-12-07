/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
import SGA.SGA1.ExposeX.EtaleCoverings

/-!
# SGA 1, Exposé X, text after X.1.1: separable schemes over a field

Let `X` be a scheme over a field `k`. SGA says: `X` is separable over `k` if and only if `X` is
reduced and the fields `κ(x)`, for the generic points `x` of the irreducible components of `X`, are
separable extensions of `k` (`isSeparable_iff_isReduced_and_residueField`). If `k` is perfect, then
`X` is separable over `k` if and only if it is reduced (`isSeparable_iff_isReduced_of_perfectField`).

A field extension `L` of `k`, not necessarily algebraic, is separable if `K ⊗ L` is reduced for
every field extension `K` of `k`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct IsLocalRing

namespace SGA.SGA1.ExposeX

section Algebra

/-- Let `φᵢ : A → Lᵢ` be maps of algebras over a field `k`, such that only `0` is killed by all of
them. If every `Lᵢ` is geometrically reduced, then so is `A`. -/
theorem isGeometricallyReduced_of_forall_eq_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {ι : Type*} {L : ι → Type*} [∀ i, CommRing (L i)] [∀ i, Algebra k (L i)] (φ : ∀ i, A →ₐ[k] L i)
    (hφ : ∀ a, (∀ i, φ i a = 0) → a = 0) (hL : ∀ i, Algebra.IsGeometricallyReduced k (L i)) :
    Algebra.IsGeometricallyReduced k A := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  let K := AlgebraicClosure k
  let b := Module.Free.chooseBasis k K
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have he (i : ι) (z : K ⊗[k] A) (j) : TensorProduct.equivFinsuppOfBasisLeft (N := L i) b
      (Algebra.TensorProduct.map (AlgHom.id k K) (φ i) z) j = φ i (e z j) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      rw [Algebra.TensorProduct.map_tmul, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
      rfl
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine ⟨fun z hz ↦ e.injective (Finsupp.ext fun j ↦ ?_)⟩
  rw [map_zero, Finsupp.zero_apply]
  refine hφ _ fun i ↦ ?_
  have := (Algebra.isGeometricallyReduced_field_iff k (L i)).mp (hL i)
  rw [← he, (hz.map (Algebra.TensorProduct.map (AlgHom.id k K) (φ i))).eq_zero, map_zero,
    Finsupp.zero_apply]

/-- An algebra `A` over a field `k` is geometrically reduced if and only if `K ⊗ A` is reduced for
every field extension `K` of `k`. -/
theorem isGeometricallyReduced_iff_forall (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Algebra.IsGeometricallyReduced k A ↔
      ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] A) :=
  (Algebra.isGeometricallyReduced_tfae k (ringExpChar k) A
    (perfectClosure k (AlgebraicClosure k)) (AlgebraicClosure k)).out 6 5

end Algebra

section Stalk

variable {X : Scheme.{u}}

/-- In a reduced scheme, an element of the local ring at `x` which vanishes at the generic points of
the irreducible components through `x` is zero. -/
theorem eq_zero_of_stalkSpecializes_eq_zero [IsReduced X] (x : X) (a : X.presheaf.stalk x)
    (ha : ∀ (y : X) (hy : y ⤳ x), closure {y} ∈ irreducibleComponents X →
      X.presheaf.stalkSpecializes hy a = 0) : a = 0 := by
  have hred : _root_.IsReduced (X.presheaf.stalk x) := inferInstance
  have hnil : a ∈ nilradical (X.presheaf.stalk x) := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    intro (p : Ideal (X.presheaf.stalk x)) hp
    have hpp : p.IsPrime := hp.1.1
    let P : Spec (X.presheaf.stalk x) := ⟨p, hpp⟩
    let y : X := X.fromSpecStalk x P
    have hy : y ⤳ x := by
      have : y ∈ Set.range (X.fromSpecStalk x) := ⟨P, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hgen : closure {y} ∈ irreducibleComponents X := by
      refine ⟨isIrreducible_singleton.closure, fun Z hZ hle ↦ ?_⟩
      have hZ' : IsIrreducible (closure Z) := hZ.closure
      let ζ := hZ'.genericPoint
      have hζ : closure {ζ} = closure Z := hZ'.closure_genericPoint isClosed_closure
      have hζy : ζ ⤳ y := by
        rw [specializes_iff_mem_closure, hζ]
        exact subset_closure (hle (subset_closure rfl))
      have hζx : ζ ∈ Set.range (X.fromSpecStalk x) := by
        rw [Scheme.range_fromSpecStalk]
        exact hζy.trans hy
      obtain ⟨Q, hQ⟩ := hζx
      have hQP : Q ⤳ P := by
        rw [← (X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff, hQ]
        exact hζy
      have hle' : Q.asIdeal ≤ P.asIdeal := (PrimeSpectrum.le_iff_specializes Q P).mpr hQP
      have hQeq : Q = P := PrimeSpectrum.ext (le_antisymm hle' (hp.2 ⟨Q.isPrime, bot_le⟩ hle'))
      have : ζ = y := by rw [← hQ, hQeq]
      rw [← this, hζ]
      exact subset_closure
    -- the kernel of `𝒪_x → 𝒪_y` is contained in `p`
    have h0 := ha y hy hgen
    let c : Spec (X.presheaf.stalk y) := closedPoint (X.presheaf.stalk y)
    have hcomp : Spec.map (X.presheaf.stalkSpecializes hy) c = P := by
      apply (X.fromSpecStalk x).isEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      exact Scheme.fromSpecStalk_closedPoint
    have hmem : a ∈ P.asIdeal := by
      rw [← hcomp]
      change X.presheaf.stalkSpecializes hy a ∈ maximalIdeal _
      rw [h0]
      exact zero_mem _
    exact hmem
  rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at hnil

end Stalk

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The local ring of a scheme over a field `k`, as an algebra over `k`. -/
@[instance_reducible]
noncomputable def stalkAlgebraOfField (x : X) : Algebra k (X.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom.toAlgebra

/-- The residue field of a point of a scheme over a field `k`, as an algebra over `k`. -/
@[instance_reducible]
noncomputable def residueFieldAlgebraOfField (x : X) : Algebra k (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra

/-- A scheme over a field is separable if and only if its local rings are geometrically reduced. -/
theorem isSeparable_iff_forall_stalk :
    IsSeparable f ↔ ∀ x : X,
      letI := stalkAlgebraOfField f x
      Algebra.IsGeometricallyReduced k (X.presheaf.stalk x) := by
  have : IsIntegral (Spec (.of k)) := inferInstance
  rw [isSeparable_iff_of_field, geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  refine forall_congr' fun x ↦ ?_
  rw [isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk]
  rw [stalkAlgebra_eq_germ_appTop f x]

/-- At the generic point of an irreducible component of a reduced scheme over `k`, the local ring is
geometrically reduced if and only if the residue field is a separable extension of `k`. -/
theorem isGeometricallyReduced_stalk_iff_residueField [IsReduced X] (x : X)
    (hx : closure {x} ∈ irreducibleComponents X) :
    letI := stalkAlgebraOfField f x
    letI := residueFieldAlgebraOfField f x
    Algebra.IsGeometricallyReduced k (X.presheaf.stalk x) ↔
      ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] X.residueField x) := by
  let _ := stalkAlgebraOfField f x
  let _ := residueFieldAlgebraOfField f x
  have hfield : IsField (X.presheaf.stalk x) :=
    isField_stalk_of_closure_mem_irreducibleComponents X x hx
  have hbij : Function.Bijective (X.residue x) := by
    refine ⟨?_, residue_surjective⟩
    let _ := hfield.toField
    exact (X.residue x).hom.injective
  let r : X.presheaf.stalk x →ₐ[k] X.residueField x :=
    { (X.residue x).hom with commutes' := fun a ↦ rfl }
  let e : X.presheaf.stalk x ≃ₐ[k] X.residueField x := AlgEquiv.ofBijective r hbij
  rw [← isGeometricallyReduced_iff_forall]
  exact ⟨fun _ ↦ .of_injective e.symm.toAlgHom e.symm.injective,
    fun _ ↦ .of_injective e.toAlgHom e.injective⟩

/-- X.1.1 (text): a scheme `X` over a field `k` is separable over `k` if and only if it is reduced and
the fields `κ(x)`, for `x` a generic point of an irreducible component of `X`, are separable
extensions of `k`: for every field extension `K` of `k`, the ring `K ⊗ κ(x)` is reduced. -/
theorem isSeparable_iff_isReduced_and_residueField :
    IsSeparable f ↔ IsReduced X ∧ ∀ x : X, closure {x} ∈ irreducibleComponents X →
      letI := residueFieldAlgebraOfField f x
      ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] X.residueField x) := by
  rw [isSeparable_iff_forall_stalk]
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ x ↦ ?_⟩
  · have hred (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
      let _ := stalkAlgebraOfField f x
      have := h x
      exact Algebra.isReduced_of_isGeometricallyReduced k
    have : IsReduced X := isReduced_of_isReduced_stalk X
    exact ⟨this, fun x hx ↦ (isGeometricallyReduced_stalk_iff_residueField f x hx).mp (h x)⟩
  · let _ (y : X) := stalkAlgebraOfField f y
    let ι := {y : X // y ⤳ x ∧ closure {y} ∈ irreducibleComponents X}
    let φ (y : ι) : X.presheaf.stalk x →ₐ[k] X.presheaf.stalk y.1 :=
      { (X.presheaf.stalkSpecializes y.2.1).hom with
        commutes' := fun a ↦ by
          exact congrArg (fun g ↦ g.hom (f.appTop ((Scheme.ΓSpecIso (.of k)).inv a)))
            (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial y.2.1) }
    refine isGeometricallyReduced_of_forall_eq_zero φ (fun a ha ↦ ?_) fun y ↦
      (isGeometricallyReduced_stalk_iff_residueField f y.1 y.2.2).mpr (h y.1 y.2.2)
    exact eq_zero_of_stalkSpecializes_eq_zero x a fun y hy hy' ↦ ha ⟨y, hy, hy'⟩

/-- X.1.1 (text): if `k` is perfect, a scheme over `k` is separable over `k` if and only if it is
reduced. -/
theorem isSeparable_iff_isReduced_of_perfectField [PerfectField k] :
    IsSeparable f ↔ IsReduced X := by
  refine ⟨fun h ↦ ((isSeparable_iff_isReduced_and_residueField f).mp h).1, fun _ ↦ ?_⟩
  have : IsIntegral (Spec (.of k)) := inferInstance
  rw [isSeparable_iff_of_field, geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  exact fun x ↦ isGeometricallyReducedAt_of_isReduced f x

end Field

end SGA.SGA1.ExposeX
