/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Baire.LocallyCompactRegular
import SGA.SGA1.ExposeXII.RiemannHigherFibreDatum
import SGA.SGA1.ExposeXII.RiemannHigherParameter
import SGA.SGA1.ExposeXII.Connected
import SGA.SGA1.ExposeXII.Nullstellensatz

/-!
# One algebraic family of presentations which dominates the base

Let `A` be a domain of finite type over `ℂ`, `r ∈ A[X]` nonzero and `E` a finite covering of the points of
`A[X][1/r]`. Over each point `w` of `A` with `r_w ≠ 0` the covering has a presentation datum
(`exists_presData_fibreMatch`), so `w` lies in the image of one of countably many parameter spaces, and
in fact of one of their irreducible components. On such a component, the datum presents `E` everywhere or
nowhere, because the component is connected. By Baire's theorem one of the good components dominates
`Spec A`.

Result (`RiemannHigher.exists_dominant_presData`): there are a domain `B ⊇ A` of finite type and a
presentation datum over `B` which presents `E` at every point of `B`. This is step 1 (d), (e) of the
induction for XII.5.1 in higher dimension (`SGA.SGA1.ExposeXII.RiemannHigher`).
-/
noncomputable section

open Polynomial Topology Set

namespace SGA.SGA1.ExposeXII.RiemannHigher

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- The points of a domain of finite type are not covered by countably many proper closed subsets
`V(t)`, `t ≠ 0`. -/
lemma exists_point_forall_ne_zero {ι : Type*} [Countable ι] (t : ι → A) (ht : ∀ i, t i ≠ 0) :
    ∃ w : Points ℂ A, ∀ i, w (t i) ≠ 0 := by
  have hne : Nonempty (Points ℂ A) := (Points.nonempty_iff_nontrivial ℂ A).mpr inferInstance
  have hd : ∀ i, Dense {w : Points ℂ A | w (t i) ≠ 0} := fun i ↦
    Points.dense_apply_ne_zero AffineAnalytification.rueckertNullstellensatz
      (mem_nonZeroDivisors_of_ne_zero (ht i))
  have ho : ∀ i, IsOpen {w : Points ℂ A | w (t i) ≠ 0} := fun i ↦
    isOpen_ne_fun (Points.continuous_apply (t i)) continuous_const
  obtain ⟨w, hw⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨w, fun i ↦ mem_iInter.mp hw i⟩

/-- **Steps 1 (d), (e)**: there are a domain `B ⊇ A` of finite type and a presentation datum over `B`
which presents `E` at every point of `B`. -/
theorem exists_dominant_presData {r : A[X]} (hr : r ≠ 0)
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r)))) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra ℂ B) (_ : Algebra A B)
      (_ : IsScalarTower ℂ A B) (_ : Algebra.FiniteType ℂ B) (D : PresData r B),
      Function.Injective (algebraMap A B) ∧ ∀ z : Points ℂ B,
        FibreMatch r E (Points.proj A B z) (D.G.map z.toRingHom)
          (D.P.map (mapRingHom z.toRingHom)) := by
  classical
  by_contra hcon
  -- the components of the parameter spaces
  let ι : Type := Σ κ : Bounds, {𝔮 : Ideal (ParamAlg r κ) // 𝔮 ∈ minimalPrimes (ParamAlg r κ)}
  have hft : ∀ κ : Bounds, Algebra.FiniteType ℂ (ParamAlg r κ) := fun κ ↦ by
    have h₁ : Algebra.FiniteType ℂ (ParamAlg.Free (A := A) κ) :=
      Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (ParamAlg.relIdeal r κ))
      Ideal.Quotient.mk_surjective
  have hnoeth : ∀ κ : Bounds, IsNoetherianRing (ParamAlg r κ) := fun κ ↦
    have := hft κ
    Algebra.FiniteType.isNoetherianRing ℂ _
  have hcount : Countable ι := by
    have : ∀ κ : Bounds,
        Countable {𝔮 : Ideal (ParamAlg r κ) // 𝔮 ∈ minimalPrimes (ParamAlg r κ)} := fun κ ↦
      (minimalPrimes.finite_of_isNoetherianRing (ParamAlg r κ)).countable.to_subtype
    infer_instance
  let Q : ι → Type := fun i ↦ ParamAlg r i.1 ⧸ i.2.1
  let D : ∀ i : ι, PresData r (Q i) := fun i ↦
    (ParamAlg.univ r i.1).map (Ideal.Quotient.mkₐ A i.2.1)
  have hprime : ∀ i : ι, i.2.1.IsPrime := fun i ↦ i.2.2.1.1
  have hdom : ∀ i : ι, IsDomain (Q i) := fun i ↦
    have := hprime i
    inferInstanceAs (IsDomain (_ ⧸ i.2.1))
  have hftQ : ∀ i : ι, Algebra.FiniteType ℂ (Q i) := fun i ↦
    have := hft i.1
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ i.2.1) Ideal.Quotient.mk_surjective
  let good : Set ι := {i | ∀ z : Points ℂ (Q i), FibreMatch r E (Points.proj A (Q i) z)
    ((D i).G.map z.toRingHom) ((D i).P.map (mapRingHom z.toRingHom))}
  -- a good component does not dominate
  have hker : ∀ i : good, ∃ t : A, t ≠ 0 ∧ algebraMap A (Q i.1) t = 0 := fun i ↦ by
    by_contra h
    push Not at h
    refine hcon ⟨Q i.1, inferInstance, hdom i.1, inferInstance, inferInstance, inferInstance,
      hftQ i.1, D i.1, ?_, i.2⟩
    refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
    by_contra h0
    exact h t h0 ht
  choose t ht ht' using hker
  -- a point outside the images of the good components
  have : Countable (Option good) := inferInstance
  obtain ⟨w, hw⟩ := exists_point_forall_ne_zero (A := A)
    (fun o : Option good ↦ o.elim r.leadingCoeff t) (fun o ↦ by
      cases o with
      | none => exact leadingCoeff_ne_zero.mpr hr
      | some i => exact ht i)
  have hrw : r.map w.toRingHom ≠ 0 := fun h ↦ by
    have := congrArg (fun p : ℂ[X] ↦ p.coeff r.natDegree) h
    simp only [coeff_map, coeff_zero] at this
    exact hw none this
  let iw : Algebra A ℂ := w.toRingHom.toAlgebra
  obtain ⟨D₀, hD₀⟩ := exists_presData_fibreMatch r E w hrw
  obtain ⟨κ, q, hq, hqG, hqP⟩ := ParamAlg.exists_point r w D₀
  -- the point `q` lies on an irreducible component
  have hqp : (RingHom.ker q.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨𝔮, h𝔮, h𝔮le⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker q.toRingHom)
    (I := (⊥ : Ideal (ParamAlg r κ))) bot_le
  let i : ι := ⟨κ, 𝔮, h𝔮⟩
  let z : Points ℂ (Q i) := Points.ofAlgHom (Ideal.Quotient.liftₐ 𝔮 q.toAlgHom fun a ha ↦ h𝔮le ha)
  have hz : z.toRingHom.comp (Ideal.Quotient.mk 𝔮) = q.toRingHom := RingHom.ext fun a ↦ rfl
  have hzG : (D i).G.map z.toRingHom = D₀.G := by
    rw [← hqG, ← hz, ← Polynomial.map_map]
    rfl
  have hzP : (D i).P.map (mapRingHom z.toRingHom) = D₀.P := by
    rw [← hqP, ← hz, ← mapRingHom_comp, ← Polynomial.map_map]
    rfl
  have hzw : Points.proj A (Q i) z = w := by
    rw [← hq]
    rfl
  -- the component is good
  have hi : i ∈ good := by
    have := hdom i
    have := hftQ i
    have hconn : ConnectedSpace (Points ℂ (Q i)) := Points.connectedComparison (Q i) inferInstance
    have hcl := (D i).isClopen_setOf_fibreMatch E
    have hmem : z ∈ {z : Points ℂ (Q i) | FibreMatch r E (Points.proj A (Q i) z)
        ((D i).G.map z.toRingHom) ((D i).P.map (mapRingHom z.toRingHom))} := by
      change FibreMatch r E _ _ _
      rw [hzG, hzP, hzw]
      exact hD₀
    have huniv := hcl.eq_univ ⟨z, hmem⟩
    intro z'
    have : z' ∈ {z : Points ℂ (Q i) | FibreMatch r E (Points.proj A (Q i) z)
        ((D i).G.map z.toRingHom) ((D i).P.map (mapRingHom z.toRingHom))} := by
      rw [huniv]; trivial
    exact this
  refine hw (some ⟨i, hi⟩) ?_
  change w (t ⟨i, hi⟩) = 0
  rw [← hzw]
  change z (algebraMap A (Q i) (t ⟨i, hi⟩)) = 0
  rw [ht' ⟨i, hi⟩, map_zero]

end SGA.SGA1.ExposeXII.RiemannHigher
