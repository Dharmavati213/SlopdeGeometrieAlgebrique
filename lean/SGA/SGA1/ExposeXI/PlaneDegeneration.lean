/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import SGA.Foundations.Projective.HypersurfaceSmooth
import SGA.SGA1.ExposeX.PlaneCurve
import SGA.SGA1.ExposeXI.ConeDegeneration

/-!
# Families of plane curves over a discrete valuation ring (for SGA 1, X.2.5)

Let `A` be a discrete valuation ring and `G` a homogeneous polynomial of degree `d ≥ 3` in three
variables over `A`. Suppose that the generic fibre of the curve `G = 0` satisfies the Jacobian condition,
that the equation of the special fibre has no multiple factor, and that the special fibre is
geometrically connected. Then the family is proper and separable with geometrically connected fibres, and
the geometric generic fibre is a smooth curve that is not simply connected (`planeDegeneration`).

X.2.5 gives examples of such families in which the special fibre has a smaller fundamental group. They
are in the files `CuspidalCubic` and `ConicAndLine`.
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry IndexedProjectiveSpace
open AlgebraicGeometry.ProjHypersurface

noncomputable section

namespace SGA.SGA1.ExposeXI.PlaneDegeneration

/-- The three variables. -/
abbrev Var : Type u := ULift.{u} (Fin 3)

/-- The variables `x`, `y`, `z`. -/
abbrev vx : Var.{u} := ⟨0⟩
/-- The variables `x`, `y`, `z`. -/
abbrev vy : Var.{u} := ⟨1⟩
/-- The variables `x`, `y`, `z`. -/
abbrev vz : Var.{u} := ⟨2⟩

lemma forall_var {P : Var.{u} → Prop} (hx : P vx) (hy : P vy) (hz : P vz) (i : Var.{u}) : P i := by
  obtain ⟨i⟩ := i
  fin_cases i
  exacts [hx, hy, hz]

section Jacobian

/-- The Jacobian condition does not depend on the names of the variables. -/
lemma jacobianCondition_rename {σ τ R : Type*} [CommRing R] (ε : σ ≃ τ) {G : MvPolynomial σ R}
    (hJ : JacobianCondition G) : JacobianCondition (rename ε G) := by
  intro i
  obtain ⟨n, hn⟩ := hJ (ε.symm i)
  refine ⟨n, ?_⟩
  have h := Ideal.mem_map_of_mem (rename ε : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) hn
  rw [map_pow, rename_X, Equiv.apply_symm_apply, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨P, rfl | ⟨j, rfl⟩, rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨ε j, pderiv_rename ε.injective j G⟩

variable {k : Type*} [Field k]

/-- A homogeneous polynomial of positive degree in `x`, `y`, `z` that satisfies the Jacobian condition is
irreducible. -/
lemma irreducible_of_jacobianCondition {G : MvPolynomial Var.{u} k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hd : 0 < d) (hG0 : G ≠ 0) (hJ : JacobianCondition G) : Irreducible G := by
  have h := ProjHypersurface.irreducible_of_jacobianCondition
    (hG.rename_isHomogeneous (f := (Equiv.ulift : Var.{u} ≃ Fin 3))) hd
    (fun h ↦ hG0 (rename_injective _ (Equiv.ulift : Var.{u} ≃ Fin 3).injective (h.trans (map_zero _).symm)))
    (jacobianCondition_rename (Equiv.ulift : Var.{u} ≃ Fin 3) hJ)
  rw [← MulEquiv.irreducible_iff (renameEquiv k (Equiv.ulift : Var.{u} ≃ Fin 3)).toMulEquiv]
  exact h

/-- A polynomial over a field has no multiple factor if its derivatives generate an ideal that contains
two elements without a common factor. -/
lemma squarefree_of_isRelPrime {σ : Type*} {G a b : MvPolynomial σ k}
    (ha : a ∈ Ideal.span (insert G (Set.range fun j ↦ pderiv j G)))
    (hb : b ∈ Ideal.span (insert G (Set.range fun j ↦ pderiv j G))) (hab : IsRelPrime a b) :
    Squarefree G := by
  intro Q ⟨R, hQ⟩
  have hle : Ideal.span (insert G (Set.range fun j ↦ pderiv j G)) ≤ Ideal.span {Q} := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact Ideal.mem_span_singleton.mpr ⟨Q * R, by rw [hQ, mul_assoc]⟩
    · refine Ideal.mem_span_singleton.mpr ⟨Q * pderiv j R + R * (pderiv j Q + pderiv j Q), ?_⟩
      change pderiv j G = _
      rw [hQ, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
  exact hab (Ideal.mem_span_singleton.mp (hle ha)) (Ideal.mem_span_singleton.mp (hle hb))

/-- A variable and a polynomial it does not divide have no common factor. -/
lemma isRelPrime_X_pow {σ : Type*} {i : σ} {b : MvPolynomial σ k} (n : ℕ) (h : ¬ X i ∣ b) :
    IsRelPrime (X i ^ n) b :=
  IsRelPrime.pow_left (X_prime.irreducible.isRelPrime_iff_not_dvd.mpr h)

end Jacobian

section Fibres

variable {A : Type u} [CommRing A] {G : MvPolynomial Var.{u} A} {d : ℕ} (hG : G.IsHomogeneous d)

/-- A geometric fibre of the family `G = 0`. -/
abbrev fibre {K : Type u} [Field K] (φ : A →+* K) : Scheme.{u} :=
  projHypersurface (map φ G) (isHomogeneous_map φ hG)

/-- The fibre of the family is the curve with the equation `φ(G) = 0`. -/
lemma nonempty_pullback_iso_fibre {K : Type u} [Field K] (φ : A →+* K) :
    Nonempty (pullback (toSpec G hG) (Spec.map (CommRingCat.ofHom φ)) ≅ fibre hG φ) :=
  ConeDegeneration.nonempty_pullback_iso φ hG (IsPullback.of_hasPullback _ _)

end Fibres

section Field

variable {K : Type u} [Field K] {G : MvPolynomial Var.{u} K} {d : ℕ} (hG : G.IsHomogeneous d)

lemma isReduced_of_squarefree (h : Squarefree G) : IsReduced (projHypersurface G hG) := by
  have h1 := h.isRadical
  rw [isRadical_iff_span_singleton] at h1
  have : _root_.IsReduced (coordRing hG) := (Ideal.isRadical_iff_quotient_reduced _).1 h1
  exact Proj.isReduced_of_isReduced

/-- A smooth plane curve of degree at least `3` over an algebraically closed field is not simply
connected. -/
theorem not_isSimplyConnected [IsAlgClosed K] (hd : 3 ≤ d) (hG0 : G ≠ 0) (hJ : JacobianCondition G) :
    ¬ IsSimplyConnected (projHypersurface G hG) := by
  have := smooth_toSpec_of_jacobianCondition hG hJ
  exact ExposeX.PlaneCurve.not_isSimplyConnected Equiv.ulift hG
    (irreducible_of_jacobianCondition hG (by omega) hG0 hJ) hd

/-- The genus of a smooth plane curve. -/
theorem genus_toSpec (hd : 2 ≤ d) (hG0 : G ≠ 0) (hJ : JacobianCondition G) :
    AlgebraicGeometry.genus (toSpec G hG) = (d - 1) * (d - 2) / 2 := by
  have := smooth_toSpec_of_jacobianCondition hG hJ
  exact ExposeX.PlaneCurve.genus_toSpec Equiv.ulift hG
    (irreducible_of_jacobianCondition hG (by omega) hG0 hJ) hd

/-- The number of homomorphisms to a cyclic group. -/
theorem natCard_monoidHom [IsAlgClosed K] (hd : 2 ≤ d) (hG0 : G ≠ 0) (hJ : JacobianCondition G) (n : ℕ)
    (hn : (n : K) ≠ 0) (C : Type u) [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (eC : C ≃* Multiplicative (ZMod n)) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ projHypersurface G hG) :
    Nat.card {ρ : ExposeV.etaleFundamentalGroup Ω s →* C // Continuous ρ} =
      n ^ (2 * ((d - 1) * (d - 2) / 2)) := by
  have := smooth_toSpec_of_jacobianCondition hG hJ
  exact ExposeX.PlaneCurve.natCard_monoidHom Equiv.ulift hG
    (irreducible_of_jacobianCondition hG (by omega) hG0 hJ) hd n hn C eC Ω s

/-- A smooth plane curve of degree at least `2` is integral. -/
theorem isIntegral_of_jacobianCondition (hd : 2 ≤ d) (hG0 : G ≠ 0) (hJ : JacobianCondition G) :
    IsIntegral (projHypersurface G hG) :=
  ExposeX.PlaneCurve.isIntegral_hypersurface Equiv.ulift hG
    (irreducible_of_jacobianCondition hG (by omega) hG0 hJ) hd

end Field

section Family

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {G : MvPolynomial Var.{u} A}
  {d : ℕ} (hG : G.IsHomogeneous d)

omit hG in
/-- A homomorphism from a discrete valuation ring to a field that is not injective sends the uniformizer
to zero. -/
lemma map_uniformizer_eq_zero {π : A} (hπ : Irreducible π) {K : Type u} [Field K] (φ : A →+* K)
    (hφ : ¬ Function.Injective φ) : φ π = 0 := by
  rw [injective_iff_map_eq_zero] at hφ
  push Not at hφ
  obtain ⟨x, hx, hx0⟩ := hφ
  obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  rw [map_mul, map_pow] at hx
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left (w.isUnit.map φ).ne_zero)

include hG in
/-- **X.2.5, the general part.** Let `A` be a discrete valuation ring, and `G = 0` a family of plane
curves of degree `d ≥ 3` over `A`. Suppose that the generic fibre satisfies the Jacobian condition, that
the equation of the special fibre has no multiple factor (over any field), and that the special fibre is
geometrically connected. Then the family is proper and separable with geometrically connected fibres. The
generic fibre over an algebraically closed field is smooth, of genus `(d - 1) (d - 2) / 2`, and it is not
simply connected. -/
theorem planeDegeneration (hd : 3 ≤ d)
    (hgen : ∀ (K : Type u) [Field K] (φ : A →+* K), Function.Injective φ →
      map φ G ≠ 0 ∧ JacobianCondition (map φ G))
    (hred : ∀ (K : Type u) [Field K] (φ : A →+* K), ¬ Function.Injective φ → Squarefree (map φ G))
    (hcon : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
      ConnectedSpace (fibre hG φ)) :
    IsProper (toSpec G hG) ∧ ExposeX.IsSeparable (toSpec G hG) ∧
      GeometricallyConnected (toSpec G hG) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), Function.Injective φ →
        Smooth (toSpec (map φ G) (isHomogeneous_map φ hG)) ∧ IsIntegral (fibre hG φ) ∧
        AlgebraicGeometry.genus (toSpec (map φ G) (isHomogeneous_map φ hG)) = (d - 1) * (d - 2) / 2 ∧
        ¬ IsSimplyConnected (fibre hG φ) := by
  have hfl : Flat (toSpec G hG) := by
    refine flat_toSpec_of_forall_prime _ fun p hp ↦ ?_
    have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    let _ : Field (A ⧸ Ideal.span {p}) := Ideal.Quotient.field _
    refine (hred _ (Ideal.Quotient.mk (Ideal.span {p})) fun hinj ↦ hp.ne_zero (hinj ?_)).ne_zero
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self p
  have hgr : GeometricallyReduced (toSpec G hG) := by
    refine ⟨fun K _ t Z p q h ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective t
    obtain ⟨e⟩ := ConeDegeneration.nonempty_pullback_iso φ.hom hG h
    have : IsReduced (projHypersurface (map φ.hom G) (isHomogeneous_map φ.hom hG)) := by
      refine isReduced_of_squarefree _ ?_
      by_cases hφ : Function.Injective φ.hom
      · obtain ⟨h0, hJ⟩ := hgen K φ.hom hφ
        exact (irreducible_of_jacobianCondition (isHomogeneous_map φ.hom hG) (by omega) h0 hJ).squarefree
      · exact hred K φ.hom hφ
    exact isReduced_of_isOpenImmersion e.hom
  have hgc : GeometricallyConnected (toSpec G hG) := by
    refine ⟨fun K _ t Z p q h ↦ ?_⟩
    let L := AlgebraicClosure K
    let c : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
    have hcs : Surjective c := ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    have hL := ((IsPullback.of_hasPullback q c).flip.paste_vert h.flip).flip
    obtain ⟨φ, hφ'⟩ := Spec.map_surjective (c ≫ t)
    have hcon' : ConnectedSpace ↥(pullback q c) := by
      have hL' : IsPullback (pullback.fst q c ≫ p) (pullback.snd q c) (toSpec G hG)
          (Spec.map (CommRingCat.ofHom φ.hom)) := by
        rw [show Spec.map (CommRingCat.ofHom φ.hom) = c ≫ t from hφ']
        exact hL
      obtain ⟨e⟩ := ConeDegeneration.nonempty_pullback_iso φ.hom hG hL'
      refine (Scheme.homeoOfIso e).connectedSpace_iff.mpr ?_
      by_cases hφ : Function.Injective φ.hom
      · obtain ⟨h0, hJ⟩ := hgen L φ.hom hφ
        have := isIntegral_of_jacobianCondition (isHomogeneous_map φ.hom hG) (by omega) h0 hJ
        infer_instance
      · exact hcon L φ.hom hφ
    have hs : Surjective (pullback.fst q c) := inferInstance
    exact hs.surj.connectedSpace (pullback.fst q c).continuous
  refine ⟨inferInstance, { }, hgc, fun K _ _ φ hφ ↦ ?_⟩
  obtain ⟨h0, hJ⟩ := hgen K φ hφ
  exact ⟨smooth_toSpec_of_jacobianCondition _ hJ, isIntegral_of_jacobianCondition _ (by omega) h0 hJ,
    genus_toSpec _ (by omega) h0 hJ, not_isSimplyConnected _ hd h0 hJ⟩

end Family

end SGA.SGA1.ExposeXI.PlaneDegeneration
