/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Squarefree.Basic
import SGA.SGA1.ExposeX.PlaneCurve
import SGA.SGA1.ExposeXI.ConeDegeneration
import SGA.SGA1.ExposeXI.FermatHypersurfaceSmooth

/-!
# SGA 1, X.2.5: Fermat curves that degenerate to lines through one point

Let `k` be an algebraically closed field and `n ≥ 3` a number that is not zero in `k`. The Fermat curve
`xⁿ + yⁿ + zⁿ = 0` is a smooth plane curve, and it is not simply connected. In the family
`xⁿ + yⁿ + (τ z)ⁿ = 0` over the `τ`-line it degenerates to `n` lines through one point, when `τ = 0`.

* `fermatDegeneration`: the family is proper and separable with geometrically connected fibres. The
  geometric fibres where `τ ≠ 0` are Fermat curves and are not simply connected. Those where `τ = 0` are
  simply connected.
* `not_injective_fermatDegeneration`: so no homomorphism from `π₁` of a fibre where `τ ≠ 0` to `π₁` of a
  fibre where `τ = 0` is injective. This holds for the specialization homomorphism of X.2.4.

For `n = 3` the Fermat curve is an elliptic curve.
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry IndexedProjectiveSpace
open ProjHypersurface (ideal coordRing toSpec)

noncomputable section

namespace SGA.SGA1.ExposeXI.FermatDegeneration

open ConeDegeneration

/-- The variables `x` and `y`. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

variable (k : Type u) [Field k] (n : ℕ)

/-- The polynomial `xⁿ + yⁿ + zⁿ`, where `z` is the variable `none`. -/
def fermat : MvPolynomial (Option Two.{u}) k := X (some ⟨0⟩) ^ n + X (some ⟨1⟩) ^ n + X none ^ n

/-- The polynomial `xⁿ + yⁿ`. -/
def binary : MvPolynomial Two.{u} k := X ⟨0⟩ ^ n + X ⟨1⟩ ^ n

/-- Numbering the variables. -/
def number : Option Two.{u} ≃ Fin 3 where
  toFun o := o.elim 2 fun i ↦ ![0, 1] i.down
  invFun i := ![some ⟨0⟩, some ⟨1⟩, none] i
  left_inv o := by
    rcases o with _ | ⟨i⟩
    · rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

variable {k n}

lemma rename_fermat : rename number.{u} (fermat k n) = fermatPoly k 3 n := by
  simp only [fermat, fermatPoly, map_add, map_pow, rename_X, Fin.sum_univ_three]
  rfl

lemma rename_eqn : rename Equiv.ulift.{u} (FermatHypersurface.eqn k 3 n) = fermatPoly k 3 n := by
  simp only [fermatPoly, FermatHypersurface.eqn, map_sum, map_pow, rename_X]
  exact Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ rfl

lemma fermat_isHomogeneous : (fermat k n : MvPolynomial (Option Two.{u}) k).IsHomogeneous n := by
  have h (o : Option Two.{u}) : (X o ^ n : MvPolynomial (Option Two.{u}) k).IsHomogeneous n := by
    simpa using (isHomogeneous_X k o).pow n
  exact ((h _).add (h _)).add (h _)

lemma irreducible_fermat [IsAlgClosed k] (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) :
    Irreducible (fermat k n : MvPolynomial (Option Two.{u}) k) := by
  have h1 := irreducible_fermatPoly k hn hnk 0
  rw [← MulEquiv.irreducible_iff (renameEquiv k number.{u}).toMulEquiv]
  change Irreducible (rename number.{u} (fermat k n))
  rw [rename_fermat]
  exact h1

/-- Two hypersurfaces whose equations become equal when the variables are numbered are isomorphic. -/
lemma exists_iso_of_rename_eq {σ σ' : Type u} (ε : σ ≃ Fin 3) (ε' : σ' ≃ Fin 3)
    {G : MvPolynomial σ k} {G' : MvPolynomial σ' k} {d : ℕ} (hG : G.IsHomogeneous d)
    (hG' : G'.IsHomogeneous d) (h : rename ε G = rename ε' G') :
    ∃ e : projHypersurface G hG ≅ projHypersurface G' hG', e.hom ≫ toSpec G' hG' = toSpec G hG := by
  have key : ∀ (F F' : MvPolynomial (Fin 3) k) (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d),
      F = F' → ∃ e : ExposeX.PlaneCurve.curve hF ≅ ExposeX.PlaneCurve.curve hF',
        e.hom ≫ ExposeX.PlaneCurve.inPlane hF' ≫
          Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2 =
          ExposeX.PlaneCurve.inPlane hF ≫
            Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 2 := by
    rintro F _ hF hF' rfl
    exact ⟨Iso.refl _, Category.id_comp _⟩
  obtain ⟨e, he⟩ := key _ _ (ExposeX.PlaneCurve.isHomogeneous_rename ε hG)
    (ExposeX.PlaneCurve.isHomogeneous_rename ε' hG') h
  refine ⟨(ExposeX.PlaneCurve.numberIso ε hG).symm ≪≫ e ≪≫ ExposeX.PlaneCurve.numberIso ε' hG', ?_⟩
  rw [ExposeX.PlaneCurve.inPlane_toSpec ε hG, ExposeX.PlaneCurve.inPlane_toSpec ε' hG'] at he
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, he, Iso.symm_hom,
    Iso.inv_hom_id_assoc]

/-- The Fermat curve is smooth. -/
theorem smooth_fermat (hnk : (n : k) ≠ 0) :
    Smooth (toSpec (fermat k n : MvPolynomial (Option Two.{u}) k) fermat_isHomogeneous) := by
  obtain ⟨e, he⟩ := exists_iso_of_rename_eq number.{u} Equiv.ulift.{u}
    (fermat_isHomogeneous (k := k) (n := n)) (FermatHypersurface.eqn_isHomogeneous k 3 n)
    (rename_fermat.trans rename_eqn.symm)
  have := FermatHypersurface.smooth_toSpec (k := k) (M := 3) hnk
  rw [← he]
  infer_instance

lemma atZero_fermat (hn : n ≠ 0) : atZero (fermat k n) = binary.{u} k n := by
  simp [atZero, fermat, binary, hn]

lemma binary_isHomogeneous : (binary k n : MvPolynomial Two.{u} k).IsHomogeneous n := by
  have h (o : Two.{u}) : (X o ^ n : MvPolynomial Two.{u} k).IsHomogeneous n := by
    simpa using (isHomogeneous_X k o).pow n
  exact (h _).add (h _)

/-- The polynomial `xⁿ + yⁿ` has no multiple factor: a multiple factor would divide the two partial
derivatives `n xⁿ⁻¹` and `n yⁿ⁻¹`. -/
lemma squarefree_binary (hnk : (n : k) ≠ 0) : Squarefree (binary k n : MvPolynomial Two.{u} k) := by
  intro Q ⟨R, hQ⟩
  have hd (i : Two.{u}) : Q ∣ pderiv i (binary k n) := by
    rw [hQ, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    exact ⟨Q * pderiv i R + R * (pderiv i Q + pderiv i Q), by ring⟩
  have hu : IsUnit (C (n : k) : MvPolynomial Two.{u} k) := (isUnit_iff_ne_zero.2 hnk).map C
  have h0 : pderiv (⟨0⟩ : Two.{u}) (binary k n) = C (n : k) * X ⟨0⟩ ^ (n - 1) := by
    rw [binary, map_add, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by simp)]
    simp
  have h1 : pderiv (⟨1⟩ : Two.{u}) (binary k n) = C (n : k) * X ⟨1⟩ ^ (n - 1) := by
    rw [binary, map_add, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by simp)]
    simp
  have h0' : Q ∣ X ⟨0⟩ ^ (n - 1) := hu.dvd_mul_left.1 (h0 ▸ hd ⟨0⟩)
  have h1' : Q ∣ X ⟨1⟩ ^ (n - 1) := hu.dvd_mul_left.1 (h1 ▸ hd ⟨1⟩)
  have hrel : IsRelPrime (X (⟨0⟩ : Two.{u}) : MvPolynomial Two.{u} k) (X ⟨1⟩) :=
    X_prime.irreducible.isRelPrime_iff_not_dvd.mpr (by simp [X_dvd_X])
  exact (hrel.pow (m := n - 1) (n := n - 1)) h0' h1'

lemma binary_ne_zero (hn : n ≠ 0) : (binary k n : MvPolynomial Two.{u} k) ≠ 0 := by
  intro h
  have := congrArg (eval (fun i : Two.{u} ↦ if i = ⟨0⟩ then (1 : k) else 0)) h
  simp [binary, hn] at this

lemma isReduced_coordRing_binary (hnk : (n : k) ≠ 0) :
    _root_.IsReduced (coordRing (binary_isHomogeneous (k := k) (n := n))) := by
  have h := (squarefree_binary.{u} hnk).isRadical
  rw [isRadical_iff_span_singleton] at h
  exact (Ideal.isRadical_iff_quotient_reduced _).1 h

/-- `x` is not nilpotent on `xⁿ + yⁿ = 0`. -/
lemma not_isNilpotent_mk_X [IsAlgClosed k] (hn : n ≠ 0) : ¬ IsNilpotent
    (Ideal.Quotient.mk (ideal (binary k n) binary_isHomogeneous).toIdeal (X (⟨0⟩ : Two.{u}))) := by
  rintro ⟨m, hm⟩
  rw [← map_pow] at hm
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hm)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (Nat.pos_of_ne_zero hn)
  have := congrArg (eval (fun i : Two.{u} ↦ if i = ⟨0⟩ then (1 : k) else c)) hQ
  simp [binary, hc] at this

variable (k n) in
/-- The family `xⁿ + yⁿ + (τ z)ⁿ = 0` over the `τ`-line. -/
abbrev toLine : projHypersurface (family (fermat.{u} k n)) (family_isHomogeneous fermat_isHomogeneous) ⟶
    Spec (.of (Polynomial k)) :=
  ConeDegeneration.toLine (fermat_isHomogeneous (k := k) (n := n))

/-- The Fermat curve over an algebraically closed field is not simply connected. -/
theorem not_isSimplyConnected_fermat [IsAlgClosed k] (hn : 3 ≤ n) (hnk : (n : k) ≠ 0) :
    ¬ IsSimplyConnected (projHypersurface (fermat.{u} k n) fermat_isHomogeneous) := by
  have := smooth_fermat.{u} (k := k) hnk
  exact ExposeX.PlaneCurve.not_isSimplyConnected number _ (irreducible_fermat (by omega) hnk) hn

/-- The Fermat curve has genus `(n - 1) (n - 2) / 2`. -/
theorem genus_fermat [IsAlgClosed k] (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) :
    AlgebraicGeometry.genus (toSpec (fermat.{u} k n) fermat_isHomogeneous) =
      (n - 1) * (n - 2) / 2 := by
  have := smooth_fermat.{u} (k := k) hnk
  exact ExposeX.PlaneCurve.genus_toSpec number _ (irreducible_fermat hn hnk) hn

/-- **X.2.5, an explicit example where specialization is not injective.** Let `n ≥ 3` be a number that
is not zero in the algebraically closed field `k`. The family `xⁿ + yⁿ + (τ z)ⁿ = 0` over the `τ`-line is
proper and separable with geometrically connected fibres. A geometric fibre where `τ ≠ 0` is isomorphic
to the Fermat curve `xⁿ + yⁿ + zⁿ = 0` over its field; this curve is smooth, of genus
`(n - 1) (n - 2) / 2`, and not simply connected. A geometric fibre where `τ = 0` is simply connected; it
consists of `n` lines through one point.

SGA takes elliptic curves that degenerate to two conics, to two tangent curves or to a cuspidal curve.
Here, for `n = 3`, an elliptic curve degenerates to three lines through one point. -/
theorem fermatDegeneration [IsAlgClosed k] (hn : 3 ≤ n) (hnk : (n : k) ≠ 0) :
    IsProper (toLine.{u} k n) ∧ ExposeX.IsSeparable (toLine.{u} k n) ∧
      GeometricallyConnected (toLine.{u} k n) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : Polynomial k →+* K), φ Polynomial.X ≠ 0 →
        Nonempty (pullback (toLine.{u} k n) (Spec.map (CommRingCat.ofHom φ)) ≅
          projHypersurface (fermat.{u} K n) fermat_isHomogeneous) ∧
        ¬ IsSimplyConnected (pullback (toLine.{u} k n) (Spec.map (CommRingCat.ofHom φ)))) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : Polynomial k →+* K), φ Polynomial.X = 0 →
        IsSimplyConnected (pullback (toLine.{u} k n) (Spec.map (CommRingCat.ofHom φ))) := by
  have hirr := irreducible_fermat.{u} (k := k) (by omega) hnk
  have hint := ExposeX.PlaneCurve.isIntegral_hypersurface number.{u} fermat_isHomogeneous hirr
    (by omega)
  have hat := atZero_fermat.{u} (k := k) (n := n) (by omega)
  have hp : (ideal (fermat.{u} k n) fermat_isHomogeneous).toIdeal.IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  have hdom : IsDomain (coordRing (fermat_isHomogeneous.{u} (k := k) (n := n))) :=
    Ideal.Quotient.isDomain _
  -- the hypotheses of `coneDegeneration`, for any equation equal to `xⁿ + yⁿ`
  have key (P : MvPolynomial Two.{u} k) (hP : P.IsHomogeneous n) (h : P = binary k n) :
      _root_.IsReduced (coordRing hP) ∧
        ∃ i, ¬ IsNilpotent (Ideal.Quotient.mk (ideal P hP).toIdeal (X i)) := by
    subst h
    exact ⟨isReduced_coordRing_binary hnk, _, not_isNilpotent_mk_X (by omega)⟩
  obtain ⟨h1, h2⟩ := key _ (atZero_isHomogeneous fermat_isHomogeneous) hat
  obtain ⟨a, b, c, d, e⟩ := coneDegeneration (fermat_isHomogeneous.{u} (k := k) (n := n)) inferInstance
    h1 (by rw [hat]; exact binary_ne_zero (by omega)) h2
  refine ⟨a, b, c, fun K _ _ φ hφ ↦ ⟨?_, fun h ↦ not_isSimplyConnected_fermat hn hnk ((d K φ hφ).1 h)⟩,
    e⟩
  obtain ⟨e₁⟩ := nonempty_iso_of_ne_zero fermat_isHomogeneous φ hφ (IsPullback.of_hasPullback _ _)
  obtain ⟨e₂⟩ := ProjHypersurface.nonempty_iso_of_eq (ProjHypersurface.isHomogeneous_map _ fermat_isHomogeneous)
    (fermat_isHomogeneous (k := K) (n := n)) (show map (φ.comp Polynomial.C) (fermat.{u} k n) = _ by
      simp [fermat])
  exact ⟨e₁ ≪≫ e₂⟩

/-- **X.2.5.** In the family of `fermatDegeneration`, no homomorphism from the fundamental group of a
geometric fibre where `τ ≠ 0` to that of a geometric fibre where `τ = 0` is injective. This applies to
the specialization homomorphism of X.2.4. -/
theorem not_injective_fermatDegeneration [IsAlgClosed k] (hn : 3 ≤ n) (hnk : (n : k) ≠ 0)
    {K₀ K₁ : Type u} [Field K₀] [IsAlgClosed K₀] [Field K₁] [IsAlgClosed K₁]
    (φ₀ : Polynomial k →+* K₀) (φ₁ : Polynomial k →+* K₁) (h₀ : φ₀ Polynomial.X = 0)
    (h₁ : φ₁ Polynomial.X ≠ 0)
    (a₀ : Spec (.of K₀) ⟶ pullback (toLine.{u} k n) (Spec.map (CommRingCat.ofHom φ₀)))
    (a₁ : Spec (.of K₁) ⟶ pullback (toLine.{u} k n) (Spec.map (CommRingCat.ofHom φ₁)))
    (sp : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀) :
    ¬ Function.Injective sp := by
  obtain ⟨-, -, hgc, h2, h3⟩ := fermatDegeneration.{u} (k := k) hn hnk
  intro hinj
  have hc₀ := (h3 K₀ φ₀ h₀).1
  have hc₁ : ConnectedSpace ↥(pullback (toLine.{u} k n) (Spec.map (CommRingCat.ofHom φ₁))) :=
    hgc.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback _ _)
  have hs := (isSimplyConnected_iff_subsingleton K₀ a₀).1 (h3 K₀ φ₀ h₀)
  exact (h2 K₁ φ₁ h₁).2 ((isSimplyConnected_iff_subsingleton K₁ a₁).2 hinj.subsingleton)

end SGA.SGA1.ExposeXI.FermatDegeneration
