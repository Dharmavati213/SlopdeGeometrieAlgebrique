/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.KillingPolynomialCondition
import SGA.Foundations.CommAlg.McCoy
import SGA.SGA3.ExposeXIV.StrictlyLocallyNilpotent
import SGA.SGA3.ExposeXIV.FittingLocalCharpoly
import Mathlib.LinearAlgebra.TensorProduct.Prod


/-!
# SGA 3, Exposé XIV, 2.14: under (C₃), Cartan subalgebras are strictly nilpotent

Over `Spec A`, with `L` free with basis `b`, condition (C₃) of 2.9 is the hypothesis of
`rank_eq_and_isRegularSection_of_polyCharpoly` (`KillingPolynomialCondition`): the Killing
polynomial of `L` is `t ^ r (t ^ (n - r) + ⋯ + c_{n-r})` with `c_{n-r}(s) ≠ 0` at every point `s`.
`isStrictlyNilpotent_of_isCartanSubalgebra`: then every Cartan subalgebra `D` of `L` which is free
with a free complement is strictly nilpotent (2.2): its Killing polynomial is `t ^ rank D`. For
any Cartan subalgebra, `isStrictlyLocallyNilpotent_of_isCartanSubalgebra`: `D` is strictly locally
nilpotent, by the free case over the local rings `A_p`, where `A_p ⊗ D ≅ lieSubalgebraBaseChange
A_p D` (`lieEquivLieSubalgebraBaseChange`) and strict nilpotence does not depend on the basis
(`IsStrictlyNilpotent.of_lieEquiv`).

SGA says that the proof is immediate. Over a reduced base it is 2.3; in general it takes an
argument. Let `x` be the generic point of `D`, over `B = A[x₁, …, x_d]`.

* The matrix of `ad(x)` on `L = D ⊕ C` is block triangular, so `χ_L(x) = χ_D(x) G` for some
  `G ∈ B[t]` (`exists_charpoly_ad_eq_mul`, from `exists_charpoly_eq_mul_of_snd_eq_zero`).
* `t ^ r` divides `χ_L(x)` by (C₃), and `χ_D(x)` is monic of degree `rank D ≤ r`; so if `G(0)` is a
  non-zero-divisor of `B`, then `χ_D(x) = t ^ rank D` (`eq_X_pow_of_coeff_mul_eq_zero`).
* By McCoy's theorem (`Foundations/CommAlg/McCoy`) it is enough that the coefficients of `G(0)`
  generate the unit ideal, that is, that at every point `s` one of them does not vanish. Over an
  algebraic closure `K` of `k(s)`, the image of `K ⊗ D` in `K ⊗ L` is `Nil(a)` for a regular
  element `a` (`exists_isRegular_range_eq_nil`, the definition of a Cartan subalgebra). At the
  point `a` of `D`, `χ_D(a) = t ^ r` because `ad(a)` is nilpotent on `Nil(a)`, and the coefficient
  of `t ^ r` in `χ_L(a)` is not zero because `a` is regular; so `G(0)(a) ≠ 0`.
-/

universe u

open TensorProduct Polynomial

namespace SGA.SGA3.ExposeXIV

/-- If `P` is monic of degree `d ≤ r`, `X ^ r` divides `P G` and `G(0)` is a non-zero-divisor,
then `P = X ^ d`. -/
lemma eq_X_pow_of_coeff_mul_eq_zero {R : Type*} [CommRing R] {P G : R[X]} {r : ℕ}
    (hP : P.Monic) (hd : P.natDegree ≤ r) (hPG : ∀ i < r, (P * G).coeff i = 0)
    (hG : ∀ c : R, c * G.coeff 0 = 0 → c = 0) : P = X ^ P.natDegree := by
  have hlow : ∀ j < P.natDegree, P.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j IH =>
      intro hj
      apply hG
      have h := hPG j (lt_of_lt_of_le hj hd)
      rw [coeff_mul, Finset.sum_eq_single (j, 0)] at h
      · exact h
      · rintro ⟨i, k⟩ hik hne
        rw [Finset.mem_antidiagonal] at hik
        have hi : i < j := by
          by_contra hij
          apply hne
          have hk : k = 0 := by omega
          have hij' : i = j := by omega
          rw [hk, hij']
        rw [IH i hi (hi.trans hj), zero_mul]
      · intro h
        exact absurd (Finset.mem_antidiagonal.2 (add_zero j)) h
  ext n
  rw [coeff_X_pow]
  rcases lt_trichotomy n P.natDegree with hn | rfl | hn
  · rw [hlow n hn, ite_eq_right_iff.2 fun h ↦ absurd h hn.ne]
  · rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    exact hP.coeff_natDegree
  · rw [coeff_eq_zero_of_natDegree_lt hn, ite_eq_right_iff.2 fun h ↦ absurd h hn.ne']

/-- The characteristic polynomial of an endomorphism of `W × C` that maps `W × 0` into itself is
divisible by that of the induced endomorphism of `W`. -/
lemma exists_charpoly_eq_mul_of_snd_eq_zero {R W C : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] [AddCommGroup C] [Module R C] [Module.Free R W] [Module.Finite R W]
    [Module.Free R C] [Module.Finite R C] (e : Module.End R (W × C))
    (he : ∀ w, (e (w, 0)).2 = 0) :
    ∃ G : R[X], e.charpoly =
      (LinearMap.fst R W C ∘ₗ e ∘ₗ LinearMap.inl R W C).charpoly * G := by
  classical
  let bW := Module.Free.chooseBasis R W
  let bC := Module.Free.chooseBasis R C
  let b := bW.prod bC
  set M := LinearMap.toMatrix b b e
  refine ⟨M.toBlocks₂₂.charpoly, ?_⟩
  rw [← LinearMap.charpoly_toMatrix e b, ← LinearMap.charpoly_toMatrix _ bW]
  have hk (k : Module.Free.ChooseBasisIndex R W) : b (Sum.inl k) = (bW k, 0) :=
    Prod.ext (Module.Basis.prod_apply_inl_fst bW bC k) (Module.Basis.prod_apply_inl_snd bW bC k)
  have h₁₁ : M.toBlocks₁₁ =
      LinearMap.toMatrix bW bW (LinearMap.fst R W C ∘ₗ e ∘ₗ LinearMap.inl R W C) := by
    ext i k
    change LinearMap.toMatrix b b e (Sum.inl i) (Sum.inl k) = _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hk, Module.Basis.prod_repr_inl]
    rfl
  have h₂₁ : M.toBlocks₂₁ = 0 := by
    ext j k
    change LinearMap.toMatrix b b e (Sum.inr j) (Sum.inl k) = 0
    rw [LinearMap.toMatrix_apply, hk, Module.Basis.prod_repr_inr, he, map_zero,
      Finsupp.zero_apply]
  have hM : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    rw [← h₂₁, Matrix.fromBlocks_toBlocks]
  change M.charpoly = _
  rw [hM, Matrix.charpoly_fromBlocks_zero₂₁, h₁₁, Matrix.toBlocks_fromBlocks₂₂]


section Block

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]
  (D : LieSubalgebra A L) {C : Submodule A L} (hc : IsCompl D.toSubmodule C)
  (B : Type u) [CommRing B] [Algebra A B]

/-- `B ⊗ L ≅ (B ⊗ D) × (B ⊗ C)`, for a complement `C` of `D`. -/
noncomputable def baseChangeProdEquiv : B ⊗[A] L ≃ₗ[B] (B ⊗[A] D) × (B ⊗[A] C) :=
  ((Submodule.prodEquivOfIsCompl D.toSubmodule C hc).symm.baseChange A B L (D × C)).trans
    (TensorProduct.prodRight A B B D C)

/-- The base change `B ⊗ D → B ⊗ L` of the inclusion. -/
noncomputable abbrev lieInclBaseChange : B ⊗[A] D →ₗ[B] B ⊗[A] L :=
  (D.incl : D →ₗ⁅A⁆ L).toLinearMap.baseChange B

lemma baseChangeProdEquiv_lieIncl (w : B ⊗[A] D) :
    baseChangeProdEquiv D hc B (lieInclBaseChange D B w) = (w, 0) := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.mk_add_mk, add_zero]
  | tmul a d =>
    simp only [baseChangeProdEquiv, LinearMap.baseChange_tmul, LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul, LieHom.coe_toLinearMap]
    rw [show (Submodule.prodEquivOfIsCompl D.toSubmodule C hc).symm (D.incl d) = (d, 0) from
      Submodule.prodEquivOfIsCompl_symm_apply_left D.toSubmodule C hc d,
      TensorProduct.prodRight_tmul,
      TensorProduct.tmul_zero]

lemma lieInclBaseChange_lie (y w : B ⊗[A] D) :
    lieInclBaseChange D B ⁅y, w⁆ = ⁅lieInclBaseChange D B y, lieInclBaseChange D B w⁆ :=
  (LieAlgebra.ExtendScalars.map (AlgHom.id A B) D.incl).map_lie y w

include hc in
/-- The characteristic polynomial of `ad(y)` on `B ⊗ L`, for `y ∈ B ⊗ D`, is divisible by that of
`ad(y)` on `B ⊗ D`. -/
theorem exists_charpoly_ad_eq_mul [Module.Free A L] [Module.Finite A L] [Module.Free A D]
    [Module.Finite A D] [Module.Free A C] [Module.Finite A C] (y : B ⊗[A] D) :
    ∃ G : B[X], (LieAlgebra.ad B (B ⊗[A] L) (lieInclBaseChange D B y)).charpoly =
      (LieAlgebra.ad B (B ⊗[A] D) y).charpoly * G := by
  let E := baseChangeProdEquiv D hc B
  let e := E.conj (LieAlgebra.ad B (B ⊗[A] L) (lieInclBaseChange D B y))
  have hEsymm (w : B ⊗[A] D) : E.symm (w, 0) = lieInclBaseChange D B w := by
    rw [← baseChangeProdEquiv_lieIncl D hc B w, LinearEquiv.symm_apply_apply]
  have he (w : B ⊗[A] D) : e (w, 0) = (⁅y, w⁆, 0) := by
    simp only [e, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hEsymm]
    rw [LieAlgebra.ad_apply, ← lieInclBaseChange_lie, baseChangeProdEquiv_lieIncl]
  obtain ⟨G, hG⟩ := exists_charpoly_eq_mul_of_snd_eq_zero e (fun w ↦ by rw [he])
  refine ⟨G, ?_⟩
  rw [← LinearEquiv.charpoly_conj E, hG]
  congr 2
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inl_apply, he, LinearMap.fst_apply,
    LieAlgebra.ad_apply]

end Block


section Main

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]

/-- The point of `K ⊗ D` with coordinates `x` in the basis deduced from `bD`. -/
noncomputable abbrev basisPoint {D : LieSubalgebra A L} {κ : Type u} [Fintype κ] [DecidableEq κ]
    (bD : Module.Basis κ A D) (K : Type u) [CommRing K] [Algebra A K] (x : κ → K) : K ⊗[A] D :=
  (Algebra.TensorProduct.basis K bD).repr.symm (Finsupp.equivFunOnFinite.symm x)

lemma polyCharpoly_ad_map_aeval {D : LieSubalgebra A L} [Module.Free A D] [Module.Finite A D]
    {κ : Type u} [Fintype κ] [DecidableEq κ] (bD : Module.Basis κ A D) (K : Type u) [CommRing K]
    [Algebra A K] (x : κ → K) :
    ((LieModule.toEnd A D D).toLinearMap.polyCharpoly bD).map (MvPolynomial.aeval x).toRingHom =
      (LieAlgebra.ad K (K ⊗[A] D) (basisPoint bD K x)).charpoly := by
  rw [LinearMap.polyCharpoly, LinearMap.polyCharpolyAux_map_aeval, ← ad_baseChange_eq]
  rfl

lemma polyCharpoly_incl_map_aeval [Module.Free A L] [Module.Finite A L] {D : LieSubalgebra A L}
    {κ : Type u} [Fintype κ] [DecidableEq κ] (bD : Module.Basis κ A D) (K : Type u) [CommRing K]
    [Algebra A K] (x : κ → K) :
    (((LieModule.toEnd A L L).toLinearMap ∘ₗ (D.incl : D →ₗ⁅A⁆ L).toLinearMap).polyCharpoly
        bD).map (MvPolynomial.aeval x).toRingHom =
      (LieAlgebra.ad K (K ⊗[A] L) (lieInclBaseChange D K (basisPoint bD K x))).charpoly := by
  rw [LinearMap.polyCharpoly, LinearMap.polyCharpolyAux_map_aeval, LinearMap.baseChange_comp,
    ← LinearMap.comp_assoc, ← ad_baseChange_eq]
  rfl

/-- At a point `s`, over an algebraic closure `K` of `k(s)`, the image of `K ⊗ D` in `K ⊗ L` is
`Nil(a)` for a regular element `a` of `K ⊗ L`. -/
lemma exists_isRegular_range_eq_nil [Module.Finite A L] {D : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) (s : PrimeSpectrum A) :
    ∃ a : AlgebraicClosure s.asIdeal.ResidueField ⊗[A] L,
      LieAlgebra.IsRegular (AlgebraicClosure s.asIdeal.ResidueField) a ∧
      LinearMap.range (lieInclBaseChange D (AlgebraicClosure s.asIdeal.ResidueField)) =
        (ExposeXIII.nil _ a).toSubmodule := by
  set k := s.asIdeal.ResidueField
  set K := AlgebraicClosure k
  obtain ⟨a', hreg, heq⟩ := hD.2 s
  let e := cancelBaseChangeLieEquiv A k K L
  refine ⟨e a', (LieAlgebra.isRegular_lieEquiv_iff e a').2 hreg, ?_⟩
  rw [← map_nil_lieEquiv e a', ← heq, toSubmodule_lieSubalgebraBaseChange]
  change _ = ((D.toSubmodule.baseChange k).baseChange K).map
    (AlgebraTensorModule.cancelBaseChange A k K K L).toLinearMap
  rw [map_cancelBaseChange_baseChange, ← range_baseChange_eq]
  congr 1
  ext x
  simp


/-- `B ⊗ D → B ⊗ L` is injective when `D` has a complement. -/
lemma lieInclBaseChange_injective {D : LieSubalgebra A L} {C : Submodule A L}
    (hc : IsCompl D.toSubmodule C) (B : Type u) [CommRing B] [Algebra A B] :
    Function.Injective (lieInclBaseChange D B) := by
  let ρ : L →ₗ[A] D := Submodule.projectionOnto D.toSubmodule C hc
  have hρ : ρ ∘ₗ (D.incl : D →ₗ⁅A⁆ L).toLinearMap = LinearMap.id :=
    LinearMap.ext fun d ↦ Submodule.projectionOnto_apply_left hc d
  have h := congrArg (LinearMap.baseChange B) hρ
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
  exact Function.LeftInverse.injective (g := ρ.baseChange B) fun x ↦ congr($h x)

/-- **XIV 2.14** over an affine base on which `L` is free (with basis `b`): suppose condition (C₃)
of 2.9, that is, the Killing polynomial of `L` is `t ^ r (t ^ (n - r) + ⋯ + c_{n-r})` with
`c_{n-r}(s) ≠ 0` at every point. Then a Cartan subalgebra `D` of `L`, free with a free
complement, is strictly nilpotent: its Killing polynomial is `t ^ rank D`.

The proof: for the generic point `x` of `D`, `χ_L(x) = χ_D(x) G` (the matrix of `ad(x)` is block
triangular), `t ^ r` divides `χ_L(x)` by (C₃), and `G(0)` is a non-zero-divisor by McCoy's theorem:
at every point `s`, evaluating at a regular element of `D(s)` over an algebraic closure of `k(s)`
shows that some coefficient of `G(0)` does not vanish at `s`. -/
theorem isStrictlyNilpotent_of_isCartanSubalgebra [Module.Free A L] [Module.Finite A L]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hlow : ∀ i < r, (LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff i = 0)
    (hc : ∀ s : PrimeSpectrum A, MvPolynomial.map (algebraMap A s.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff r) ≠ 0)
    {D : LieSubalgebra A L} (hD : IsCartanSubalgebra A D) {C : Submodule A L}
    (hDC : IsCompl D.toSubmodule C) [Module.Free A C] [Module.Finite A C] [Module.Free A D]
    [Module.Finite A D] {κ : Type u} [Fintype κ] [DecidableEq κ] (bD : Module.Basis κ A D) :
    IsStrictlyNilpotent bD := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim (α := Polynomial (MvPolynomial κ A)) _ _
  set PL := LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b
  set PD := (LieModule.toEnd A D D).toLinearMap.polyCharpoly bD
  set PLD := ((LieModule.toEnd A L L).toLinearMap ∘ₗ
    (D.incl : D →ₗ⁅A⁆ L).toLinearMap).polyCharpoly bD
  set B := MvPolynomial κ A
  have hgen (P : Polynomial B) :
      P.map (MvPolynomial.aeval (MvPolynomial.X : κ → B)).toRingHom = P := by
    rw [MvPolynomial.aeval_X_left]
    exact Polynomial.map_id
  -- the generic point: `PLD = PD * G`
  obtain ⟨G, hG⟩ := exists_charpoly_ad_eq_mul D hDC B (basisPoint bD B MvPolynomial.X)
  rw [← polyCharpoly_incl_map_aeval, ← polyCharpoly_ad_map_aeval, hgen, hgen] at hG
  -- (C₃) for `PLD`
  have hPLD (i : ℕ) (hi : i < r) : PLD.coeff i = 0 := by
    have h := congrArg (fun P ↦ P.coeff i) (polyCharpoly_incl_map_aeval bD B MvPolynomial.X)
    simp only [hgen] at h
    rw [h]
    have := LinearMap.polyCharpoly_coeff_eval
      (LieModule.toEnd B (B ⊗[A] L) (B ⊗[A] L)).toLinearMap (Algebra.TensorProduct.basis B b)
      (lieInclBaseChange D B (basisPoint bD B MvPolynomial.X)) i
    rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, hlow i hi, map_zero, map_zero] at this
    exact this.symm
  have hmonic : PD.Monic := LinearMap.polyCharpoly_monic _ _
  have hdeg : PD.natDegree = Module.finrank A D := LinearMap.polyCharpoly_natDegree _ _
  -- the fibres
  have key (s : PrimeSpectrum A) :
      PD.natDegree = r ∧ ∃ m, (G.coeff 0).coeff m ∉ s.asIdeal := by
    set k := s.asIdeal.ResidueField
    set K := AlgebraicClosure k
    obtain ⟨a, hreg, hrange⟩ := exists_isRegular_range_eq_nil hD s
    obtain ⟨y, hy⟩ : a ∈ LinearMap.range (lieInclBaseChange D K) := by
      rw [hrange]
      exact (ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩
    set x : κ → K := fun j ↦ (Algebra.TensorProduct.basis K bD).repr y j
    have hpt : basisPoint bD K x = y := by
      change (Algebra.TensorProduct.basis K bD).repr.symm
        (Finsupp.equivFunOnFinite.symm ⇑((Algebra.TensorProduct.basis K bD).repr y)) = y
      rw [Finsupp.equivFunOnFinite_symm_coe, LinearEquiv.symm_apply_apply]
    -- the rank of `K ⊗ L` is `r`
    have hrankK : LieAlgebra.rank K (K ⊗[A] L) = r := by
      rw [LieAlgebra.rank, LieModule.rank, LinearMap.nilRank_eq_polyCharpoly_natTrailingDegree _
        (Algebra.TensorProduct.basis K b), polyCharpoly_toEnd_baseChange]
      have hr : (PL.map (MvPolynomial.map (algebraMap A K))).coeff r ≠ 0 := by
        rw [Polynomial.coeff_map, IsScalarTower.algebraMap_eq A k K, ← MvPolynomial.map_map]
        exact fun h ↦ hc s ((MvPolynomial.map_injective _ (algebraMap k K).injective)
          (h.trans (map_zero _).symm))
      refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hr)
        (Polynomial.le_natTrailingDegree (fun h ↦ hr (by rw [h, Polynomial.coeff_zero]))
          fun i hi ↦ ?_)
      rw [Polynomial.coeff_map, hlow i hi, map_zero]
    -- the dimension of `K ⊗ D` is `r`
    have hd : Module.finrank K (K ⊗[A] D) = r := by
      rw [← LinearMap.finrank_range_of_inj (lieInclBaseChange_injective hDC K), hrange, ← hrankK]
      exact (ExposeXIII.isRegular_iff_finrank_nil a).1 hreg
    -- `ad(y)` is nilpotent on `K ⊗ D`
    have hchar : (LieAlgebra.ad K (K ⊗[A] D) y).charpoly = Polynomial.X ^ r := by
      rw [← hd, LinearMap.charpoly_eq_X_pow_iff]
      intro w
      have hw : lieInclBaseChange D K w ∈ ExposeXIII.nil K a := by
        rw [← LieSubalgebra.mem_toSubmodule, ← hrange]
        exact ⟨w, rfl⟩
      obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff _ _ _).1 hw
      refine ⟨n, lieInclBaseChange_injective hDC K ?_⟩
      rw [map_zero, ← hn, ← hy]
      clear hn hw
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, lieInclBaseChange_lie, ih,
          pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    have hcoeff : (LieAlgebra.ad K (K ⊗[A] L) a).charpoly.coeff r ≠ 0 := by
      rw [← hrankK]
      exact hreg
    have hGK := congrArg (Polynomial.map (MvPolynomial.aeval x).toRingHom) hG
    rw [Polynomial.map_mul, polyCharpoly_incl_map_aeval, polyCharpoly_ad_map_aeval, hpt, hy,
      hchar] at hGK
    refine ⟨hdeg.trans ((Module.finrank_baseChange).symm.trans hd), ?_⟩
    by_contra hall
    push Not at hall
    apply hcoeff
    rw [hGK, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, Nat.sub_self,
      Polynomial.coeff_map]
    change MvPolynomial.aeval x (G.coeff 0) = 0
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [IsScalarTower.algebraMap_apply A k K,
      (Ideal.algebraMap_residueField_eq_zero).2 (hall m), map_zero, zero_mul]
  obtain ⟨s⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  have hdr : PD.natDegree = r := (key s).1
  have hG0 (c : B) (hc0 : c * G.coeff 0 = 0) : c = 0 := by
    rw [mul_comm] at hc0
    refine SGA.Foundations.mvPolynomial_eq_zero_of_mul_eq_zero (fun a ha ↦ ?_) hc0
    have hspan : Ideal.span (Set.range fun m ↦ (G.coeff 0).coeff m) = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨m, hm⟩ := (key ⟨M, hM.isPrime⟩).2
      exact hm (hle (Ideal.subset_span ⟨m, rfl⟩))
    have hle : Ideal.span (Set.range fun m ↦ (G.coeff 0).coeff m) ≤
        LinearMap.ker (LinearMap.mulLeft A a) := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      have := congrArg (MvPolynomial.coeff m) ha
      rwa [MvPolynomial.coeff_smul, MvPolynomial.coeff_zero, smul_eq_mul] at this
    have h1 := hle (hspan ▸ Submodule.mem_top : (1 : A) ∈ _)
    rwa [LinearMap.mem_ker, LinearMap.mulLeft_apply, mul_one] at h1
  have hX := eq_X_pow_of_coeff_mul_eq_zero hmonic hdr.le
    (fun i hi ↦ by rw [← hG]; exact hPLD i hi) hG0
  change PD = Polynomial.X ^ Module.finrank A D
  rw [← hdeg]
  exact hX

end Main

/-- A monic polynomial whose coefficients below its degree vanish is a power of `X`. -/
lemma eq_X_pow_of_monic_of_coeff_eq_zero {R : Type*} [CommSemiring R] {P : R[X]} (hP : P.Monic)
    (h : ∀ k < P.natDegree, P.coeff k = 0) : P = X ^ P.natDegree := by
  ext n
  rw [coeff_X_pow]
  rcases lt_trichotomy n P.natDegree with hn | rfl | hn
  · rw [h n hn, ite_eq_right_iff.2 fun h ↦ absurd h hn.ne]
  · rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    exact hP.coeff_natDegree
  · rw [coeff_eq_zero_of_natDegree_lt hn, ite_eq_right_iff.2 fun h ↦ absurd h hn.ne']

/-- Strict nilpotence (2.2) does not depend on the basis, and is invariant under isomorphisms of
Lie algebras. -/
lemma IsStrictlyNilpotent.of_lieEquiv {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [Module.Free R L₁] [Module.Finite R L₁]
    [Module.Free R L₂] [Module.Finite R L₂] {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : L₁ ≃ₗ⁅R⁆ L₂) {b₁ : Module.Basis ι₁ R L₁}
    (b₂ : Module.Basis ι₂ R L₂) (h : IsStrictlyNilpotent b₁) : IsStrictlyNilpotent b₂ := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim (α := Polynomial (MvPolynomial ι₂ R)) _ _
  let bₘ := Module.Free.chooseBasis R L₁
  have hconj : (LieAlgebra.ad R L₂ : L₂ →ₗ[R] Module.End R L₂).polyCharpoly
      (b₁.map e.toLinearEquiv) =
        (LieAlgebra.ad R L₁ : L₁ →ₗ[R] Module.End R L₁).polyCharpoly b₁ := by
    rw [LinearMap.polyCharpoly, LinearMap.polyCharpolyAux_basisIndep _ _ _
      (bₘ.map e.toLinearEquiv), LinearMap.polyCharpoly,
      LinearMap.polyCharpolyAux_basisIndep _ _ _ bₘ]
    exact SGA.Foundations.polyCharpolyAux_conj _ _ e.toLinearEquiv e.toLinearEquiv
      (fun x m ↦ (e.map_lie x m).symm) b₁ bₘ
  have hn : Module.finrank R L₂ = Module.finrank R L₁ := e.toLinearEquiv.finrank_eq.symm
  change (LieAlgebra.ad R L₂ : L₂ →ₗ[R] Module.End R L₂).polyCharpoly b₂ = X ^ _
  have hdeg := LinearMap.polyCharpoly_natDegree
    (LieAlgebra.ad R L₂ : L₂ →ₗ[R] Module.End R L₂) b₂
  rw [← hdeg]
  refine eq_X_pow_of_monic_of_coeff_eq_zero (LinearMap.polyCharpoly_monic _ _) fun k hk ↦ ?_
  refine LinearMap.polyCharpoly_coeff_eq_zero_of_basis _ (b₁.map e.toLinearEquiv) b₂ k ?_
  have h' : (LieAlgebra.ad R L₁ : L₁ →ₗ[R] Module.End R L₁).polyCharpoly b₁ =
      X ^ Module.finrank R L₁ := h
  rw [hconj, h', coeff_X_pow, ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]


section Projective

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]

/-- `A' ⊗ D ≅ lieSubalgebraBaseChange A' D` as Lie algebras over `A'`, for `D` with a
complement. -/
noncomputable def lieEquivLieSubalgebraBaseChange {D : LieSubalgebra A L} {C : Submodule A L}
    (hc : IsCompl D.toSubmodule C) (A' : Type u) [CommRing A'] [Algebra A A'] :
    A' ⊗[A] D ≃ₗ⁅A'⁆ lieSubalgebraBaseChange A' D := by
  have hmem (x : A' ⊗[A] D) : lieInclBaseChange D A' x ∈ lieSubalgebraBaseChange A' D := by
    rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_lieSubalgebraBaseChange]
    have : LinearMap.range (D.incl : D →ₗ⁅A⁆ L).toLinearMap = D.toSubmodule := by
      ext y
      simp
    rw [← this, range_baseChange_eq]
    exact ⟨x, rfl⟩
  let f : A' ⊗[A] D →ₗ⁅A'⁆ lieSubalgebraBaseChange A' D :=
    { toFun x := ⟨lieInclBaseChange D A' x, hmem x⟩
      map_add' x y := Subtype.ext (map_add _ x y)
      map_smul' c x := Subtype.ext (map_smul _ c x)
      map_lie' {x y} := Subtype.ext (lieInclBaseChange_lie D A' x y) }
  refine LieEquiv.ofBijective f ⟨fun x y h ↦ lieInclBaseChange_injective hc A'
    (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ ?_⟩
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_lieSubalgebraBaseChange] at hz
  have : LinearMap.range (D.incl : D →ₗ⁅A⁆ L).toLinearMap = D.toSubmodule := by
    ext y
    simp
  rw [← this, range_baseChange_eq] at hz
  obtain ⟨x, rfl⟩ := hz
  exact ⟨x, rfl⟩

/-- **XIV 2.14** over an affine base on which `L` is free (with basis `b`), as in SGA: under
condition (C₃) of 2.9, every Cartan subalgebra `D` of `L` is strictly locally nilpotent (2.2). At
each prime `p`, `A_p ⊗ D` is free with a free complement, and
`isStrictlyNilpotent_of_isCartanSubalgebra` applies. -/
theorem isStrictlyLocallyNilpotent_of_isCartanSubalgebra [Module.Free A L] [Module.Finite A L]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A L) {r : ℕ}
    (hlow : ∀ i < r, (LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff i = 0)
    (hc : ∀ s : PrimeSpectrum A, MvPolynomial.map (algebraMap A s.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd A L L).toLinearMap b).coeff r) ≠ 0)
    {D : LieSubalgebra A L} (hD : IsCartanSubalgebra A D) [Module.Finite A D]
    [Module.Projective A D] : IsStrictlyLocallyNilpotent A D := by
  intro p _
  classical
  set Ap := Localization.AtPrime p
  obtain ⟨π, hπ, hrange⟩ := hD.1
  have hcA : IsCompl D.toSubmodule (LinearMap.ker π) :=
    hrange ▸ LinearMap.IsIdempotentElem.isCompl hπ
  -- (C₃) over `A_p`
  let bp := Algebra.TensorProduct.basis Ap b
  have hlowp (i : ℕ) (hi : i < r) : (LinearMap.polyCharpoly
      (LieModule.toEnd Ap (Ap ⊗[A] L) (Ap ⊗[A] L)).toLinearMap bp).coeff i = 0 := by
    rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, hlow i hi, map_zero]
  have hcp (q : PrimeSpectrum Ap) : MvPolynomial.map (algebraMap Ap q.asIdeal.ResidueField)
      ((LinearMap.polyCharpoly (LieModule.toEnd Ap (Ap ⊗[A] L) (Ap ⊗[A] L)).toLinearMap
        bp).coeff r) ≠ 0 := by
    set P : Ideal A := q.asIdeal.comap (algebraMap A Ap)
    let φ := Ideal.ResidueField.map P q.asIdeal (algebraMap A Ap) rfl
    have hφ : φ.comp (algebraMap A P.ResidueField) =
        (algebraMap Ap q.asIdeal.ResidueField).comp (algebraMap A Ap) := by
      ext x
      exact Ideal.ResidueField.map_algebraMap _ _ _ _ x
    rw [polyCharpoly_toEnd_baseChange, Polynomial.coeff_map, MvPolynomial.map_map, ← hφ,
      ← MvPolynomial.map_map]
    exact fun h ↦ hc ⟨P, Ideal.IsPrime.comap _⟩ ((MvPolynomial.map_injective _ φ.injective)
      (h.trans (map_zero _).symm))
  -- the Cartan subalgebra `D_p` and its complement
  set Dp := lieSubalgebraBaseChange Ap D
  have hDp : IsCartanSubalgebra Ap Dp := hD.baseChange Ap
  have hπp := isIdempotentElem_baseChange hπ Ap
  have hrangep : LinearMap.range (π.baseChange Ap) = Dp.toSubmodule := by
    rw [← range_baseChange_eq, hrange]
    rfl
  have hcp' : IsCompl Dp.toSubmodule (LinearMap.ker (π.baseChange Ap)) :=
    hrangep ▸ LinearMap.IsIdempotentElem.isCompl hπp
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hcp'
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hcp'.symm
  have : Module.Free Ap Dp := Module.free_of_flat_of_isLocalRing
  have : Module.Free Ap (LinearMap.ker (π.baseChange Ap)) := Module.free_of_flat_of_isLocalRing
  have hSN := isStrictlyNilpotent_of_isCartanSubalgebra bp hlowp hcp hDp hcp'
    (Module.Free.chooseBasis Ap Dp)
  exact hSN.of_lieEquiv (lieEquivLieSubalgebraBaseChange hcA Ap).symm _

end Projective

end SGA.SGA3.ExposeXIV
