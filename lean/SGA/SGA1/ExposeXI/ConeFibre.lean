/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Localization.Integral
import SGA.SGA1.ExposeXI.ConeAlgebra

/-!
# The fibres of the line that covers a projecting cone (XI.3)

We keep the notation of `SGA.SGA1.ExposeXI.ConeAlgebra`. Over the open set `D₊(xⱼ)` of the cone
`Y = Proj S[t]`, the morphism from the projective line over `ConeBase x` to `Y` is given by a ring
homomorphism `A → C`. For every homomorphism from `A` to a field `K`, the ring `K ⊗ C` is a domain
(`isDomain_tensorProduct_away`): it is `K[T, y₁, …, y_n]` with one element made invertible.
-/

universe u

open MvPolynomial HomogeneousLocalization TensorProduct
open AlgebraicGeometry.IndexedProjectiveSpace (grading X_mem_grading)

namespace SGA.SGA1.ExposeXI.Cone

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜] {ι : Type u} [Fintype ι] (x : ι → S)

section Ext

variable {B : Type u} [CommRing B] {t : MvPolynomial Two.{u} B} (ht : t ∈ grading Two.{u} B 1)

/-- Homomorphisms from `B[a, b]_(t)`, `t` of degree `1`, that agree on `B`, on `a / t` and on `b / t`
are equal. -/
lemma line_away_hom_ext {D : Type*} [CommRing D] {u v : Away (grading Two.{u} B) t →+* D}
    (hB : ∀ β : B, u (awayFrac (d := 0) _ ht (C β) (isHomogeneous_C _ β)) =
      v (awayFrac (d := 0) _ ht (C β) (isHomogeneous_C _ β)))
    (h0 : u (awayFrac _ ht (X 0) (X_mem_grading 0)) = v (awayFrac _ ht (X 0) (X_mem_grading 0)))
    (h1 : u (awayFrac _ ht (X 1) (X_mem_grading 1)) = v (awayFrac _ ht (X 1) (X_mem_grading 1))) :
    u = v := by
  have hmon (m0 m1 : ℕ) (β : B) (h) :
      u (awayFrac _ ht (C β * X 0 ^ m0 * X 1 ^ m1) (d := m0 + m1) h) =
        v (awayFrac _ ht (C β * X 0 ^ m0 * X 1 ^ m1) (d := m0 + m1) h) := by
    have : awayFrac _ ht (C β * X 0 ^ m0 * X 1 ^ m1) (d := m0 + m1) h =
        awayFrac (d := 0) _ ht (C β) (isHomogeneous_C _ β) *
          awayFrac _ ht (X 0) (X_mem_grading 0) ^ m0 *
          awayFrac _ ht (X 1) (X_mem_grading 1) ^ m1 := by
      have h₁ : C β * X 0 ^ m0 ∈ grading Two.{u} B m0 := by
        have := (isHomogeneous_C Two.{u} β).mul (isHomogeneous_X_pow (R := B) (0 : Two.{u}) m0)
        rwa [zero_add] at this
      rw [awayFrac_mul_pow _ ht rfl h₁ (X_mem_grading 1),
        awayFrac_mul_pow _ ht (zero_add m0) (isHomogeneous_C _ β) (X_mem_grading 0)]
    rw [this, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h0, h1, hB]
  ext z
  obtain ⟨d, p, hp, rfl⟩ := awayFrac_surjective _ ht z
  let N : AddSubmonoid (MvPolynomial Two.{u} B) :=
    { carrier := {p | ∃ hp : p ∈ grading Two.{u} B d,
        u (awayFrac _ ht p hp) = v (awayFrac _ ht p hp)}
      add_mem' := by
        rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
        refine ⟨add_mem hp hq, ?_⟩
        rw [awayFrac_add _ ht hp hq, map_add, map_add, hp', hq']
      zero_mem' := ⟨zero_mem _, by rw [awayFrac_zero, map_zero, map_zero]⟩ }
  suffices p ∈ N from this.choose_spec
  rw [p.as_sum]
  refine sum_mem fun m hm ↦ ?_
  have hmd : m 0 + m 1 = d := by
    have := (mem_homogeneousSubmodule _ _).mp hp (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]
    simp
    rfl
  have hmono : monomial m (coeff m p) = C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), ← Equiv.ulift.symm.prod_comp,
      Fin.prod_univ_two, mul_assoc]
    rfl
  subst hmd
  rw [hmono]
  have hmem : C (coeff m p) * X 0 ^ m 0 * X 1 ^ m 1 ∈ grading Two.{u} B (m 0 + m 1) := by
    rw [← hmono]
    exact isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_sum, ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]
      rfl)
  exact ⟨hmem, hmon _ _ _ hmem⟩

end Ext

section Frac

variable {j : ι} (hj : x j ∈ 𝒜 1)

include hj in
lemma coneHom_C_mem : coneHom 𝒜 x (Polynomial.C (x j)) ∈ grading Two.{u} (ConeBase x) 1 :=
  (coneHom 𝒜 x).map_mem (Polynomial.C_mem_totalGrading hj)

lemma C_mem_grading (β : ConeBase x) : (C β : MvPolynomial Two.{u} (ConeBase x)) ∈
    grading Two.{u} (ConeBase x) 0 :=
  isHomogeneous_C _ _

/-- The homomorphism from `B = ConeBase x` to the ring `B[a, b]_(xⱼ a)`. -/
noncomputable def awayConst : ConeBase x →+*
    Away (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x (Polynomial.C (x j))) where
  toFun β := awayFrac _ (coneHom_C_mem 𝒜 x hj) (C β) (C_mem_grading x β)
  map_one' := by
    rw [← awayFrac_one _ (coneHom_C_mem 𝒜 x hj)]
    congr 1
  map_mul' β γ := by
    rw [← awayFrac_mul]
    congr 1
    exact C_mul
  map_zero' := by
    apply val_injective
    rw [val_awayFrac, val_zero, C_0, Localization.mk_zero]
  map_add' β γ := by
    rw [← awayFrac_add]
    congr 1
    exact C_add

lemma awayConst_apply (β : ConeBase x) : awayConst 𝒜 x hj β =
    awayFrac _ (coneHom_C_mem 𝒜 x hj) (C β) (C_mem_grading x β) := rfl

/-- `a / (xⱼ a)` is the inverse of `xⱼ`. -/
lemma awayConst_mul_awayFrac_X : awayConst 𝒜 x hj (algebraMap S _ (x j)) *
    awayFrac _ (coneHom_C_mem 𝒜 x hj) (X 0) (X_mem_grading 0) = 1 := by
  rw [awayConst_apply, ← awayFrac_mul]
  refine Eq.trans (awayFrac_congr _ _ ?_ _ (coneHom_C_mem 𝒜 x hj))
    (awayFrac_self _ (coneHom_C_mem 𝒜 x hj))
  rw [coneHom_apply, coneRingHom_C 𝒜 x hj, pow_one]

lemma isUnit_awayConst : IsUnit (awayConst 𝒜 x hj (algebraMap S _ (x j))) :=
  .of_mul_eq_one _ (awayConst_mul_awayFrac_X 𝒜 x hj)

/-- `s = (s / xⱼᵈ) xⱼᵈ` for `s` of degree `d`. -/
lemma awayConst_algebraMap {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) :
    awayConst 𝒜 x hj (algebraMap S _ s) = Away.map (coneHom 𝒜 x) _
      (awayFrac _ (Polynomial.C_mem_totalGrading hj) (Polynomial.C s)
        (Polynomial.C_mem_totalGrading hs)) * awayConst 𝒜 x hj (algebraMap S _ (x j)) ^ d := by
  have h : Away.map (coneHom 𝒜 x) _ (awayFrac _ (Polynomial.C_mem_totalGrading hj) (Polynomial.C s)
        (Polynomial.C_mem_totalGrading hs)) = awayConst 𝒜 x hj (algebraMap S _ s) *
      awayFrac _ (coneHom_C_mem 𝒜 x hj) (X 0) (X_mem_grading 0) ^ d := by
    have hmem : C (algebraMap S (ConeBase x) s) * X 0 ^ d ∈ grading Two.{u} (ConeBase x) d := by
      rw [← coneRingHom_C 𝒜 x hs]
      exact (coneHom 𝒜 x).map_mem (Polynomial.C_mem_totalGrading hs)
    rw [awayMap_awayFrac, awayConst_apply,
      ← awayFrac_mul_pow _ _ (zero_add d) (C_mem_grading x _) (X_mem_grading 0) hmem]
    exact awayFrac_congr _ _ (coneRingHom_C 𝒜 x hs) _ _
  rw [h, mul_assoc, ← mul_pow, mul_comm (awayFrac _ _ _ _), awayConst_mul_awayFrac_X, one_pow,
    mul_one]

/-- A homomorphism from `C = B[a, b]_(xⱼ a)` is determined by its restriction to `A` and by the
images of `xⱼ` and of the `yᵢ`. -/
lemma away_hom_ext {D : Type*} [CommRing D] {u v :
    Away (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x (Polynomial.C (x j))) →+* D}
    (hA : u.comp (Away.map (coneHom 𝒜 x) _) = v.comp (Away.map (coneHom 𝒜 x) _))
    (hT : u (awayConst 𝒜 x hj (algebraMap S _ (x j))) =
      v (awayConst 𝒜 x hj (algebraMap S _ (x j))))
    (hy : ∀ i, u (awayConst 𝒜 x hj (coneY x i)) = v (awayConst 𝒜 x hj (coneY x i))) : u = v := by
  have hr := coneHom_C_mem 𝒜 x hj
  -- agreement on `B`
  have hB : u.comp (awayConst 𝒜 x hj) = v.comp (awayConst 𝒜 x hj) := by
    refine coneBase_hom_ext (fun s ↦ ?_) hy
    induction s using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | homogeneous s =>
      rw [RingHom.comp_apply, RingHom.comp_apply, awayConst_algebraMap 𝒜 x hj s.2, map_mul, map_mul,
        map_pow, map_pow, hT]
      exact congrArg (· * _) (DFunLike.congr_fun hA _)
  -- agreement on `a / (xⱼ a)` and `b / (xⱼ a)`
  have h0 : u (awayFrac _ hr (X 0) (X_mem_grading 0)) = v (awayFrac _ hr (X 0) (X_mem_grading 0)) := by
    have hu := congrArg u (awayConst_mul_awayFrac_X 𝒜 x hj)
    have hv := congrArg v (awayConst_mul_awayFrac_X 𝒜 x hj)
    rw [map_mul, map_one] at hu hv
    rw [hT] at hu
    exact (IsUnit.of_mul_eq_one _ hv).mul_left_cancel (hu.trans hv.symm)
  have h1 : u (awayFrac _ hr (X 1) (X_mem_grading 1)) = v (awayFrac _ hr (X 1) (X_mem_grading 1)) := by
    have h : awayFrac _ hr (X 1) (X_mem_grading 1) = Away.map (coneHom 𝒜 x) _
        (awayFrac _ (Polynomial.C_mem_totalGrading hj) Polynomial.X Polynomial.X_mem_totalGrading) := by
      rw [awayMap_awayFrac]
      exact awayFrac_congr _ _ (coneRingHom_X 𝒜 x).symm _ _
    rw [h]
    exact DFunLike.congr_fun hA _
  exact line_away_hom_ext hr (DFunLike.congr_fun hB) h0 h1

end Frac

section Field

variable {x} {j : ι} (hx : ∀ i, x i ∈ 𝒜 1) {K : Type u} [Field K]
  (κ : Away (Polynomial.totalGrading 𝒜) (Polynomial.C (x j)) →+* K)

/-- The polynomial `T ∑ κ(xᵢ / xⱼ) yᵢ`. -/
noncomputable def fibrePoly : MvPolynomial (Option ι) K :=
  X none * ∑ i, C (κ (awayFrac _ (Polynomial.C_mem_totalGrading (hx j)) (Polynomial.C (x i))
    (Polynomial.C_mem_totalGrading (hx i)))) * X (some i)

lemma fibrePoly_ne_zero : fibrePoly 𝒜 hx κ ≠ 0 := by
  classical
  intro h
  have := congrArg (MvPolynomial.eval fun o : Option ι ↦ if o = none ∨ o = some j then (1 : K) else 0) h
  rw [fibrePoly, map_mul, map_sum, eval_X, map_zero] at this
  simp only [map_mul, eval_C, eval_X, true_or, ite_true, reduceCtorEq, false_or,
    Option.some.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    awayFrac_self, map_one] at this
  exact one_ne_zero this

/-- The ring `K[T, y₁, …, y_n]` with `T ∑ κ(xᵢ / xⱼ) yᵢ` made invertible. -/
abbrev FibreRing : Type u := Localization.Away (fibrePoly 𝒜 hx κ)

instance : IsDomain (FibreRing 𝒜 hx κ) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (fibrePoly_ne_zero 𝒜 hx κ))

include hx in
/-- For a homomorphism `κ` from `A = S[t]_(xⱼ)` to a field `K`, the ring `K ⊗_A B[a, b]_(xⱼ a)` is a
domain: the fibre over a point of `D₊(xⱼ)` of the line that covers the cone is irreducible. -/
theorem isDomain_tensorProduct_away :
    letI := κ.toAlgebra
    letI := (Away.map (coneHom 𝒜 x) (Polynomial.C (x j))).toAlgebra
    IsDomain (K ⊗[Away (Polynomial.totalGrading 𝒜) (Polynomial.C (x j))]
      Away (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x (Polynomial.C (x j)))) := by
  let _ := κ.toAlgebra
  let A := Away (Polynomial.totalGrading 𝒜) (Polynomial.C (x j))
  let R := Away (grading Two.{u} (ConeBase x)) (coneHom 𝒜 x (Polynomial.C (x j)))
  let φ : A →+* R := Away.map (coneHom 𝒜 x) (Polynomial.C (x j))
  let _ : Algebra A R := φ.toAlgebra
  let P := fibrePoly 𝒜 hx κ
  let D := FibreRing 𝒜 hx κ
  let hr := Polynomial.C_mem_totalGrading (hx j)
  let κD : A →+* D := (algebraMap K D).comp κ
  let T : D := algebraMap (MvPolynomial (Option ι) K) D (X none)
  let Y (i : ι) : D := algebraMap (MvPolynomial (Option ι) K) D (X (some i))
  let q (i : ι) : A := awayFrac _ hr (Polynomial.C (x i)) (Polynomial.C_mem_totalGrading (hx i))
  have hKD (a : K) : algebraMap (MvPolynomial (Option ι) K) D (C a) = algebraMap K D a := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Option ι) K) D, algebraMap_eq]
  have hP : algebraMap (MvPolynomial (Option ι) K) D P = T * ∑ i, κD (q i) * Y i := by
    simp only [P, fibrePoly, map_mul, map_sum, hKD]
    rfl
  have hPu : IsUnit (T * ∑ i, κD (q i) * Y i) := by
    rw [← hP]; exact IsLocalization.Away.algebraMap_isUnit _
  have hT : IsUnit T := isUnit_of_mul_isUnit_left hPu
  let cS : S →+* D := (awayTwist _ hr κD T).comp Polynomial.C
  have hcS {d : ℕ} {s : S} (hs : s ∈ 𝒜 d) : cS s =
      κD (awayFrac _ hr (Polynomial.C s) (Polynomial.C_mem_totalGrading hs)) * T ^ d :=
    awayTwist_apply _ hr κD T (Polynomial.C_mem_totalGrading hs)
  have hsum : ∑ i, cS (x i) * Y i = T * ∑ i, κD (q i) * Y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcS (hx i), pow_one]
    ring
  let c : ConeBase x →+* D := coneBaseLift cS Y (hsum ▸ hPu)
  obtain ⟨hu, hhA⟩ := exists_away_extension 𝒜 x hr κD T hT c 1
    (κD (awayFrac _ hr Polynomial.X Polynomial.X_mem_totalGrading) * T)
    (fun d s hs ↦ by rw [one_pow, mul_one, coneBaseLift_algebraMap, hcS hs]) rfl
  set h : R →+* D := awayLift (𝒜 := grading Two.{u} (ConeBase x)) (lineEval x c 1 _) hu
  have hh (β : ConeBase x) : h (awayConst 𝒜 x (hx j) β) = c β := by
    have := awayLift_awayFrac_mul _ (coneHom_C_mem 𝒜 x (hx j)) (lineEval x c 1 _) hu
      (C_mem_grading x β)
    rw [pow_zero, mul_one] at this
    refine this.trans ?_
    simp [lineEval]
  -- the homomorphism `K ⊗ R → D`
  have hAD (a : A) : algebraMap A D a = κD a := IsScalarTower.algebraMap_apply A K D a
  let hA : R →ₐ[A] D :=
    { h with commutes' := fun a ↦ (DFunLike.congr_fun hhA a).trans (hAD a).symm }
  let H : K ⊗[A] R →ₐ[A] D := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom A K D) hA
  have hHl (a : K) : H (a ⊗ₜ 1) = algebraMap K D a := by
    simp [H]
  have hHr (c : R) : H (1 ⊗ₜ c) = h c := by
    simp only [H, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  -- the homomorphism `D → K ⊗ R`
  let inR : R →+* K ⊗[A] R := (Algebra.TensorProduct.includeRight : R →ₐ[A] K ⊗[A] R).toRingHom
  have hinR (c : R) : inR c = 1 ⊗ₜ c := rfl
  let inK : K →+* K ⊗[A] R := (Algebra.TensorProduct.includeLeft : K →ₐ[K] K ⊗[A] R).toRingHom
  have hinK (a : K) : inK a = a ⊗ₜ 1 := rfl
  have hκφ (a : A) : inK (κ a) = inR (φ a) := by
    rw [hinK, hinR]
    have h₁ : (κ a) ⊗ₜ[A] (1 : R) = (a • (1 : K)) ⊗ₜ 1 := by
      rw [Algebra.smul_def, mul_one]; rfl
    have h₂ : (1 : K) ⊗ₜ[A] (φ a) = 1 ⊗ₜ (a • (1 : R)) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [h₁, h₂, TensorProduct.smul_tmul]
  let t' : R := awayConst 𝒜 x (hx j) (algebraMap S _ (x j))
  let y' (i : ι) : R := awayConst 𝒜 x (hx j) (coneY x i)
  let ev : MvPolynomial (Option ι) K →+* K ⊗[A] R :=
    eval₂Hom inK (fun o ↦ Option.elim o (inR t') (fun i ↦ inR (y' i)))
  have hev : IsUnit (ev P) := by
    have : ev P = inR (awayConst 𝒜 x (hx j)
        (∑ i, algebraMap S (ConeBase x) (x i) * coneY x i)) := by
      simp only [P, fibrePoly, map_mul, map_sum, ev, coe_eval₂Hom, eval₂_X, eval₂_C,
        Option.elim, hκφ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [awayConst_algebraMap 𝒜 x (hx j) (hx i), pow_one, map_mul]
      ring
    rw [this]
    exact ((isUnit_sum x).map _).map _
  let G : D →+* K ⊗[A] R := IsLocalization.Away.lift (S := D) P (g := ev) hev
  have hG (p) : G (algebraMap (MvPolynomial (Option ι) K) D p) = ev p :=
    IsLocalization.Away.lift_eq _ _ _
  have hGK (a : K) : G (algebraMap K D a) = inK a := by
    rw [← hKD, hG]; simp [ev]
  have hGT : G T = inR t' := by
    rw [hG]; simp [ev]
  have hGY (i : ι) : G (Y i) = inR (y' i) := by
    rw [hG]; simp [ev]
  -- they are inverse to each other on `R`
  have hGh : G.comp h = inR := by
    refine away_hom_ext 𝒜 x (hx j) ?_ ?_ ?_
    · rw [RingHom.comp_assoc, hhA]
      ext a
      exact (hGK (κ a)).trans (hκφ a)
    · rw [RingHom.comp_apply, hh, coneBaseLift_algebraMap, hcS (hx j), awayFrac_self, map_one,
        one_mul, pow_one, hGT]
    · intro i
      rw [RingHom.comp_apply, hh, coneBaseLift_coneY, hGY]
  have hGH (z : K ⊗[A] R) : G (H z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul a c =>
      have hac : a ⊗ₜ[A] c = (a ⊗ₜ 1) * (1 ⊗ₜ c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hac, map_mul, map_mul, hHl, hHr, hGK]
      exact congrArg (inK a * ·) (DFunLike.congr_fun hGh c)
  have hinj : Function.Injective H := Function.LeftInverse.injective hGH
  exact hinj.isDomain H.toRingHom

end Field

end SGA.SGA1.ExposeXI.Cone
