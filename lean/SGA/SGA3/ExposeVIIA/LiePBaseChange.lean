/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import SGA.Foundations.LieAlgebra.RestrictedEnveloping

/-!
# SGA 3, Exposé VII_A, 5.3.3 bis and 5.3.4: base change of Lie `p`-algebras

Let `R → A` be a homomorphism of commutative rings of characteristic `p`, and `L` a Lie `p`-algebra over `R`.

* `pStructureOfSurjective`: the quotient of a Lie `p`-algebra by an ideal that is stable under the symbolic `p`-th power is a Lie `p`-algebra.
* `existsUnique_baseChange` (5.3.3 bis): `A ⊗ L` has exactly one symbolic `p`-th power with `(a ⊗ x)^(p) = a^p ⊗ x^(p)`. No condition on the module `L`.
* `existsUnique_extend` and `isHom_extend_iff` (5.3.3 bis): `A ⊗ -` is left adjoint to the restriction of scalars.
* `envelopingBaseChange` (5.3.4): `U_p(A ⊗ L) = A ⊗ U_p(L)`.

SGA's sheaves (the end of 5.3.4) are not here.
-/

open TensorProduct LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SGA.SGA3.ExposeVIIA

section Quotient

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] {L L' : Type*} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

omit [CharP R p] in
lemma nestedBracket_zero_right {L : Type*} [LieRing L] (x : L) (n r : ℕ) : nestedBracket x 0 n r = 0 := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => rw [nestedBracket, zero_lie]
    | succ r => rw [nestedBracket, ih, lie_zero, zero_lie, add_zero]

/-- The sum in the second Jacobson formula is zero if one of the elements is zero. -/
lemma jacobsonSum_zero_right (x : L) : jacobsonSum R p x 0 = 0 := by
  rw [jacobsonSum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [nestedBracket_zero_right, smul_zero]

/-- The sum in the second Jacobson formula is zero if the two elements commute. -/
lemma jacobsonSum_of_lie_eq_zero [Fact p.Prime] {u v : L} (huv : ⁅u, v⁆ = 0) : jacobsonSum R p u v = 0 := by
  have hn (n r : ℕ) : nestedBracket u v (n + 1) r = 0 := by
    induction n generalizing r with
    | zero =>
      rcases r with _ | _ | r
      · rw [nestedBracket, nestedBracket, lie_self]
      · rw [nestedBracket, nestedBracket, nestedBracket, huv, lie_zero, add_zero]
      · rw [nestedBracket, nestedBracket, nestedBracket, lie_zero, lie_zero, add_zero]
    | succ n ih =>
      cases r with
      | zero => rw [nestedBracket, ih, lie_zero]
      | succ r => rw [nestedBracket, ih, ih, lie_zero, lie_zero, add_zero]
  rw [jacobsonSum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  obtain ⟨n, hn'⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  rw [hn', hn, smul_zero]

omit [CharP R p] in
lemma map_ad_pow(f : L →ₗ⁅R⁆ L') (x y : L) (n : ℕ) : f (((ad R L x) ^ n) y) = ((ad R L' (f x)) ^ n) (f y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, ad_apply, ad_apply, f.map_lie]

/-- Let `f` be a surjective homomorphism from a Lie `p`-algebra to a Lie algebra, and let the kernel be stable under the symbolic `p`-th power. Then the
symbolic `p`-th power passes to the quotient. -/
lemma exists_pStructure_of_surjective (P : PStructure R p L) (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 → f (P.pow x) = 0) : ∃ Q : PStructure R p L', ∀ x, Q.pow (f x) = f (P.pow x) := by
  have key (x y : L) (hxy : f x = f y) : f (P.pow x) = f (P.pow y) := by
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have e : x = y + (x - y) := by abel
    rw [e, P.pow_add, map_sub, map_add, h _ h0, PStructure.map_jacobsonSum, h0, jacobsonSum_zero_right, add_zero, sub_zero]
  let s := Function.surjInv hf
  have hs (x : L) : f (P.pow (s (f x))) = f (P.pow x) := key _ _ (Function.surjInv_eq hf _)
  refine ⟨{ pow := fun x ↦ f (P.pow (s x)), pow_smul := fun c x ↦ ?_, ad_pow := fun x ↦ ?_, pow_add := fun x y ↦ ?_ }, hs⟩
  · obtain ⟨x, rfl⟩ := hf x
    rw [← map_smul, hs, hs, P.pow_smul, map_smul]
  · obtain ⟨x, rfl⟩ := hf x
    ext y
    obtain ⟨y, rfl⟩ := hf y
    rw [hs, ← map_ad_pow, ← P.ad_pow, ad_apply, ad_apply, f.map_lie]
  · obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_add, hs, hs, hs, P.pow_add, map_sub, map_add, PStructure.map_jacobsonSum]

/-- VII_A 5.3.3 bis, in the proof: the quotient of a Lie `p`-algebra by an ideal that is stable under the symbolic `p`-th power. -/
noncomputable def pStructureOfSurjective (P : PStructure R p L) (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 → f (P.pow x) = 0) : PStructure R p L' := (exists_pStructure_of_surjective P f hf h).choose

lemma pStructureOfSurjective_pow (P : PStructure R p L) (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f)
    (h : ∀ x, f x = 0 → f (P.pow x) = 0) (x : L) : (pStructureOfSurjective P f hf h).pow (f x) = f (P.pow x) :=
  (exists_pStructure_of_surjective P f hf h).choose_spec x

lemma pStructure_ext {P Q : PStructure R p L} (h : ∀ x, P.pow x = Q.pow x) : P = Q := by
  obtain ⟨f, _, _, _⟩ := P
  obtain ⟨g, _, _, _⟩ := Q
  obtain rfl : f = g := funext h
  rfl

end Quotient

section Free

variable {K : Type*} [CommRing K] {p : ℕ} [CharP K p] [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] [Algebra K A]
variable {L : Type*} [LieRing L] [LieAlgebra K L]

omit [Fact p.Prime] in
lemma charInv_algebraMap (r : ℕ) : charInv A p r = algebraMap K A (charInv K p r) := by
  have : (algebraMap K A).comp (ZMod.castHom (dvd_refl p) K) = ZMod.castHom (dvd_refl p) A := RingHom.ext_zmod _ _
  rw [charInv, charInv, ← this]
  rfl

omit [Fact p.Prime] in
/-- The sum in the second Jacobson formula and base change. -/
lemma jacobsonSum_tmul (x y : L) : jacobsonSum A p ((1 : A) ⊗ₜ[K] x) (1 ⊗ₜ[K] y) = (1 : A) ⊗ₜ[K] jacobsonSum K p x y := by
  let f : L →+ A ⊗[K] L :=
    { toFun := fun x ↦ 1 ⊗ₜ x
      map_zero' := tmul_zero _ _
      map_add' := fun a b ↦ tmul_add _ _ _ }
  have hf (a b : L) : f ⁅a, b⁆ = ⁅f a, f b⁆ := by
    change (1 : A) ⊗ₜ[K] ⁅a, b⁆ = ⁅(1 : A) ⊗ₜ[K] a, (1 : A) ⊗ₜ[K] b⁆
    rw [ExtendScalars.bracket_tmul, mul_one]
  change _ = f _
  rw [jacobsonSum, jacobsonSum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change _ • nestedBracket (f x) (f y) _ _ = _
  rw [← map_nestedBracket f hf, charInv_algebraMap (K := K) A]
  change _ • ((1 : A) ⊗ₜ[K] _) = (1 : A) ⊗ₜ[K] (_ • _)
  rw [tmul_smul, algebraMap_smul]

/-- VII_A 5.3.3 bis, for a Lie `p`-algebra with a basis. -/
lemma exists_baseChange_of_basis {I : Type*} (b : Module.Basis I K L) (P : PStructure K p L) :
    ∃ Q : PStructure A p (A ⊗[K] L), ∀ (a : A) (x : L), Q.pow (a ⊗ₜ x) = (a ^ p) ⊗ₜ P.pow x := by
  have had (x : L) : ad A (A ⊗[K] L) (1 ⊗ₜ P.pow x) = (ad A (A ⊗[K] L) (1 ⊗ₜ x)) ^ p := by
    have e (z : L) : ad A (A ⊗[K] L) (1 ⊗ₜ z) = (ad K L z).baseChange A := LieModule.toEnd_baseChange K A L L z
    rw [e, e, P.ad_pow, LinearMap.baseChange_pow]
  obtain ⟨Q, hQ⟩ := PStructure.exists_ofBasis (p := p) (b.baseChange A) (fun i ↦ (1 : A) ⊗ₜ P.pow (b i)) fun i ↦ by
    rw [had, Module.Basis.baseChange_apply]
  simp only [Module.Basis.baseChange_apply] at hQ
  have h1 (x : L) : Q.pow ((1 : A) ⊗ₜ x) = (1 : A) ⊗ₜ P.pow x := by
    have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hQ i
    | zero =>
      have e (M : Type _) [LieRing M] [LieAlgebra A M] (S : PStructure A p M) : S.pow 0 = 0 := by
        have := S.pow_smul 0 0
        rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
      have e' : P.pow 0 = 0 := by
        have := P.pow_smul 0 0
        rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
      rw [tmul_zero, e, e', tmul_zero]
    | add x y _ _ hx hy => rw [tmul_add, Q.pow_add, hx, hy, P.pow_add, jacobsonSum_tmul, tmul_sub, tmul_add]
    | smul c x _ hx =>
      have e (d : K) (z : L) : (1 : A) ⊗ₜ[K] (d • z) = algebraMap K A d • ((1 : A) ⊗ₜ[K] z) := by
        rw [tmul_smul, smul_tmul', smul_tmul', Algebra.smul_def, smul_eq_mul]
      rw [e, Q.pow_smul, hx, P.pow_smul, e, map_pow]
  refine ⟨Q, fun a x ↦ ?_⟩
  have e (d : A) (z : L) : d ⊗ₜ[K] z = d • ((1 : A) ⊗ₜ[K] z) := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [e, Q.pow_smul, h1, ← e]

end Free

section General

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] [Algebra R A]
variable {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)

include P in
/-- VII_A 5.3.3 bis, existence: `A ⊗ L` has a symbolic `p`-th power with `(a ⊗ x)^(p) = a^p ⊗ x^(p)`. -/
theorem exists_baseChange : ∃ Q : PStructure A p (A ⊗[R] L), ∀ (a : A) (x : L), Q.pow (a ⊗ₜ x) = (a ^ p) ⊗ₜ P.pow x := by
  -- everything is an algebra over the prime field
  let K := ZMod p
  let : Algebra K R := ZMod.algebra R p
  let : Algebra K A := ZMod.algebra A p
  have : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
  let : Module K L := Module.compHom L (algebraMap K R)
  have htower (c : K) (x : L) : c • x = algebraMap K R c • x := rfl
  have : IsScalarTower K R L := ⟨fun c r x ↦ by rw [htower, Algebra.smul_def, mul_smul]⟩
  let : LieAlgebra K L := { lie_smul := fun c x y ↦ by rw [htower, htower, lie_smul] }
  have hpow (x y : L) (n : ℕ) : ((ad K L x) ^ n) y = ((ad R L x) ^ n) y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, ad_apply, ad_apply]
  let P₀ : PStructure K p L :=
    { pow := P.pow
      pow_smul := fun c x ↦ by rw [htower, P.pow_smul, htower, map_pow]
      ad_pow := fun x ↦ LinearMap.ext fun y ↦ by rw [hpow, ← P.ad_pow, ad_apply, ad_apply]
      pow_add := fun x y ↦ by
        rw [P.pow_add, jacobsonSum, jacobsonSum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [charInv_algebraMap (K := K) R, htower] }
  obtain ⟨Q, hQ⟩ := exists_baseChange_of_basis A (Module.Basis.ofVectorSpace K L) P₀
  -- the map to the tensor product over `R`
  let f : A ⊗[K] L →ₗ⁅A⁆ A ⊗[R] L :=
    { TensorProduct.mapOfCompatibleSMul R K A A L with
      map_lie' := fun {x y} ↦ by
        change TensorProduct.mapOfCompatibleSMul R K A A L _ =
          ⁅TensorProduct.mapOfCompatibleSMul R K A A L x, TensorProduct.mapOfCompatibleSMul R K A A L y⁆
        induction x with
        | zero => rw [zero_lie, map_zero, zero_lie]
        | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
        | tmul a x =>
          induction y with
          | zero => rw [lie_zero, map_zero, lie_zero]
          | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
          | tmul b y => rfl }
  have hf (a : A) (x : L) : f (a ⊗ₜ x) = a ⊗ₜ x := rfl
  have hsurj : Function.Surjective f := TensorProduct.mapOfCompatibleSMul_surjective R K A A L
  have hzero (z : A ⊗[K] L) (hz : f z = 0) : f (Q.pow z) = 0 := by
    have hz' : z ∈ (TensorProduct.mapOfCompatibleSMul R K R A L).ker := hz
    rw [TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at hz'
    have h0 : Q.pow 0 = 0 := by
      have := Q.pow_smul 0 0
      rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
    suffices hs : f z = 0 ∧ f (Q.pow z) = 0 from hs.2
    clear hz
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, a, x, rfl⟩ := hz
      have e : ⁅(r • a) ⊗ₜ[K] x, -(a ⊗ₜ[K] (r • x))⁆ = 0 := by
        rw [lie_neg, ExtendScalars.bracket_tmul, lie_smul, lie_self, smul_zero, tmul_zero, neg_zero]
      have hneg (w : A ⊗[K] L) : Q.pow (-w) = (-1 : A) ^ p • Q.pow w := by rw [← Q.pow_smul, neg_one_smul]
      have hodd : (-1 : A) ^ p = -1 := neg_one_pow_char A p
      constructor
      · rw [map_sub, hf, hf, smul_tmul, sub_self]
      · rw [sub_eq_add_neg, Q.pow_add, jacobsonSum_of_lie_eq_zero e, sub_zero, map_add, hneg, hQ, hQ, hodd, neg_one_smul, map_neg, hf, hf]
        change _ ⊗ₜ[R] P.pow x + -(_ ⊗ₜ[R] P.pow (r • x)) = 0
        rw [P.pow_smul, smul_pow, smul_tmul, add_neg_cancel]
    | zero => exact ⟨map_zero f, by rw [h0, map_zero]⟩
    | add z w _ _ hz hw =>
      refine ⟨by rw [map_add, hz.1, hw.1, add_zero], ?_⟩
      rw [Q.pow_add, map_sub, map_add, hz.2, hw.2, PStructure.map_jacobsonSum, hw.1, jacobsonSum_zero_right, add_zero, sub_zero]
    | smul r z _ hz =>
      have e : r • z = algebraMap R A r • z := by rw [algebraMap_smul]
      refine ⟨by rw [e, map_smul, hz.1, smul_zero], ?_⟩
      rw [e, Q.pow_smul, map_smul, hz.2, smul_zero]
  refine ⟨pStructureOfSurjective Q f hsurj hzero, fun a x ↦ ?_⟩
  rw [← hf, pStructureOfSurjective_pow, hQ, hf]

/-- VII_A 5.3.3 bis: `A ⊗ L` has exactly one symbolic `p`-th power with `(a ⊗ x)^(p) = a^p ⊗ x^(p)`. As in SGA: no condition on the module `L`. -/
theorem existsUnique_baseChange :
    ∃! Q : PStructure A p (A ⊗[R] L), ∀ (a : A) (x : L), Q.pow (a ⊗ₜ x) = (a ^ p) ⊗ₜ P.pow x := by
  obtain ⟨Q, hQ⟩ := exists_baseChange A P
  refine ⟨Q, hQ, fun Q' hQ' ↦ pStructure_ext fun z ↦ ?_⟩
  have h0 (S : PStructure A p (A ⊗[R] L)) : S.pow 0 = 0 := by
    have := S.pow_smul 0 0
    rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
  induction z with
  | zero => rw [h0, h0]
  | tmul a x => rw [hQ, hQ']
  | add z w hz hw => rw [Q.pow_add, Q'.pow_add, hz, hw]

/-- VII_A 5.3.3 bis: the symbolic `p`-th power on `A ⊗ L`. -/
noncomputable def baseChangePStructure : PStructure A p (A ⊗[R] L) := (exists_baseChange A P).choose

lemma baseChangePStructure_tmul (a : A) (x : L) : (baseChangePStructure A P).pow (a ⊗ₜ x) = (a ^ p) ⊗ₜ P.pow x :=
  (exists_baseChange A P).choose_spec a x

end General

section Adjunction

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [Algebra R A]
variable {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)
variable {M : Type*} [LieRing M] [LieAlgebra R M] [LieAlgebra A M] [IsScalarTower R A M]

/-- A homomorphism from `L` to a Lie algebra `M` over `A`, extended to `A ⊗ L`. -/
noncomputable def extendLieHom (φ : L →ₗ⁅R⁆ M) : A ⊗[R] L →ₗ⁅A⁆ M :=
  { TensorProduct.AlgebraTensorModule.lift ((LinearMap.lsmul A M).flip.restrictScalars R ∘ₗ (φ : L →ₗ[R] M)).flip with
    map_lie' := fun {x y} ↦ by
      set ψ : A ⊗[R] L →ₗ[A] M :=
        TensorProduct.AlgebraTensorModule.lift ((LinearMap.lsmul A M).flip.restrictScalars R ∘ₗ (φ : L →ₗ[R] M)).flip with hψ
      have ht (a : A) (x : L) : ψ (a ⊗ₜ x) = a • φ x := rfl
      change ψ _ = ⁅ψ x, ψ y⁆
      induction x with
      | zero => rw [zero_lie, map_zero, zero_lie]
      | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
      | tmul a x =>
        induction y with
        | zero => rw [lie_zero, map_zero, lie_zero]
        | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
        | tmul b y => rw [ExtendScalars.bracket_tmul, ht, ht, ht, φ.map_lie, smul_lie, lie_smul, mul_smul] }

lemma extendLieHom_tmul (φ : L →ₗ⁅R⁆ M) (a : A) (x : L) : extendLieHom φ (a ⊗ₜ x) = a • φ x := rfl

/-- VII_A 5.3.3 bis: the homomorphism `A ⊗ L → M` is determined by its restriction to `L`. -/
theorem existsUnique_extend (φ : L →ₗ⁅R⁆ M) : ∃! ψ : A ⊗[R] L →ₗ⁅A⁆ M, ∀ x, ψ (1 ⊗ₜ x) = φ x := by
  refine ⟨extendLieHom φ, fun x ↦ by rw [extendLieHom_tmul, one_smul], fun ψ hψ ↦ LieHom.ext fun z ↦ ?_⟩
  induction z with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw]
  | tmul a x =>
    have e : a ⊗ₜ[R] x = a • ((1 : A) ⊗ₜ[R] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, hψ, map_smul, extendLieHom_tmul, one_smul]

/-- VII_A 5.3.3 bis: `A ⊗ -` is left adjoint to the restriction of scalars. A homomorphism `L → M` respects the symbolic `p`-th powers iff the corresponding
homomorphism `A ⊗ L → M` does. (Together with `existsUnique_extend`.) -/
theorem isHom_extend_iff (P' : PStructure A p M) (φ : L →ₗ⁅R⁆ M) :
    (baseChangePStructure A P).IsHom P' (extendLieHom φ) ↔ ∀ x, φ (P.pow x) = P'.pow (φ x) := by
  constructor
  · intro h x
    have := h (1 ⊗ₜ x)
    rwa [baseChangePStructure_tmul, one_pow, extendLieHom_tmul, extendLieHom_tmul, one_smul, one_smul] at this
  · intro h z
    have h0 : (baseChangePStructure A P).pow 0 = 0 := by
      have := (baseChangePStructure A P).pow_smul 0 0
      rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
    have h1 : P'.pow 0 = 0 := by
      have := P'.pow_smul 0 0
      rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at this
    induction z with
    | zero => rw [h0, map_zero, h1]
    | tmul a x => rw [baseChangePStructure_tmul, extendLieHom_tmul, extendLieHom_tmul, h, P'.pow_smul]
    | add z w hz hw => rw [PStructure.pow_add, map_sub, map_add, hz, hw, PStructure.map_jacobsonSum, map_add, P'.pow_add]

end Adjunction

section Enveloping

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime] (A : Type*) [CommRing A] [CharP A p] [Algebra R A]
variable {L : Type*} [LieRing L] [LieAlgebra R L] (P : PStructure R p L)

/-- VII_A 5.3.3 bis with 5.3: a homomorphism of Lie `p`-algebras from `L` to an associative `A`-algebra extends to `U_p(A ⊗ L)`. -/
lemma exists_enveloping_lift {B : Type*} [Ring B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] (φ : L →ₗ[R] B)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (hp : ∀ x, φ (P.pow x) = φ x ^ p) :
    ∃ g : (baseChangePStructure A P).RestrictedEnvelopingAlgebra →ₐ[A] B, ∀ a x, g ((baseChangePStructure A P).j (a ⊗ₜ x)) = a • φ x := by
  let φ' : L →ₗ⁅R⁆ B := { φ with map_lie' := fun {x y} ↦ (hφ x y).trans (LieRing.of_associative_ring_bracket _ _).symm }
  have h := (isHom_extend_iff P (.ofAssociative A p B) φ').mpr hp
  exact ⟨(baseChangePStructure A P).lift (extendLieHom φ') h, fun a x ↦ (baseChangePStructure A P).lift_j (extendLieHom φ') h (a ⊗ₜ x)⟩

lemma exists_envelopingBaseChangeHom :
    ∃ g : (baseChangePStructure A P).RestrictedEnvelopingAlgebra →ₐ[A] A ⊗[R] P.RestrictedEnvelopingAlgebra,
      ∀ a x, g ((baseChangePStructure A P).j (a ⊗ₜ x)) = a ⊗ₜ P.j x := by
  obtain ⟨g, hg⟩ := exists_enveloping_lift A P (B := A ⊗[R] P.RestrictedEnvelopingAlgebra)
    ((Algebra.TensorProduct.includeRight : P.RestrictedEnvelopingAlgebra →ₐ[R] A ⊗[R] P.RestrictedEnvelopingAlgebra).toLinearMap ∘ₗ (P.j : L →ₗ[R] _))
    (fun x y ↦ by
      change (1 : A) ⊗ₜ[R] P.j ⁅x, y⁆ = (1 ⊗ₜ P.j x) * (1 ⊗ₜ P.j y) - (1 ⊗ₜ P.j y) * (1 ⊗ₜ P.j x)
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, tmul_sub])
    fun x ↦ by
      change (1 : A) ⊗ₜ[R] P.j (P.pow x) = ((1 : A) ⊗ₜ P.j x) ^ p
      rw [P.j_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  refine ⟨g, fun a x ↦ (hg a x).trans ?_⟩
  change a • ((1 : A) ⊗ₜ[R] P.j x) = _
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- VII_A 5.3.4: the homomorphism `U_p(A ⊗ L) → A ⊗ U_p(L)`. -/
noncomputable def envelopingBaseChangeHom :
    (baseChangePStructure A P).RestrictedEnvelopingAlgebra →ₐ[A] A ⊗[R] P.RestrictedEnvelopingAlgebra :=
  (exists_envelopingBaseChangeHom A P).choose

lemma envelopingBaseChangeHom_j (a : A) (x : L) : envelopingBaseChangeHom A P ((baseChangePStructure A P).j (a ⊗ₜ x)) = a ⊗ₜ P.j x :=
  (exists_envelopingBaseChangeHom A P).choose_spec a x

/-- VII_A 5.3.4: the homomorphism `U_p(A ⊗ L) → A ⊗ U_p(L)` is bijective. -/
theorem bijective_envelopingBaseChangeHom : Function.Bijective (envelopingBaseChangeHom A P) := by
  set Q := baseChangePStructure A P with hQ
  let : Algebra R Q.RestrictedEnvelopingAlgebra := Algebra.compHom _ (algebraMap R A)
  have : IsScalarTower R A Q.RestrictedEnvelopingAlgebra := IsScalarTower.of_algebraMap_eq' rfl
  let φ : L →ₗ⁅R⁆ Q.RestrictedEnvelopingAlgebra :=
    { toFun := fun x ↦ Q.j (1 ⊗ₜ x)
      map_add' := fun x y ↦ by rw [tmul_add, map_add]
      map_smul' := fun c x ↦ by
        rw [tmul_smul, RingHom.id_apply, ← algebraMap_smul A c ((1 : A) ⊗ₜ[R] x), map_smul, algebraMap_smul]
      map_lie' := fun {x y} ↦ by
        rw [← LieHom.map_lie, ExtendScalars.bracket_tmul, mul_one] }
  let g₀ : P.RestrictedEnvelopingAlgebra →ₐ[R] Q.RestrictedEnvelopingAlgebra := P.lift φ fun x ↦ by
    change Q.j (1 ⊗ₜ P.pow x) = Q.j (1 ⊗ₜ x) ^ p
    rw [← Q.j_pow, hQ, baseChangePStructure_tmul, one_pow]
  let g : A ⊗[R] P.RestrictedEnvelopingAlgebra →ₐ[A] Q.RestrictedEnvelopingAlgebra :=
    Algebra.TensorProduct.lift (Algebra.ofId A _) g₀ fun a u ↦ Algebra.commutes a _
  have hg (a : A) (x : L) : g (a ⊗ₜ P.j x) = Q.j (a ⊗ₜ x) := by
    change algebraMap A _ a * g₀ (P.j x) = _
    rw [P.lift_j, ← Algebra.smul_def]
    change a • Q.j (1 ⊗ₜ x) = _
    rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
  have h₁ : g.comp (envelopingBaseChangeHom A P) = AlgHom.id A _ := by
    refine Q.hom_ext fun z ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    induction z with
    | zero => rw [map_zero, map_zero, map_zero]
    | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]
    | tmul a x => rw [envelopingBaseChangeHom_j, hg]
  have h₂ : (envelopingBaseChangeHom A P).comp g = AlgHom.id A _ := by
    refine Algebra.TensorProduct.ext (by ext) ?_
    refine P.hom_ext fun x ↦ ?_
    change envelopingBaseChangeHom A P (g (1 ⊗ₜ P.j x)) = 1 ⊗ₜ P.j x
    rw [hg, envelopingBaseChangeHom_j]
  exact ⟨Function.LeftInverse.injective (g := g) fun u ↦ DFunLike.congr_fun h₁ u,
    Function.RightInverse.surjective (g := g) fun u ↦ DFunLike.congr_fun h₂ u⟩

/-- VII_A 5.3.4: `U_p(A ⊗ L) = A ⊗ U_p(L)`. -/
noncomputable def envelopingBaseChange : (baseChangePStructure A P).RestrictedEnvelopingAlgebra ≃ₐ[A] A ⊗[R] P.RestrictedEnvelopingAlgebra :=
  AlgEquiv.ofBijective (envelopingBaseChangeHom A P) (bijective_envelopingBaseChangeHom A P)

end Enveloping

end SGA.SGA3.ExposeVIIA
