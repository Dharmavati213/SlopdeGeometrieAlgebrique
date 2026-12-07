/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import SGA.SGA3.ExposeXXI.Decomposition

/-!
# SGA 3, Exposé XXI, 7.3 and 7.4: Cartan matrices and Dynkin diagrams

* 7.3: `cartan`, `cartan_map`. 7.3.1: `cartan_self`, `cartan_nonpos`, `cartan_eq_zero_iff`, `ell_mul_cartan_symm`, `sum_ell_mul_cartan_pos`,
  `det_cartan_pos`, `reflection_simple`.
* 7.3.2–7.3.4: `exists_equiv_of_cartan_eq`, `equiv_ext`, and the simply connected case `exists_equiv_of_cartan_eq_of_isSimplyConnected`.
* 7.4.2–7.4.5: `IsDynkinIso`, `isDynkinIso_iff`, `exists_equiv_of_isDynkinIso`.

In a Dynkin diagram we keep, for two linked simple roots, the quotient of their lengths. This is the same as keeping `long(α)`, because `long(α)` is
`ℓ(α)` divided by a number that depends only on the connected component of `α`.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Cartan

/-- XXI.7.3: the Cartan matrix `a_{α, β} = (α^*, β)`, for two simple roots. (mathlib's `RootPairing.Base.cartanMatrix` has the two indices exchanged.) -/
def cartan (b : P.Base) : Matrix b.support b.support ℤ := Matrix.of fun i j ↦ P.pairing j.1 i.1

lemma cartan_apply (b : P.Base) (i j : b.support) : cartan b i j = P.pairing j.1 i.1 := rfl

/-- XXI.7.3: the Cartan matrix does not change under an automorphism: `a_{w(α), w(β)} = a_{α, β}`. -/
theorem cartan_map (b : P.Base) (w : P.Aut) (i j : b.support) (hi : w.indexEquiv i.1 ∈ (b.map w).support) (hj : w.indexEquiv j.1 ∈ (b.map w).support) :
    cartan (b.map w) ⟨_, hi⟩ ⟨_, hj⟩ = cartan b i j :=
  w.toHom.pairing

/-- XXI.7.3.1 (i): `a_{α, α} = 2`. -/
theorem cartan_self (b : P.Base) (i : b.support) : cartan b i i = 2 := P.pairing_same i.1

/-- XXI.7.3.1 (v): `s_α(β) = β - a_{α, β} α`. -/
theorem reflection_simple (b : P.Base) (i j : b.support) : P.reflection i.1 (P.root j.1) = P.root j.1 - cartan b i j • P.root i.1 :=
  P.reflection_apply_root i.1 j.1

/-- XXI.7.3.1 (v): `s_α(β^*) = β^* - a_{β, α} α^*`. -/
theorem coreflection_simple (b : P.Base) (i j : b.support) : P.coreflection i.1 (P.coroot j.1) = P.coroot j.1 - cartan b j i • P.coroot i.1 :=
  P.coreflection_apply_coroot i.1 j.1

variable [Finite ι]

/-- XXI.7.3.1 (i): `a_{α, β} ≤ 0` for `α ≠ β`. -/
theorem cartan_nonpos (b : P.Base) {i j : b.support} (hij : i ≠ j) : cartan b i j ≤ 0 :=
  pairing_nonpos_of_simple b j.2 i.2 fun h ↦ hij (Subtype.ext h.symm)

/-- XXI.7.3.1 (ii): `a_{α, β} = 0` implies `a_{β, α} = 0`. -/
theorem cartan_eq_zero_iff (b : P.Base) (i j : b.support) : cartan b i j = 0 ↔ cartan b j i = 0 :=
  not_iff_not.mp ⟨pairing_ne_zero_symm, pairing_ne_zero_symm⟩

variable [Fintype ι]

omit [Finite ι] in
lemma ell_mul_cartan (b : P.Base) (i j : b.support) : P.RootForm (P.root i.1) (P.root i.1) * cartan b i j = 2 * P.RootForm (P.root i.1) (P.root j.1) :=
  ell_mul_toLinearMap i.1 (P.root j.1)

omit [Finite ι] in
/-- XXI.7.3.1 (iii): the matrix `m_α a_{α, β}` is symmetric. Here `m_α = ℓ(α)`; in SGA `m_α = long(α)`. -/
theorem ell_mul_cartan_symm (b : P.Base) (i j : b.support) :
    P.RootForm (P.root i.1) (P.root i.1) * cartan b i j = P.RootForm (P.root j.1) (P.root j.1) * cartan b j i := by
  rw [ell_mul_cartan, ell_mul_cartan, rootForm_comm]

/-- The linear independence of the simple roots, in terms of their values on the coroots, over `ℝ`. -/
lemma linearIndependent_values (b : P.Base) (s : Set ι) (hs : s ⊆ b.support) :
    LinearIndependent ℝ fun (j : s) (i : ι) ↦ ((P.pairing j.1 i : ℤ) : ℝ) := by
  have h : LinearIndependent ℤ fun (j : s) (i : ι) ↦ P.pairing j.1 i := by
    let φ : M →ₗ[ℤ] ι → ℤ := LinearMap.pi fun i ↦ P.coroot' i
    have hl : LinearIndependent ℤ fun j : s ↦ P.root j.1 := b.linearIndepOn_root.mono hs
    refine LinearIndependent.map hl (f := φ) ?_
    rw [disjoint_iff_inf_le]
    rintro x ⟨hx, hx'⟩
    have hx'' : x ∈ P.rootSpan ℤ := Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩) hx
    by_contra hne
    have hpos := rootForm_pos hx'' hne
    rw [P.rootForm_apply_apply] at hpos
    refine hpos.ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
    have : P.coroot' i x = 0 := congrFun (LinearMap.mem_ker.mp hx') i
    rw [this, mul_zero]
  have h' := (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ) (v := fun (j : s) (i : ι) ↦ P.pairing j.1 i)).mpr h
  have e : (fun j : s ↦ algebraMap ℤ ℝ ∘ fun i : ι ↦ P.pairing j.1 i) = fun (j : s) (i : ι) ↦ ((P.pairing j.1 i : ℤ) : ℝ) :=
    funext fun j ↦ funext fun i ↦ eq_intCast (algebraMap ℤ ℝ) _
  rwa [e] at h'

/-- XXI.7.3.1 (iii): the matrix `m_α a_{α, β}`, with `m_α = ℓ(α)`, is positive and nondegenerate, over `ℝ`. -/
theorem posDef_ell_mul_cartan (b : P.Base) (s : Finset ι) (hs : s ⊆ b.support) :
    (Matrix.of fun i j : s ↦ ((P.RootForm (P.root i.1) (P.root i.1) * P.pairing j.1 i.1 : ℤ) : ℝ)).PosDef := by
  let A : Matrix ι s ℝ := Matrix.of fun i j ↦ ((P.pairing j.1 i : ℤ) : ℝ)
  have hA : Function.Injective A.mulVec := by
    have := linearIndependent_values b (s : Set ι) hs
    exact Matrix.mulVec_injective_iff.mpr this
  have h := (Matrix.PosDef.conjTranspose_mul_self A hA).smul (two_pos (α := ℝ))
  convert h using 1
  ext i j
  have e : P.RootForm (P.root i.1) (P.root i.1) * P.pairing j.1 i.1 = 2 * P.RootForm (P.root i.1) (P.root j.1) := ell_mul_toLinearMap i.1 (P.root j.1)
  rw [Matrix.of_apply, e, P.rootForm_apply_apply, Matrix.smul_apply, Matrix.mul_apply]
  push_cast
  rw [smul_eq_mul]
  congr 1

/-- XXI.7.3.1 (iv): the diagonal minors of the Cartan matrix are positive. The determinant is the one of the matrix `(a_{α, β})` for `α`, `β` in a set `Δ'` of
simple roots. -/
theorem det_cartan_pos [DecidableEq ι] (b : P.Base) (s : Finset ι) (hs : s ⊆ b.support) : 0 < (Matrix.of fun i j : s ↦ P.pairing j.1 i.1).det := by
  have h := (posDef_ell_mul_cartan b s hs).det_pos
  have e : (Matrix.of fun i j : s ↦ ((P.RootForm (P.root i.1) (P.root i.1) * P.pairing j.1 i.1 : ℤ) : ℝ)) =
      (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i j : s ↦ P.RootForm (P.root i.1) (P.root i.1) * P.pairing j.1 i.1) := rfl
  rw [e, ← RingHom.map_det, eq_intCast] at h
  have h' : 0 < (Matrix.of fun i j : s ↦ P.RootForm (P.root i.1) (P.root i.1) * P.pairing j.1 i.1).det := by exact_mod_cast h
  have e' := Matrix.det_mul_column (fun i : s ↦ P.RootForm (P.root i.1) (P.root i.1)) (Matrix.of fun i j : s ↦ P.pairing j.1 i.1)
  rw [show (Matrix.of fun i j : s ↦ P.RootForm (P.root i.1) (P.root i.1) * P.pairing j.1 i.1) =
    Matrix.of fun i j : s ↦ P.RootForm (P.root i.1) (P.root i.1) * (Matrix.of fun i j : s ↦ P.pairing j.1 i.1) i j from rfl, e'] at h'
  exact (pos_iff_pos_of_mul_pos h').mp (Finset.prod_pos fun i _ ↦ ell_root_pos P i.1)

end Cartan

section Uniqueness

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootDatum ι₂ M₂ N₂} [Finite ι] [Finite ι₂] [P.IsReduced] [Q.IsReduced]

omit [Finite ι₂] [Q.IsReduced] in
/-- A linear map which maps the simple roots to simple roots, with the same Cartan matrix, maps roots to roots, and is compatible with the reflections. -/
lemma exists_root_of_cartan_eq (b : P.Base) (b' : Q.Base) (u : b.support ≃ b'.support) (hu : ∀ i j, cartan b' (u i) (u j) = cartan b i j)
    (hP : IsAdjoint P) (f : M →ₗ[ℤ] M₂) (hf : ∀ i : b.support, f (P.root i.1) = Q.root (u i).1) (i : ι) :
    ∃ j, f (P.root i) = Q.root j ∧ ∀ x, f (P.reflection i x) = Q.reflection j (f x) := by
  have hsimple (i : b.support) (x : M) : f (P.reflection i.1 x) = Q.reflection (u i).1 (f x) := by
    have hx : x ∈ Submodule.span ℤ (P.root '' b.support) := by
      rw [b.span_int_root_support]
      have h : P.rootSpan ℤ = ⊤ := hP
      rw [show Submodule.span ℤ (range P.root) = P.rootSpan ℤ from rfl, h]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [reflection_simple b i ⟨j, hj⟩, map_sub, map_smul, hf i, hf ⟨j, hj⟩, reflection_simple b' (u i) (u ⟨j, hj⟩), hu]
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, map_smul, map_smul, hx]
  refine b.induction_reflect i (p := fun i ↦ ∃ j, f (P.root i) = Q.root j ∧ ∀ x, f (P.reflection i x) = Q.reflection j (f x)) ?_
    (fun i hi ↦ ⟨(u ⟨i, hi⟩).1, hf ⟨i, hi⟩, hsimple ⟨i, hi⟩⟩) ?_
  · rintro i ⟨j, h₁, h₂⟩
    refine ⟨Q.reflectionPerm j j, by rw [root_neg, root_neg, map_neg, h₁], fun x ↦ ?_⟩
    have hPn : P.reflection (P.reflectionPerm i i) x = P.reflection i x := by
      rw [P.reflection_reflectionPerm, LinearEquiv.mul_apply, LinearEquiv.mul_apply, P.reflection_same]
    have hQn : Q.reflection (Q.reflectionPerm j j) (f x) = Q.reflection j (f x) := by
      rw [Q.reflection_reflectionPerm, LinearEquiv.mul_apply, LinearEquiv.mul_apply, Q.reflection_same]
    rw [hPn, hQn, h₂]
  · rintro i k ⟨j, h₁, h₂⟩ hk
    refine ⟨Q.reflectionPerm (u ⟨k, hk⟩).1 j, ?_, fun x ↦ ?_⟩
    · rw [P.root_reflectionPerm, Q.root_reflectionPerm, hsimple ⟨k, hk⟩, h₁]
    · rw [P.reflection_reflectionPerm, Q.reflection_reflectionPerm, LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        LinearEquiv.mul_apply, hsimple ⟨k, hk⟩, h₂, hsimple ⟨k, hk⟩]

omit [Finite ι] [Finite ι₂] [P.IsReduced] [Q.IsReduced] in
/-- XXI.7.3.2, uniqueness: two isomorphisms from an adjoint root datum which agree on a system of simple roots are equal. -/
theorem equiv_ext (b : P.Base) (hP : IsAdjoint P) {φ ψ : RootPairing.Equiv P Q} (h : ∀ i ∈ b.support, φ.indexEquiv i = ψ.indexEquiv i) :
    φ.weightMap = ψ.weightMap ∧ φ.coweightMap = ψ.coweightMap ∧ φ.indexEquiv = ψ.indexEquiv := by
  have h₁ : φ.weightMap = ψ.weightMap := by
    refine LinearMap.ext fun x ↦ ?_
    have hx : x ∈ Submodule.span ℤ (P.root '' b.support) := by
      rw [b.span_int_root_support]
      have h : P.rootSpan ℤ = ⊤ := hP
      rw [show Submodule.span ℤ (range P.root) = P.rootSpan ℤ from rfl, h]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply, h j hj]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  refine ⟨h₁, LinearMap.ext fun n ↦ eq_of_toLinearMap_eq (P := P) fun x ↦ ?_, Equiv.ext fun i ↦ Q.root.injective ?_⟩
  · rw [← hom_transpose, ← hom_transpose, h₁]
  · rw [← RootPairing.Hom.root_weightMap_apply, ← RootPairing.Hom.root_weightMap_apply, h₁]

/-- XXI.7.3.2, adjoint case: a bijection of systems of simple roots of two reduced adjoint root data which preserves the Cartan matrices comes from an
isomorphism. It is unique by `equiv_ext`. -/
theorem exists_equiv_of_cartan_eq (b : P.Base) (b' : Q.Base) (u : b.support ≃ b'.support) (hu : ∀ i j, cartan b' (u i) (u j) = cartan b i j)
    (hP : IsAdjoint P) (hQ : IsAdjoint Q) : ∃ φ : RootPairing.Equiv P Q, ∀ i : b.support, φ.indexEquiv i.1 = (u i).1 := by
  let eP : P.rootSpan ℤ ≃ₗ[ℤ] M := LinearEquiv.ofTop _ hP
  let eQ : Q.rootSpan ℤ ≃ₗ[ℤ] M₂ := LinearEquiv.ofTop _ hQ
  let f : M ≃ₗ[ℤ] M₂ := eP.symm.trans ((b.toWeightBasisInt.equiv b'.toWeightBasisInt u).trans eQ)
  have hf (i : b.support) : f (P.root i.1) = Q.root (u i).1 := by
    have e₁ : eP.symm (P.root i.1) = b.toWeightBasisInt i := by
      rw [LinearEquiv.symm_apply_eq]
      exact (RootPairing.Base.coe_toWeightBasisInt_apply b i).symm
    change eQ (b.toWeightBasisInt.equiv b'.toWeightBasisInt u (eP.symm (P.root i.1))) = _
    rw [e₁, Module.Basis.equiv_apply]
    exact RootPairing.Base.coe_toWeightBasisInt_apply b' (u i)
  have hf' (i : b'.support) : f.symm (Q.root i.1) = P.root (u.symm i).1 := by
    rw [LinearEquiv.symm_apply_eq, hf, Equiv.apply_symm_apply]
  have key := exists_root_of_cartan_eq b b' u hu hP f.toLinearMap hf
  have key' := exists_root_of_cartan_eq b' b u.symm (fun i j ↦ by rw [← hu, Equiv.apply_symm_apply, Equiv.apply_symm_apply]) hQ f.symm.toLinearMap hf'
  choose e he he' using key
  choose e' hee _ using key'
  let E : ι ≃ ι₂ :=
    { toFun := e
      invFun := e'
      left_inv := fun i ↦ P.root.injective (by
        rw [← hee, ← he]
        exact f.symm_apply_apply _)
      right_inv := fun j ↦ Q.root.injective (by
        rw [← he, ← hee]
        exact f.apply_symm_apply _) }
  -- the map of the coroots
  let g : N₂ ≃ₗ[ℤ] M' := Q.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm)
  have hg (x : M) (n : N₂) : Q.toLinearMap (f x) n = P.toLinearMap x (g n) := by
    have : P.flip.toPerfPair (g n) = f.dualMap (Q.flip.toPerfPair n) := by
      change P.flip.toPerfPair (P.flip.toPerfPair.symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    exact (LinearMap.congr_fun this x).symm
  have hcoroot (i : ι) : g (Q.coroot (E i)) = P.coroot i := by
    refine eq_of_toLinearMap_eq (P := P) fun x ↦ ?_
    rw [← hg]
    -- compare the reflections
    have h := he' i x
    change f (P.reflection i x) = Q.reflection (e i) (f x) at h
    rw [P.reflection_apply, Q.reflection_apply, map_sub, map_smul, sub_right_inj, show f (P.root i) = Q.root (e i) from he i, ← sub_eq_zero,
      ← sub_smul] at h
    exact (sub_eq_zero.mp (eq_zero_of_zsmul_root _ h)).symm
  refine ⟨{ weightMap := f.toLinearMap, coweightMap := g.toLinearMap, indexEquiv := E,
            weight_coweight_transpose := LinearMap.ext fun n ↦ LinearMap.ext fun x ↦ hg x n,
            root_weightMap := funext he,
            coroot_coweightMap := funext fun j ↦ ?_,
            bijective_weightMap := f.bijective, bijective_coweightMap := g.bijective }, fun i ↦ Q.root.injective ?_⟩
  · obtain ⟨i, rfl⟩ := E.surjective j
    change g (Q.coroot (E i)) = P.coroot (E.symm (E i))
    rw [hcoroot, Equiv.symm_apply_apply]
  · change Q.root (e i.1) = _
    rw [← he]
    exact hf i

/-- XXI.7.3.2, simply connected case, for the dual root data. An isomorphism of the dual root data is the transpose of an isomorphism. -/
theorem exists_equiv_of_cartan_eq_of_isSimplyConnected [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Free ℤ M₂] [Module.Free ℤ N₂] (b : P.Base) (b' : Q.Base) (u : b.support ≃ b'.support)
    (hu : ∀ i j, cartan b' (u i) (u j) = cartan b i j) (hP : IsSimplyConnected P) (hQ : IsSimplyConnected Q) :
    ∃ φ : RootPairing.Equiv P.flip Q.flip, ∀ i : b.support, φ.indexEquiv i.1 = (u i).1 :=
  have := isReduced_flip (P := P)
  have := isReduced_flip (P := Q)
  exists_equiv_of_cartan_eq (P := P.flip) (Q := Q.flip) b.flip b'.flip u (fun i j ↦ hu j i) hP hQ

end Uniqueness

section Dynkin

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [AddCommGroup N₂] {Q : RootDatum ι₂ M₂ N₂} [Fintype ι] [Fintype ι₂]

/-- XXI.7.4.1, 7.4.2: an isomorphism of Dynkin diagrams: a bijection of the simple roots such that two simple roots are linked (not orthogonal) if and only
if their images are linked, and the lengths of two linked roots have the same quotient as the lengths of their images. -/
structure IsDynkinIso (b : P.Base) (b' : Q.Base) (u : b.support ≃ b'.support) : Prop where
  linked (i j : b.support) : P.pairing i.1 j.1 = 0 ↔ Q.pairing (u i).1 (u j).1 = 0
  length (i j : b.support) (h : P.pairing i.1 j.1 ≠ 0) :
    P.RootForm (P.root i.1) (P.root i.1) * Q.RootForm (Q.root (u j).1) (Q.root (u j).1) =
      P.RootForm (P.root j.1) (P.root j.1) * Q.RootForm (Q.root (u i).1) (Q.root (u i).1)

/-- XXI.7.4.3: Dynkin diagrams and Cartan matrices determine each other: a bijection of the simple roots preserves the Dynkin diagrams if and only if it
preserves the Cartan matrices. The root data are reduced; SGA assumes this in 7.4.4 and 7.4.5. -/
theorem isDynkinIso_iff [P.IsReduced] [Q.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Free ℤ M₂] [Module.Free ℤ N₂] (b : P.Base) (b' : Q.Base)
    (u : b.support ≃ b'.support) : IsDynkinIso b b' u ↔ ∀ i j, cartan b' (u i) (u j) = cartan b i j := by
  constructor
  · intro h i j
    rw [cartan_apply, cartan_apply]
    by_cases hij : i = j
    · rw [hij, P.pairing_same, Q.pairing_same]
    by_cases h0 : P.pairing j.1 i.1 = 0
    · rw [h0, (h.linked j i).mp h0]
    have hQ0 : Q.pairing (u j).1 (u i).1 ≠ 0 := fun h' ↦ h0 ((h.linked j i).mpr h')
    have hlP : LinearIndependent ℤ ![P.root j.1, P.root i.1] := b.linearIndependent_pair_of_ne (Ne.symm hij)
    have hlQ : LinearIndependent ℤ ![Q.root (u j).1, Q.root (u i).1] :=
      b'.linearIndependent_pair_of_ne fun h' ↦ hij (u.injective h').symm
    obtain ⟨p1, p3⟩ := pairing_mul_pairing_mem' (P := P) j.1 i.1 hlP h0
    obtain ⟨q1, q3⟩ := pairing_mul_pairing_mem' (P := Q) (u j).1 (u i).1 hlQ hQ0
    have pn := cartan_nonpos b hij
    have pn' := cartan_nonpos b (Ne.symm hij)
    have qn := cartan_nonpos b' fun h' ↦ hij (u.injective h')
    have qn' := cartan_nonpos b' fun h' ↦ hij (u.injective h').symm
    have eP := ell_mul_pairing (P := P) j.1 i.1
    have eQ := ell_mul_pairing (P := Q) (u j).1 (u i).1
    have hl := h.length j i h0
    have x0 := ell_root_pos P j.1
    have y0 := ell_root_pos P i.1
    have x0' := ell_root_pos Q (u j).1
    have y0' := ell_root_pos Q (u i).1
    rw [cartan_apply] at pn pn' qn qn'
    generalize P.RootForm (P.root j.1) (P.root j.1) = x at *
    generalize P.RootForm (P.root i.1) (P.root i.1) = y at *
    generalize Q.RootForm (Q.root (u j).1) (Q.root (u j).1) = x' at *
    generalize Q.RootForm (Q.root (u i).1) (Q.root (u i).1) = y' at *
    generalize P.pairing j.1 i.1 = m at *
    generalize P.pairing i.1 j.1 = n at *
    generalize Q.pairing (u j).1 (u i).1 = m' at *
    generalize Q.pairing (u i).1 (u j).1 = n' at *
    -- the quotients `m / n` and `m' / n'` are equal
    have hratio : m * n' = m' * n := by
      refine mul_left_cancel₀ (mul_pos y0 y0').ne' ?_
      linear_combination -(y' * n') * eP + n * n' * hl + y * n * eQ
    have hm : -3 ≤ m ∧ m < 0 ∧ -3 ≤ n ∧ n < 0 := by
      have h1 := Int.le_of_dvd (by omega) ((neg_dvd).mpr (Dvd.intro n rfl : m ∣ m * n))
      have h2 := Int.le_of_dvd (by omega) ((neg_dvd).mpr (Dvd.intro_left m rfl : n ∣ m * n))
      refine ⟨by omega, lt_of_le_of_ne pn fun h ↦ ?_, by omega, lt_of_le_of_ne pn' fun h ↦ ?_⟩
      · rw [h, zero_mul] at p1; omega
      · rw [h, mul_zero] at p1; omega
    have hm' : -3 ≤ m' ∧ m' < 0 ∧ -3 ≤ n' ∧ n' < 0 := by
      have h1 := Int.le_of_dvd (by omega) ((neg_dvd).mpr (Dvd.intro n' rfl : m' ∣ m' * n'))
      have h2 := Int.le_of_dvd (by omega) ((neg_dvd).mpr (Dvd.intro_left m' rfl : n' ∣ m' * n'))
      refine ⟨by omega, lt_of_le_of_ne qn fun h ↦ ?_, by omega, lt_of_le_of_ne qn' fun h ↦ ?_⟩
      · rw [h, zero_mul] at q1; omega
      · rw [h, mul_zero] at q1; omega
    clear eP eQ hl h pn pn' qn qn' x0 y0 x0' y0'
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hm
    obtain ⟨c₁, c₂, c₃, c₄⟩ := hm'
    interval_cases m <;> interval_cases n <;> interval_cases m' <;> interval_cases n' <;> omega
  · intro h
    have hp (i j : b.support) : Q.pairing (u i).1 (u j).1 = P.pairing i.1 j.1 := h j i
    refine ⟨fun i j ↦ by rw [hp], fun i j h0 ↦ ?_⟩
    have eP := ell_mul_pairing (P := P) i.1 j.1
    have eQ := ell_mul_pairing (P := Q) (u i).1 (u j).1
    rw [hp, hp] at eQ
    refine mul_right_cancel₀ (mul_ne_zero h0 (pairing_ne_zero_symm h0) : P.pairing i.1 j.1 * P.pairing j.1 i.1 ≠ 0) ?_
    linear_combination Q.RootForm (Q.root (u j).1) (Q.root (u j).1) * P.pairing i.1 j.1 * eP -
      P.RootForm (P.root j.1) (P.root j.1) * P.pairing i.1 j.1 * eQ

/-- XXI.7.4.4, 7.4.5: an isomorphism of the Dynkin diagrams of two reduced adjoint root data comes from an isomorphism of the root data; it is unique by
`equiv_ext`. For `P = Q` this is the description of `E_Δ(R)`. -/
theorem exists_equiv_of_isDynkinIso [P.IsReduced] [Q.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Free ℤ M₂] [Module.Free ℤ N₂] (b : P.Base)
    (b' : Q.Base) (u : b.support ≃ b'.support) (hu : IsDynkinIso b b' u) (hP : IsAdjoint P) (hQ : IsAdjoint Q) :
    ∃ φ : RootPairing.Equiv P Q, ∀ i : b.support, φ.indexEquiv i.1 = (u i).1 :=
  exists_equiv_of_cartan_eq b b' u ((isDynkinIso_iff b b' u).mp hu) hP hQ

end Dynkin

end SGA.SGA3.ExposeXXI
