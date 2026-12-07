/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.SimpleRoots

/-!
# SGA 3, Exposé XXI, 1.2.11 and 3.4.1: root data with fewer roots

* 1.2.11: `subDatum`, a set of roots which is stable under its own reflections is a root datum.
* 3.4.1: a closed symmetric set of roots is a root datum (`stable_of_isClosedSet`), and the positive roots in it are a system of positive roots
  (`isPositiveSystem_preimage`).
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (P : RootDatum ι M M')

/-- A set of roots is stable if it contains `s_α(β)` for all `α`, `β` in it. -/
def IsStable (s : Set ι) : Prop := ∀ i ∈ s, ∀ j ∈ s, P.reflectionPerm i j ∈ s

variable {P}

/-- XXI.1.2.11, "sufficient": a stable set of roots, with its coroots, is a root datum in the same groups. -/
def subDatum (s : Set ι) (hs : IsStable P s) : RootDatum s M M' where
  toLinearMap := P.toLinearMap
  isPerfPair_toLinearMap := P.isPerfPair_toLinearMap
  root := (Function.Embedding.subtype _).trans P.root
  coroot := (Function.Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i.1
  reflectionPerm i :=
    { toFun := fun j ↦ ⟨P.reflectionPerm i.1 j.1, hs i.1 i.2 j.1 j.2⟩
      invFun := fun j ↦ ⟨P.reflectionPerm i.1 j.1, hs i.1 i.2 j.1 j.2⟩
      left_inv := fun j ↦ Subtype.ext (P.root.injective (by
        rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same]))
      right_inv := fun j ↦ Subtype.ext (P.root.injective (by
        rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_same])) }
  reflectionPerm_root i j := P.reflectionPerm_root i.1 j.1
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i.1 j.1

lemma subDatum_root (s : Set ι) (hs : IsStable P s) (i : s) : (subDatum s hs).root i = P.root i.1 := rfl

/-- The reflections of `subDatum` are the reflections of the original root datum (part of XXI.3.4.1 (iii)). -/
lemma subDatum_reflection (s : Set ι) (hs : IsStable P s) (i : s) (x : M) :
    (subDatum s hs).reflection i x = P.reflection i.1 x := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply]
  rfl

/-- XXI.1.2.11, "necessary": if the roots of a set, with the same coroots, form a root datum with the same pairing, the set is stable. -/
theorem isStable_of_rootDatum (s : Set ι) (Q : RootDatum s M M') (hroot : ∀ i, Q.root i = P.root i.1)
    (hrefl : ∀ i x, Q.reflection i x = P.reflection i.1 x) : IsStable P s := by
  intro i hi j hj
  have h : P.root (P.reflectionPerm i j) = P.root (Q.reflectionPerm ⟨i, hi⟩ ⟨j, hj⟩).1 := by
    rw [P.root_reflectionPerm, ← hroot, Q.root_reflectionPerm, hrefl, hroot]
  rw [P.root.injective h]
  exact (Q.reflectionPerm ⟨i, hi⟩ ⟨j, hj⟩).2

/-- XXI.3.3.10.1: a set of roots is symmetric if it contains `-α` for all `α` in it. -/
def IsSymmetricSet (P : RootDatum ι M M') (s : Set ι) : Prop := ∀ i ∈ s, P.reflectionPerm i i ∈ s

/-- XXI.3.4.1 (i): a closed symmetric set of roots is stable, so it is a root datum (`subDatum`). -/
theorem stable_of_isClosedSet [Finite ι] {s : Set ι} (hs : IsClosedSet P s) (hs' : IsSymmetricSet P s) : IsStable P s := by
  intro i hi j hj
  refine mem_of_mem_closure hs ?_
  have h₁ : P.root j ∈ AddSubmonoid.closure (P.root '' s) := AddSubmonoid.subset_closure ⟨j, hj, rfl⟩
  have h₂ : P.root i ∈ AddSubmonoid.closure (P.root '' s) := AddSubmonoid.subset_closure ⟨i, hi, rfl⟩
  have h₃ : -P.root i ∈ AddSubmonoid.closure (P.root '' s) := by
    rw [← root_neg]
    exact AddSubmonoid.subset_closure ⟨_, hs' i hi, rfl⟩
  rw [P.root_reflectionPerm, P.reflection_apply_root, sub_eq_add_neg]
  refine add_mem h₁ ?_
  rcases Int.eq_nat_or_neg (P.pairing j i) with ⟨n, hn | hn⟩
  · rw [hn, natCast_zsmul, ← smul_neg]
    exact AddSubmonoid.nsmul_mem _ h₃ n
  · rw [hn, neg_smul, neg_neg, natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ h₂ n

/-- XXI.3.4.1 (ii): the positive roots which are in a stable set are a system of positive roots of the smaller root datum. SGA assumes that the set is
closed and symmetric, which is not needed here. -/
theorem isPositiveSystem_preimage {s t : Set ι} (hs : IsStable P s) (ht : IsPositiveSystem P t) :
    IsPositiveSystem (subDatum s hs) (Subtype.val ⁻¹' t) where
  notMem_neg hi := ht.notMem_neg hi
  mem_or_neg_mem i := ht.mem_or_neg_mem i.1
  isClosedSet _ _ _ hi hj hk := ht.isClosedSet hi hj hk

end SGA.SGA3.ExposeXXI
