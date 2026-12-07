/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# SGA 4, Exposé V, 0.2: injective objects and adjoint functors

Let `u : A → B` be left adjoint to `v : B → A`, between abelian categories. A left adjoint keeps
cokernels. So `u` is exact if and only if it keeps monomorphisms. (The proofs use only that `B` is
abelian.)

* `preservesMonomorphisms_iff_injective`: 0.2 (1), with SGA's weak condition on `B`.
* `enoughInjectives_of_faithful`: 0.2 (2).
-/

universe v v' u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)

include adj

/-- V.0.2 (1), (ii) ⇒ (i): suppose that every nonzero object of `B` has a nonzero arrow to an
injective object. If `v` keeps injective objects, then `u` keeps monomorphisms. -/
theorem preservesMonomorphisms_of_injective
    (hB : ∀ K : B, ¬ IsZero K → ∃ (I : B) (a : K ⟶ I), Injective I ∧ a ≠ 0)
    (h : ∀ I : B, Injective I → Injective (G.obj I)) : F.PreservesMonomorphisms where
  preserves {X Y} m _ := by
    -- an arrow from `u(X)` to an injective object extends to `u(Y)`
    have key {I : B} (hI : Injective I) (a : F.obj X ⟶ I) : ∃ b : F.obj Y ⟶ I, F.map m ≫ b = a := by
      have := h I hI
      refine ⟨(adj.homEquiv Y I).symm (Injective.factorThru (adj.homEquiv X I a) m), ?_⟩
      rw [← adj.homEquiv_naturality_left_symm, Injective.comp_factorThru, Equiv.symm_apply_apply]
    by_contra hm
    have hK : ¬ IsZero (kernel (F.map m)) := fun hz =>
      hm (Preadditive.mono_of_kernel_zero (hz.eq_of_src _ _))
    obtain ⟨I, a, hI, ha⟩ := hB _ hK
    obtain ⟨b, hb⟩ := key hI (Injective.factorThru a (kernel.ι (F.map m)))
    refine ha ?_
    rw [← Injective.comp_factorThru a (kernel.ι (F.map m)), ← hb, kernel.condition_assoc, zero_comp]

/-- V.0.2 (1): suppose that every nonzero object of `B` has a nonzero arrow to an injective object.
Then `u` keeps monomorphisms (that is, `u` is exact) if and only if `v` keeps injective objects. The
direction "only if" needs no condition on `B`. -/
theorem preservesMonomorphisms_iff_injective
    (hB : ∀ K : B, ¬ IsZero K → ∃ (I : B) (a : K ⟶ I), Injective I ∧ a ≠ 0) :
    F.PreservesMonomorphisms ↔ ∀ I : B, Injective I → Injective (G.obj I) :=
  ⟨fun _ I _ => Injective.injective_of_adjoint adj I, preservesMonomorphisms_of_injective adj hB⟩

omit [Abelian B] in
/-- V.0.2 (2): if `B` has enough injective objects, and `u` is exact and faithful, then `A` has
enough injective objects. -/
theorem enoughInjectives_of_faithful [EnoughInjectives B] [F.PreservesMonomorphisms] [F.Faithful] :
    EnoughInjectives A :=
  EnoughInjectives.of_adjunction adj

end SGA.SGA4.ExposeV
