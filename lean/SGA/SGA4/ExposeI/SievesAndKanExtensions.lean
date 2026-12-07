/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Sites.Sieves.Basic
import Mathlib.CategoryTheory.Subfunctor.Subobject
import SGA.SGA4.ExposeI.Presheaves

/-!
# SGA 4, Exposé I, 4.2 and 5.6: sieves, and fully faithful functors

* 4.2: the sieves on `X` are the subobjects of the presheaf of `X` (`sieveOrderIsoSubobject`).
* 5.6: for a functor `u` between small categories, these are equivalent: `u` is fully faithful;
  `u_!` is; `id → u^* u_!` is an isomorphism; `u_*` is fully faithful; `u^* u_* → id` is an
  isomorphism (`fullyFaithful_tfae`).
-/

universe v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section Sieves

variable {C : Type u} [Category.{v} C] (X : C)

/-- A sieve on `X` is the same as a subfunctor of the presheaf of `X`. -/
def sieveOrderIsoSubfunctor : Sieve X ≃o Subfunctor (yoneda.obj X) where
  toFun S := { obj := fun _ => {f | S f}
               map := fun g _ hf => S.downward_closed hf g.unop }
  invFun G := { arrows := fun Y f => f ∈ G.obj (op Y)
                downward_closed := fun hf g => G.map g.op hf }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h Y _ hf => h (op Y) hf, fun h _ f hf => h f hf⟩

/-- I.4.2: the sieves on `X`, with inclusion, are the subobjects of the presheaf of `X`. -/
noncomputable def sieveOrderIsoSubobject : Sieve X ≃o Subobject (yoneda.obj X) :=
  (sieveOrderIsoSubfunctor X).trans (Subfunctor.orderIsoSubobject _)

end Sieves

section KanExtension

variable {C : Type v} [SmallCategory C] {D : Type v} [SmallCategory D] (f : C ⥤ D)

/-- I.5.1: the functors `u_!`, `u^*` and `u_*` on presheaves of sets, each left adjoint to the
next. -/
noncomputable def kanTriple : Adjunction.Triple
    (f.op.lan : (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v))
    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type v)).obj f.op) f.op.ran where
  adj₁ := f.op.lanAdjunction (Type v)
  adj₂ := f.op.ranAdjunction (Type v)

/-- If `u_!` is fully faithful, so is `u`: on representable presheaves, `u_!` is `u`. -/
theorem fullyFaithful_of_lan
    (h : Nonempty (f.op.lan : (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v)).FullyFaithful) :
    Nonempty f.FullyFaithful := by
  obtain ⟨h⟩ := h
  have e : f ⋙ uliftYoneda.{v} ≅ uliftYoneda.{v} ⋙
      (f.op.lan : (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v)) :=
    Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{v, v, v} f
  have h1 : (f ⋙ uliftYoneda.{v}).FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful uliftYoneda.{v}).comp h).ofIso e.symm
  exact ⟨.ofCompFaithful h1⟩

/-- I.5.6: for a functor `u` between small categories, these are equivalent: `u` is fully faithful;
`u_!` is fully faithful; `id → u^* u_!` is an isomorphism; `u_*` is fully faithful; `u^* u_* → id`
is an isomorphism. (SGA: the target need not be small.) -/
theorem fullyFaithful_tfae : List.TFAE [Nonempty f.FullyFaithful,
    Nonempty (f.op.lan : (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v)).FullyFaithful,
    IsIso (f.op.lanAdjunction (Type v)).unit,
    Nonempty (f.op.ran : (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v)).FullyFaithful,
    IsIso (f.op.ranAdjunction (Type v)).counit] := by
  tfae_have 1 → 3 := fun ⟨h⟩ => by
    have := h.full
    have := h.faithful
    exact isIso_lanAdjunction_unit f
  tfae_have 3 → 2 := fun h => ⟨(f.op.lanAdjunction (Type v)).fullyFaithfulLOfIsIsoUnit⟩
  tfae_have 2 → 1 := fullyFaithful_of_lan f
  tfae_have 3 ↔ 5 := (kanTriple f).isIso_unit_iff_isIso_counit
  tfae_have 2 ↔ 4 := ⟨fun ⟨h⟩ => ⟨(kanTriple f).fullyFaithfulEquiv h⟩,
    fun ⟨h⟩ => ⟨(kanTriple f).fullyFaithfulEquiv.symm h⟩⟩
  tfae_finish

end KanExtension

end SGA.SGA4.ExposeI
