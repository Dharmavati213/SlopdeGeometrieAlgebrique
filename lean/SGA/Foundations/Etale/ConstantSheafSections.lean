/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstantFunctions

/-!
# Chosen sections of the constant sheaf

Let `X` be a scheme and `E` a set.

* `Scheme.constSheafSection E W e`: the section of the constant sheaf with value `E` given by `e`, over an étale `W`.
* `Scheme.constSheafValue X E`: with these sections, the constant sheaf has constant value `E`.
* `Scheme.constantSheaf_map_constSheafSection`: the map of constant sheaves given by `α : E ⟶ E'` sends the section `e` to the section `α e`.

`Scheme.nonempty_constantValue` gives the same structure for every sheaf isomorphic to a constant sheaf, but its sections are not explicit; here they are,
so that maps of constant sheaves can be computed.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The section of the constant sheaf given by an element. -/
def constSheafSection (E : Type u) (W : X.Etale) (e : E) : ((constantSheaf X.smallEtaleTopology (Type u)).obj E).obj.obj (op W) :=
  (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj E)).app (op W) e

/-- A map of constant sheaves sends the section `e` to the section `α e`. -/
lemma constantSheaf_map_constSheafSection {E E' : Type u} (α : E ⟶ E') (W : X.Etale) (e : E) :
    ((constantSheaf X.smallEtaleTopology (Type u)).map α).hom.app (op W) (constSheafSection E W e) = constSheafSection E' W (α e) := by
  have h := NatTrans.congr_app (toSheafify_naturality X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).map α)) (op W)
  exact (ConcreteCategory.congr_hom h e).symm

variable (X) (E : Type u) in
/-- The sections of the constant sheaf are the locally constant functions, with the chosen sections `constSheafSection`. -/
def constSheafValue : ConstantValue ((constantSheaf X.smallEtaleTopology (Type u)).obj E) E where
  γ W e := constSheafSection E W e
  map_γ a e := (NatTrans.naturality_apply (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj E)) a.op e).symm
  exists_local W x w := by
    let P : X.Etaleᵒᵖ ⥤ Type u := (Functor.const X.Etaleᵒᵖ).obj E
    have hs : Presheaf.IsLocallySurjective X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) := inferInstance
    obtain ⟨V, a, v, ⟨e, he⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (Presheaf.imageSieve_mem X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) x) w
    exact ⟨V, a, e, ⟨v, hv⟩, he.symm⟩
  γ_injective W w e e' h := by
    let P : X.Etaleᵒᵖ ⥤ Type u := (Functor.const X.Etaleᵒᵖ).obj E
    have hi : Presheaf.IsLocallyInjective X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) := inferInstance
    obtain ⟨V, a, v, hV, -⟩ := (mem_smallEtaleTopology_iff _ _).1 (Presheaf.equalizerSieve_mem X.smallEtaleTopology
      (toSheafify X.smallEtaleTopology P) (X := op W) e e' h) w
    exact hV

lemma constSheafValue_γ (E : Type u) (W : X.Etale) (e : E) : (constSheafValue X E).γ W e = constSheafSection E W e := rfl

end AlgebraicGeometry.Scheme
