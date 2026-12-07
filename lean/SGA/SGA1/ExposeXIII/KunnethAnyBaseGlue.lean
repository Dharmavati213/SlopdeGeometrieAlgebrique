/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KunnethAnyBase

/-!
# SGA 1, Exposé XIII, 4.6 in characteristic `0`: two lemmas on maps of coverings

* `isIso_of_isIso_pullback_point`: a map of coverings is an isomorphism if it is so after a change of base.
* `exists_component`: a geometric point of a covering lies on a connected component.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt finiteEtaleHom)

namespace KunnethAnyBase

/-- A map of coverings of a connected scheme is an isomorphism if it is so after a change of base by a scheme with a geometric point. -/
lemma isIso_of_isIso_pullback_point {T T' : Scheme.{u}} [ConnectedSpace T] (j : T' ⟶ T) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ T')
    {P Q : FEt T} (φ : P ⟶ Q) (h : IsIso ((ExposeV.FEt.pullback j).map φ)) : IsIso φ := by
  have := ExposeV.galoisCategory_of_fiberFunctor (ExposeV.FEt.fiber Ω (t ≫ j))
  let F := ExposeV.FEt.fiber Ω (t ≫ j)
  have h₁ : IsIso ((ExposeV.FEt.pullback j ⋙ ExposeV.FEt.fiber Ω t).map φ) := by
    rw [Functor.comp_map]
    infer_instance
  have h₂ : IsIso (F.map φ) := (NatIso.isIso_map_iff (ExposeV.FEt.pullbackFiberIso Ω j t) φ).1 h₁
  exact isIso_of_reflects_iso φ F

/-- A geometric point of a covering lies on a connected component. -/
lemma exists_component {Y : Scheme.{u}} [ConnectedSpace Y] (H : FEt Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ H.left)
    (s : Spec (.of Ω) ⟶ Y) (hs : x ≫ H.hom = s) :
    ∃ (Y' : FEt Y) (i : Y' ⟶ H) (x' : Spec (.of Ω) ⟶ Y'.left), PreGaloisCategory.IsConnected Y' ∧ x' ≫ i.left = x := by
  have := ExposeV.galoisCategory_of_fiberFunctor (ExposeV.FEt.fiber Ω s)
  let a : Over.mk s ⟶ Over.mk H.hom := Over.homMk x hs
  obtain ⟨y, hy⟩ : ∃ y : (ExposeV.FEt.fiber Ω s).obj H, ExposeV.FEt.fiberPoint Ω y = x :=
    ⟨((ExposeV.FEt.fiberInclIso Ω s).app H).toEquiv.symm a, ExposeV.pointOfIso_toEquiv_symm (ExposeV.FEt.fiberInclIso Ω s) a⟩
  obtain ⟨Y', i, y', hy', hconn, -⟩ := PreGaloisCategory.fiber_in_connected_component (ExposeV.FEt.fiber Ω s) H y
  refine ⟨Y', i, ExposeV.FEt.fiberPoint Ω y', hconn, ?_⟩
  rw [← ExposeV.FEt.fiberPoint_map, hy', hy]

end KunnethAnyBase

end SGA.SGA1.ExposeXIII
