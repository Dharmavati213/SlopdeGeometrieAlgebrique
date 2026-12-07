/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SheafCohomologyLeray

/-!
# The free abelian sheaf on a sheaf of sets

* `TopCat.SheafH.freeAb Φ`: the free abelian sheaf on a sheaf of sets `Φ`, with the element `br s` of `freeAb Φ` given by
  a section `s` of `Φ`.
* `TopCat.SheafH.freeAb_hom_ext`, `TopCat.SheafH.exists_freeAb_hom`: a map from `freeAb Φ` to an abelian sheaf `G` is the same
  thing as a map from `Φ` to `G`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace TopCat.SheafH

variable {X : TopCat.{u}} (Φ : CategoryTheory.Sheaf (Opens.grothendieckTopology X) (Type u))

/-- The free abelian sheaf on a sheaf of sets. -/
noncomputable abbrev freeAb : AbSh X :=
  (Sheaf.composeAndSheafify (Opens.grothendieckTopology X) AddCommGrpCat.free.{u}).obj Φ

/-- The free–forgetful adjunction for sheaves. -/
noncomputable abbrev freeAbAdj (X : TopCat.{u}) :=
  Sheaf.adjunction (Opens.grothendieckTopology X) AddCommGrpCat.adj.{u}

/-- The sheaf of sets underlying an abelian sheaf. -/
noncomputable abbrev underlying (G : AbSh X) : CategoryTheory.Sheaf (Opens.grothendieckTopology X) (Type u) :=
  (sheafCompose (Opens.grothendieckTopology X) (CategoryTheory.forget AddCommGrpCat.{u})).obj G

/-- The map from a sheaf of sets to its free abelian sheaf. -/
noncomputable def brHom : Φ ⟶ underlying (freeAb Φ) := (freeAbAdj X).unit.app Φ

variable {Φ} in
/-- The element of the free abelian sheaf given by a section. -/
noncomputable def br {W : Opens X} (s : Φ.obj.obj (op W)) : (freeAb Φ).obj.obj (op W) :=
  (brHom Φ).hom.app (op W) s

variable {Φ}

theorem br_res {W' W : Opens X} (h : W' ≤ W) (s : Φ.obj.obj (op W)) :
    (freeAb Φ).obj.map (homOfLE h).op (br s) = br (Φ.obj.map (homOfLE h).op s) := by
  have h1 : Φ.obj.map (homOfLE h).op ≫ (brHom Φ).hom.app (op W') =
      (brHom Φ).hom.app (op W) ≫ (underlying (freeAb Φ)).obj.map (homOfLE h).op :=
    (brHom Φ).hom.naturality (homOfLE h).op
  have h2 := ConcreteCategory.congr_hom h1 s
  exact h2.symm

theorem homEquiv_app {G : AbSh X} (φ : freeAb Φ ⟶ G) {W : Opens X} (s : Φ.obj.obj (op W)) :
    ((freeAbAdj X).homEquiv Φ G φ).hom.app (op W) s = φ.hom.app (op W) (br s) := by
  have h : (freeAbAdj X).homEquiv Φ G φ = brHom Φ ≫
      (sheafCompose (Opens.grothendieckTopology X) (CategoryTheory.forget AddCommGrpCat.{u})).map φ :=
    (freeAbAdj X).homEquiv_unit (X := Φ) (Y := G) (f := φ)
  rw [h]
  rfl

theorem freeAb_hom_ext {G : AbSh X} (φ φ' : freeAb Φ ⟶ G)
    (h : ∀ (W : Opens X) (s : Φ.obj.obj (op W)), φ.hom.app (op W) (br s) = φ'.hom.app (op W) (br s)) :
    φ = φ' := by
  apply ((freeAbAdj X).homEquiv Φ G).injective
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext W
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  exact (homEquiv_app φ s).trans ((h W.unop s).trans (homEquiv_app φ' s).symm)

theorem exists_freeAb_hom (G : AbSh X) (α : ∀ W : Opens X, Φ.obj.obj (op W) → G.obj.obj (op W))
    (hα : ∀ (W' W : Opens X) (h : W' ≤ W) (s : Φ.obj.obj (op W)),
      G.obj.map (homOfLE h).op (α W s) = α W' (Φ.obj.map (homOfLE h).op s)) :
    ∃ φ : freeAb Φ ⟶ G, ∀ (W : Opens X) (s : Φ.obj.obj (op W)), φ.hom.app (op W) (br s) = α W s := by
  let a : Φ ⟶ (sheafCompose (Opens.grothendieckTopology X) (CategoryTheory.forget AddCommGrpCat.{u})).obj G :=
    ObjectProperty.homMk
      { app := fun W => ↾(α W.unop)
        naturality := fun W W' i => by
          ext s
          exact (hα W'.unop W.unop i.unop.le s).symm }
  refine ⟨((freeAbAdj X).homEquiv Φ G).symm a, fun W s => ?_⟩
  rw [← homEquiv_app, Equiv.apply_symm_apply]
  rfl

theorem br_map {Φ' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) (Type u)} (γ : Φ ⟶ Φ') {W : Opens X}
    (s : Φ.obj.obj (op W)) :
    ((Sheaf.composeAndSheafify (Opens.grothendieckTopology X) AddCommGrpCat.free.{u}).map γ).hom.app (op W) (br s) =
      br (γ.hom.app (op W) s) := by
  have h : γ ≫ brHom Φ' = brHom Φ ≫
      (sheafCompose (Opens.grothendieckTopology X) (CategoryTheory.forget AddCommGrpCat.{u})).map
        ((Sheaf.composeAndSheafify (Opens.grothendieckTopology X) AddCommGrpCat.free.{u}).map γ) :=
    (freeAbAdj X).unit.naturality γ
  have h2 : (γ ≫ brHom Φ').hom.app (op W) s = (brHom Φ ≫
      (sheafCompose (Opens.grothendieckTopology X) (CategoryTheory.forget AddCommGrpCat.{u})).map
        ((Sheaf.composeAndSheafify (Opens.grothendieckTopology X) AddCommGrpCat.free.{u}).map γ)).hom.app
          (op W) s := by rw [h]
  exact h2.symm

end TopCat.SheafH
