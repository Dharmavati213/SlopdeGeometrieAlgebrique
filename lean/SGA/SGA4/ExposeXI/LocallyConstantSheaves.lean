/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves
import SGA.SGA4.ExposeXI.GrauertRemmert

/-!
# SGA 4, Exposé XI, 4.4 (i) for sheaves of sets

Let `X` be locally of finite type over `ℂ`. SGA's proof of 4.4 (i) says: locally constant étale
sheaves with finite values are the sheaves represented by finite étale coverings of `X`; locally
constant sheaves with finite values on `X(ℂ)` are the sheaves of sections of finite coverings of
`X(ℂ)`; and the two kinds of coverings correspond by 4.3 (iii).

* `finiteEtaleEquivLocallyConstant`: finite étale coverings of `X` are the same as locally constant
  étale sheaves of finite sets (any scheme `X`).
* `locallyConstantEquivFiniteCovering`: these sheaves are the same as finite coverings of `X(ℂ)`.

Differences from 4.4 (i): sheaves of sets instead of torsion abelian sheaves; finite coverings of
`X(ℂ)` instead of their sheaves of sections; the equivalence is not shown to be `ε^*`. `X` need not
be smooth, and is in universe `0` in the second statement.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open SGA.SGA1

namespace SGA.SGA4.ExposeXI

section FiniteEtale

variable (X : Scheme.{u})

/-- A finite étale covering of `X`, as an étale `X`-scheme. -/
def finiteEtaleToEtale : ExposeV.FEt X ⥤ X.Etale where
  obj Y :=
    have : Etale Y.hom := Y.prop.2
    Scheme.Etale.mk Y.hom
  map g := MorphismProperty.Over.homMk g.left (MorphismProperty.Over.w g)

/-- Finite étale coverings are a full subcategory of the étale `X`-schemes. -/
def finiteEtaleToEtaleFullyFaithful : (finiteEtaleToEtale X).FullyFaithful where
  preimage g := MorphismProperty.Over.homMk g.left (MorphismProperty.Over.w g)

/-- The locally constant étale sheaves of finite sets on `X`. -/
abbrev LocallyConstantFinite : Type _ :=
  ObjectProperty.FullSubcategory
    (fun F : Sheaf X.smallEtaleTopology (Type u) => IsLocallyConstantFiniteSheaf F)

/-- The sheaf represented by a finite étale covering. -/
noncomputable def finiteEtaleSheafFunctor : ExposeV.FEt X ⥤ LocallyConstantFinite X :=
  ObjectProperty.lift _ (finiteEtaleToEtale X ⋙ etaleYoneda X) fun Y =>
    have : IsFinite ((finiteEtaleToEtale X).obj Y).hom := Y.prop.1
    isLocallyConstantFiniteSheaf_etaleYoneda ((finiteEtaleToEtale X).obj Y)

/-- The functor `Y ↦ Hom(-, Y)`, from finite étale coverings of `X` to locally constant étale
sheaves of finite sets, is an equivalence. (IX.2.2, for finite values.) -/
theorem isEquivalence_finiteEtaleSheafFunctor : (finiteEtaleSheafFunctor X).IsEquivalence := by
  let h := (finiteEtaleToEtaleFullyFaithful X).comp (etaleYonedaFullyFaithful X)
  have := h.full
  have := h.faithful
  have h1 : (finiteEtaleSheafFunctor X).Full :=
    inferInstanceAs (ObjectProperty.lift _ (finiteEtaleToEtale X ⋙ etaleYoneda X) _).Full
  have h2 : (finiteEtaleSheafFunctor X).Faithful :=
    inferInstanceAs (ObjectProperty.lift _ (finiteEtaleToEtale X ⋙ etaleYoneda X) _).Faithful
  have h3 : (finiteEtaleSheafFunctor X).EssSurj := ⟨fun F => by
    obtain ⟨V, hV, ⟨e⟩⟩ := ExposeXIII.exists_etaleYoneda_iso F.property
    let Y : ExposeV.FEt X := MorphismProperty.Over.mk ⊤ V.hom ⟨hV, V.prop⟩
    exact ⟨Y, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  exact { }

/-- Finite étale coverings of `X` are the same as locally constant étale sheaves of finite sets. -/
noncomputable def finiteEtaleEquivLocallyConstant :
    ExposeV.FEt X ≌ LocallyConstantFinite X :=
  have := isEquivalence_finiteEtaleSheafFunctor X
  (finiteEtaleSheafFunctor X).asEquivalence

end FiniteEtale

/-- XI 4.4 (i) for sheaves of sets: for `X` locally of finite type over `ℂ`, locally constant étale
sheaves of finite sets on `X` are the same as finite coverings of `X(ℂ)`. (SGA: `X` is smooth;
torsion abelian sheaves; the functors are `ε_*` and `ε^*`.) -/
noncomputable def locallyConstantEquivFiniteCovering (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    LocallyConstantFinite X ≌ TopCat.FiniteCovering (TopCat.of (ExposeXII.SchemePoints ℂ X)) :=
  have := isEquivalence_schemePointsFunctor X
  (finiteEtaleEquivLocallyConstant X).symm.trans
    (ExposeXII.schemePointsFunctor ℂ X).asEquivalence

end SGA.SGA4.ExposeXI
