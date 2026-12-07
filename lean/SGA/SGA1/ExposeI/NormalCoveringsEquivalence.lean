/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import SGA.SGA1.ExposeI.NormalCoveringsScheme

/-!
# SGA 1, Exposé I, I.10.3 as an equivalence of categories

Let `Y` be a normal integral scheme with function field `K`. I.10.3: the functor `X ↦ R(X)` is an
equivalence from the category of connected étale coverings of `Y` to the (opposite of the)
category of extensions of `K` unramified over `Y`, and the inverse functor is the normalization.
The file `NormalCoveringsScheme` proves this on objects and on morphisms; here it is packaged.

* `ConnectedEtaleCovering Y`: the connected étale coverings of `Y`, a full subcategory of
  `Over Y`.
* `UnramifiedExtension Y`: the finite extensions of `K` (fields) which are unramified over `Y`
  (`IsUnramifiedOverScheme`), a full subcategory of the category of commutative `K`-algebras.
  Such an extension is separable (`isSeparable_of_isUnramifiedOverScheme`).
* `functionFieldFunctor Y : (ConnectedEtaleCovering Y)ᵒᵖ ⥤ UnramifiedExtension Y`, `X ↦ K(X)`, is
  an equivalence (`connectedEtaleCoveringEquivalence`), and the normalization of `Y` in `L` is
  sent to `L` (`nonempty_functionFieldFunctor_obj_normalization_iso`), so that the inverse is the
  normalization functor.

There is no noetherian hypothesis. Non-connected coverings (finite products of fields) are not
treated here.
-/

universe u

namespace SGA.SGA1.ExposeI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

section FunctionFieldMap

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- The map on function fields only depends on the morphism. -/
lemma functionFieldMap_congr {f f' : X ⟶ Y} [IsDominant f] [IsDominant f'] (h : f = f') :
    functionFieldMap f = functionFieldMap f' := by
  subst h
  rfl

/-- The map on function fields induced by the identity is the identity. -/
lemma functionFieldMap_id : functionFieldMap (𝟙 X) = 𝟙 X.functionField :=
  ((eq_functionFieldMap_iff (𝟙 X) _).mpr
    (by rw [Spec.map_id, Category.id_comp, Category.comp_id])).symm

end FunctionFieldMap

variable (Y : Scheme.{u})

/-- I.10.3: the property of being a connected étale covering of `Y`. -/
def connectedEtaleCoverings : ObjectProperty (Over Y) :=
  fun X ↦ IsFinite X.hom ∧ Etale X.hom ∧ ConnectedSpace X.left

/-- I.10.3: the category of connected étale coverings of `Y`. -/
abbrev ConnectedEtaleCovering : Type (u + 1) := (connectedEtaleCoverings Y).FullSubcategory

/-- I.10.3: the property, for an algebra `L` over the function field `K` of the integral scheme
`Y`, of being a finite extension of `K` (a field) unramified over `Y`. SGA also asks that `L` be
separable over `K`, which follows (`isSeparable_of_isUnramifiedOverScheme`). -/
def unramifiedExtensions [IsIntegral Y] : ObjectProperty (CommAlgCat.{u} Y.functionField) :=
  fun L ↦ IsField L ∧ Module.Finite Y.functionField L ∧ IsUnramifiedOverScheme Y L

/-- I.10.3: the category of finite extensions of the function field of `Y` unramified over
`Y`. -/
abbrev UnramifiedExtension [IsIntegral Y] : Type (u + 1) :=
  (unramifiedExtensions Y).FullSubcategory

namespace ConnectedEtaleCovering

variable {Y}

instance (X : ConnectedEtaleCovering Y) : IsFinite X.obj.hom := X.property.1

instance (X : ConnectedEtaleCovering Y) : Etale X.obj.hom := X.property.2.1

instance (X : ConnectedEtaleCovering Y) : ConnectedSpace X.obj.left := X.property.2.2

variable [IsIntegral Y] [IsNormal Y]

instance (X : ConnectedEtaleCovering Y) : IsIntegral X.obj.left :=
  isIntegral_of_isFinite_of_etale_of_connectedSpace X.obj.hom

instance (X : ConnectedEtaleCovering Y) : IsDominant X.obj.hom := isDominant_of_etale X.obj.hom

/-- A morphism of connected étale coverings of a normal integral scheme is dominant. -/
lemma isDominant_hom_left {X X' : ConnectedEtaleCovering Y} (h : X ⟶ X') :
    IsDominant h.hom.left :=
  isDominant_of_comp_eq_of_etale X.obj.hom X'.obj.hom h.hom.left (Over.w h.hom)

end ConnectedEtaleCovering

variable [IsIntegral Y] [IsNormal Y]

open ConnectedEtaleCovering in
/-- I.10.3: the functor `X ↦ R(X)` from the connected étale coverings of the normal integral
scheme `Y` to the algebras over its function field. -/
noncomputable def functionFieldAlgebraFunctor :
    (ConnectedEtaleCovering Y)ᵒᵖ ⥤ CommAlgCat.{u} Y.functionField where
  obj X := @CommAlgCat.of Y.functionField _ X.unop.obj.left.functionField _
    (functionFieldAlgebra X.unop.obj.hom)
  map {X X'} h :=
    letI := functionFieldAlgebra X.unop.obj.hom
    letI := functionFieldAlgebra X'.unop.obj.hom
    haveI := isDominant_hom_left h.unop
    CommAlgCat.ofHom
      { toRingHom := (functionFieldMap h.unop.hom.left).hom
        commutes' := fun k ↦
          congr($((functionFieldMap_comp h.unop.hom.left X.unop.obj.hom).symm.trans
            (functionFieldMap_congr (Over.w h.unop.hom))) k) }
  map_id X := by
    let := functionFieldAlgebra X.unop.obj.hom
    ext x
    exact congr($(functionFieldMap_id (X := X.unop.obj.left)) x)
  map_comp {X X' X''} h h' := by
    let := functionFieldAlgebra X.unop.obj.hom
    let := functionFieldAlgebra X'.unop.obj.hom
    let := functionFieldAlgebra X''.unop.obj.hom
    have := isDominant_hom_left h.unop
    have := isDominant_hom_left h'.unop
    ext x
    exact congr($(functionFieldMap_comp h'.unop.hom.left h.unop.hom.left) x)

instance : (functionFieldAlgebraFunctor Y).Faithful where
  map_injective {X X'} h₁ h₂ e := by
    have := ConnectedEtaleCovering.isDominant_hom_left h₁.unop
    have := ConnectedEtaleCovering.isDominant_hom_left h₂.unop
    have e' : functionFieldMap h₁.unop.hom.left = functionFieldMap h₂.unop.hom.left := by
      ext x
      exact congr($e x)
    have := (bijective_functionFieldMapOver X'.unop.obj.hom X.unop.obj.hom).1
      (a₁ := ⟨h₁.unop.hom.left, Over.w _⟩) (a₂ := ⟨h₂.unop.hom.left, Over.w _⟩) (Subtype.ext e')
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact congrArg Subtype.val this

instance : (functionFieldAlgebraFunctor Y).Full where
  map_surjective {X X'} σ := by
    let := functionFieldAlgebra X.unop.obj.hom
    let := functionFieldAlgebra X'.unop.obj.hom
    obtain ⟨⟨h, hh⟩, hσ⟩ := (bijective_functionFieldMapOver X'.unop.obj.hom X.unop.obj.hom).2
      ⟨CommRingCat.ofHom σ.hom.toRingHom, by ext k; exact σ.hom.commutes k⟩
    refine ⟨(ObjectProperty.homMk (Over.homMk h hh)).op, ?_⟩
    ext x
    exact congr($(congrArg Subtype.val hσ) x)

/-- I.10.3: the functor `X ↦ R(X)` from the connected étale coverings of the normal integral
scheme `Y` to the extensions of its function field unramified over `Y`. -/
noncomputable def functionFieldFunctor :
    (ConnectedEtaleCovering Y)ᵒᵖ ⥤ UnramifiedExtension Y :=
  (unramifiedExtensions Y).lift (functionFieldAlgebraFunctor Y) fun X ↦
    letI := functionFieldAlgebra X.unop.obj.hom
    ⟨Field.toIsField X.unop.obj.left.functionField,
      (finite_and_isSeparable_functionField X.unop.obj.hom).1,
      isUnramifiedOverScheme_functionField_of_isFinite_of_etale X.unop.obj.hom⟩

instance : (functionFieldFunctor Y).Faithful where
  map_injective {_ _} _ _ e :=
    (functionFieldAlgebraFunctor Y).map_injective (congrArg (fun f ↦ f.hom) e)

instance : (functionFieldFunctor Y).Full where
  map_surjective σ := by
    obtain ⟨h, hh⟩ := (functionFieldAlgebraFunctor Y).map_surjective σ.hom
    exact ⟨h, ObjectProperty.hom_ext _ hh⟩

section Normalization

variable (L : Type u) [Field L] [Algebra Y.functionField L] [FiniteDimensional Y.functionField L]

variable {Y L} in
/-- I.10.3: the normalization of the normal integral scheme `Y` in a finite extension `L` of its
function field unramified over `Y`, as a connected étale covering of `Y`. -/
noncomputable def normalizationCovering (h : IsUnramifiedOverScheme Y L) :
    ConnectedEtaleCovering Y :=
  ⟨Over.mk (fromSpecFunctionFieldExtension Y L).fromNormalization,
    ((isUnramifiedOverScheme_iff_isFinite_and_etale Y L).mp h).1,
    ((isUnramifiedOverScheme_iff_isFinite_and_etale Y L).mp h).2,
    inferInstanceAs (ConnectedSpace (fromSpecFunctionFieldExtension Y L).normalization)⟩

variable {Y L} in
/-- I.10.3, "the inverse functor is the normalization functor": the functor `X ↦ R(X)` sends the
normalization of `Y` in an extension `L` unramified over `Y` to `L`. -/
theorem nonempty_functionFieldFunctor_obj_normalization_iso (h : IsUnramifiedOverScheme Y L) :
    Nonempty ((functionFieldFunctor Y).obj (op (normalizationCovering h)) ≅
      ⟨CommAlgCat.of Y.functionField L, Field.toIsField L, inferInstance, h⟩) := by
  let := functionFieldAlgebra (fromSpecFunctionFieldExtension Y L).fromNormalization
  obtain ⟨e⟩ := nonempty_functionField_normalization_algEquiv Y L
  exact ⟨ObjectProperty.isoMk _ (show CommAlgCat.of Y.functionField
    (fromSpecFunctionFieldExtension Y L).normalization.functionField ≅
      CommAlgCat.of Y.functionField L from CommAlgCat.isoMk e)⟩

end Normalization

instance : (functionFieldFunctor Y).EssSurj where
  mem_essImage L := by
    obtain ⟨hF, hfin, hunr⟩ := L.property
    let : Field L.obj := hF.toField
    obtain ⟨e⟩ := nonempty_functionFieldFunctor_obj_normalization_iso (Y := Y) (L := L.obj) hunr
    exact ⟨op (normalizationCovering hunr), ⟨e⟩⟩

instance : (functionFieldFunctor Y).IsEquivalence where

/-- I.10.3: for a normal integral scheme `Y` with function field `K`, the functor `X ↦ R(X)` is
an equivalence between the category of connected étale coverings of `Y` and the opposite of the
category of finite extensions of `K` unramified over `Y`; a quasi-inverse is given by the
normalization (`nonempty_functionFieldFunctor_obj_normalization_iso`). SGA assumes `Y` locally
noetherian; no such hypothesis is made. Only connected coverings and fields are treated, not
finite products of fields. -/
noncomputable def connectedEtaleCoveringEquivalence :
    (ConnectedEtaleCovering Y)ᵒᵖ ≌ UnramifiedExtension Y :=
  (functionFieldFunctor Y).asEquivalence

end SGA.SGA1.ExposeI
