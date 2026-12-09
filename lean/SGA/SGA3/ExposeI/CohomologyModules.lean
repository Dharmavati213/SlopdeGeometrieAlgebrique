/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorCohomologyVanishing

/-!
# SGA 3, Exposé I, 5.1: `Hⁿ(G, F)` is a `Γ(O)`-module

`CohomologyOfGroups` has `Hⁿ(G, F)` (`GModule.cohomology`) as an abelian group, the homology of the
complex of global sections of the standard complex. SGA says it is a module over `Γ(S, O)`.

* `globalSectionsRing O`: the ring `Γ(O)` of compatible families of sections of `O` (`O` is any
  presheaf of rings, not necessarily commutative).
* `globalSmul`, `globalSmulComplex`: a global section `a` acts on the global sections of an
  `O`-module, and on the complex of global sections of a complex of `O`-modules, commuting with the
  maps of `O`-modules (`globalSmul_naturality`).
* `homologyModule`: so the homology of such a complex is a `Γ(O)`-module (`homologyEnd`: the action
  through the homology functor).
* `groupCohomologyModule`: **I 5.1**, `Hⁿ(G, F)` is a `Γ(O)`-module; `cohomologyLinearMap`: the maps
  `Hⁿ(G, F) → Hⁿ(G, F')` are linear.
-/

universe t w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}

variable (O) in
/-- The ring `Γ(O)` of global sections of a presheaf of rings: the compatible families. -/
def globalSectionsRing : Subring (∀ U : Cᵒᵖ, O.obj U) where
  carrier := {a | ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), (O.map f).hom (a U) = a V}
  mul_mem' {a b} ha hb U V f := by
    change (O.map f).hom (a U * b U) = a V * b V
    rw [map_mul, ha f, hb f]
  one_mem' U V f := map_one _
  add_mem' {a b} ha hb U V f := by
    change (O.map f).hom (a U + b U) = a V + b V
    rw [map_add, ha f, hb f]
  zero_mem' U V f := map_zero _
  neg_mem' {a} ha U V f := by
    change (O.map f).hom (-a U) = -a V
    rw [map_neg, ha f]

/-- Multiplication by a global section `a` of `O` on the global sections of `P`. -/
def globalSmul (a : globalSectionsRing O) (P : PresheafOfModules.{t} O) :
    (PresheafOfModules.globalSections C O).obj P ⟶ (PresheafOfModules.globalSections C O).obj P :=
  AddCommGrpCat.ofHom
    { toFun s := ⟨fun U ↦ a.1 U • s.1 U, fun U V f ↦ by
        rw [map_smulₛₗ, a.2 f, s.2 f]⟩
      map_zero' := Subtype.ext (funext fun U ↦ smul_zero (a.1 U))
      map_add' s s' := Subtype.ext (funext fun U ↦ smul_add (a.1 U) (s.1 U) (s'.1 U)) }

/-- The components of `a • s`. -/
lemma globalSmul_apply (a : globalSectionsRing O) (P : PresheafOfModules.{t} O)
    (s : (PresheafOfModules.globalSections C O).obj P) (U : Cᵒᵖ) :
    ((globalSmul a P).hom s).1 U = a.1 U • s.1 U := rfl

/-- Multiplication by `a` commutes with the maps of global sections. -/
@[reassoc]
lemma globalSmul_naturality (a : globalSectionsRing O) {P Q : PresheafOfModules.{t} O}
    (α : P ⟶ Q) :
    globalSmul a P ≫ (PresheafOfModules.globalSections C O).map α =
      (PresheafOfModules.globalSections C O).map α ≫ globalSmul a Q := by
  ext s
  refine Subtype.ext (funext fun U ↦ ?_)
  exact (α.app U).hom.map_smul (a.1 U) (s.1 U)

variable {ι : Type*} {c : ComplexShape ι}

/-- Multiplication by `a` on the complex of global sections of a complex of `O`-modules. -/
def globalSmulComplex (a : globalSectionsRing O)
    (K : HomologicalComplex (PresheafOfModules.{t} O) c) :
    ((PresheafOfModules.globalSections C O).mapHomologicalComplex c).obj K ⟶
      ((PresheafOfModules.globalSections C O).mapHomologicalComplex c).obj K where
  f i := globalSmul a (K.X i)
  comm' i j _ := globalSmul_naturality a (K.d i j)

/-- `1` acts as the identity. -/
lemma globalSmulComplex_one (K : HomologicalComplex (PresheafOfModules.{t} O) c) :
    globalSmulComplex 1 K = 𝟙 _ := by
  ext i s
  exact Subtype.ext (funext fun U ↦ one_smul _ (s.1 U))

/-- `a * b` acts as `b`, then `a`. -/
lemma globalSmulComplex_mul (a b : globalSectionsRing O)
    (K : HomologicalComplex (PresheafOfModules.{t} O) c) :
    globalSmulComplex (a * b) K = globalSmulComplex b K ≫ globalSmulComplex a K := by
  ext i s
  exact Subtype.ext (funext fun U ↦ mul_smul (a.1 U) (b.1 U) (s.1 U))

/-- The action is additive in `a`. -/
lemma globalSmulComplex_add (a b : globalSectionsRing O)
    (K : HomologicalComplex (PresheafOfModules.{t} O) c) :
    globalSmulComplex (a + b) K = globalSmulComplex a K + globalSmulComplex b K := by
  ext i s
  exact Subtype.ext (funext fun U ↦ add_smul (a.1 U) (b.1 U) (s.1 U))

/-- `0` acts as zero. -/
lemma globalSmulComplex_zero (K : HomologicalComplex (PresheafOfModules.{t} O) c) :
    globalSmulComplex 0 K = 0 := by
  ext i s
  exact Subtype.ext (funext fun U ↦ zero_smul _ (s.1 U))

/-- Multiplication by `a` commutes with the maps of complexes. -/
@[reassoc]
lemma globalSmulComplex_naturality (a : globalSectionsRing O)
    {K L : HomologicalComplex (PresheafOfModules.{t} O) c} (φ : K ⟶ L) :
    globalSmulComplex a K ≫ ((PresheafOfModules.globalSections C O).mapHomologicalComplex c).map φ =
      ((PresheafOfModules.globalSections C O).mapHomologicalComplex c).map φ ≫
        globalSmulComplex a L := by
  ext i : 1
  exact globalSmul_naturality a (φ.f i)

/-- The action of `Γ(O)` on the homology of the complex of global sections. -/
noncomputable def homologyEnd (K : HomologicalComplex (PresheafOfModules.{t} O) c) (i : ι) :
    globalSectionsRing O →+*
      AddMonoid.End ((HomologicalComplex.homologyFunctor AddCommGrpCat.{max u t} c i).obj
        (((PresheafOfModules.globalSections C O).mapHomologicalComplex c).obj K)) where
  toFun a :=
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{max u t} c i).map
      (globalSmulComplex a K)).hom
  map_one' := by
    rw [globalSmulComplex_one, CategoryTheory.Functor.map_id]
    rfl
  map_mul' a b := by
    rw [globalSmulComplex_mul, CategoryTheory.Functor.map_comp]
    rfl
  map_zero' := by
    rw [globalSmulComplex_zero, CategoryTheory.Functor.map_zero]
    rfl
  map_add' a b := by
    rw [globalSmulComplex_add, CategoryTheory.Functor.map_add]
    rfl

/-- The `Γ(O)`-module structure on the homology of the complex of global sections. -/
noncomputable instance homologyModule (K : HomologicalComplex (PresheafOfModules.{t} O) c)
    (i : ι) : Module (globalSectionsRing O)
      ((HomologicalComplex.homologyFunctor AddCommGrpCat.{max u t} c i).obj
        (((PresheafOfModules.globalSections C O).mapHomologicalComplex c).obj K)) :=
  Module.compHom _ (homologyEnd K i)

/-- The action of `a` on homology is the map induced by `globalSmulComplex a`. -/
lemma homology_smul_def (K : HomologicalComplex (PresheafOfModules.{t} O) c) (i : ι)
    (a : globalSectionsRing O)
    (x : (HomologicalComplex.homologyFunctor AddCommGrpCat.{max u t} c i).obj
      (((PresheafOfModules.globalSections C O).mapHomologicalComplex c).obj K)) :
    a • x = ((HomologicalComplex.homologyFunctor _ c i).map (globalSmulComplex a K)).hom x := rfl

section Groups

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- **I 5.1**: `Hⁿ(G, F)` is a module over the ring `Γ(O)` of global sections of `O`: a global
section acts on the standard complex of global sections, and the differentials are `O`-linear. -/
noncomputable instance groupCohomologyModule (n : ℕ) (M : GModule.{t} O G) :
    Module (globalSectionsRing O) ((GModule.cohomology.{t} O G n).obj M) :=
  inferInstanceAs (Module _ ((HomologicalComplex.homologyFunctor AddCommGrpCat.{max u v w t}
    (ComplexShape.up ℕ) n).obj
      (((PresheafOfModules.globalSections.{max u v w t} C O).mapHomologicalComplex _).obj
        M.cochains)))

/-- The action of `a` on `Hⁿ(G, F)` is the map induced by `globalSmulComplex a`. -/
lemma cohomology_smul_def (n : ℕ) (M : GModule.{t} O G)
    (a : globalSectionsRing O) (x : (GModule.cohomology.{t} O G n).obj M) :
    a • x = ((HomologicalComplex.homologyFunctor _ _ n).map
      (globalSmulComplex a M.cochains)).hom x := rfl

/-- **I 5.1**: the maps `Hⁿ(G, F) → Hⁿ(G, F')` are `Γ(O)`-linear. -/
lemma cohomology_map_smul (n : ℕ) {M N : GModule.{t} O G} (α : M ⟶ N)
    (a : globalSectionsRing O) (x : (GModule.cohomology.{t} O G n).obj M) :
    ((GModule.cohomology.{t} O G n).map α).hom (a • x) =
      a • ((GModule.cohomology.{t} O G n).map α).hom x := by
  have h := congrArg (HomologicalComplex.homologyFunctor AddCommGrpCat.{max u v w t}
    (ComplexShape.up ℕ) n).map
    (globalSmulComplex_naturality a ((GModule.cochainsFunctor.{t} O G).map α))
  have h' := congr(($h).hom x)
  simp only [CategoryTheory.Functor.map_comp, AddCommGrpCat.hom_comp] at h'
  exact h'

/-- **I 5.1**: the map `Hⁿ(G, F) → Hⁿ(G, F')`, as a `Γ(O)`-linear map. -/
noncomputable def cohomologyLinearMap (n : ℕ) {M N : GModule.{t} O G} (α : M ⟶ N) :
    (GModule.cohomology.{t} O G n).obj M →ₗ[globalSectionsRing O]
      (GModule.cohomology.{t} O G n).obj N where
  toFun := ((GModule.cohomology.{t} O G n).map α).hom
  map_add' := map_add _
  map_smul' := cohomology_map_smul n α

end Groups

end SGA.SGA3.ExposeI
