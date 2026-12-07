/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import SGA.Foundations.GroupScheme.CochainDeltaFunctor
import SGA.Foundations.GroupScheme.GroupFunctorCohomologyVanishing
import SGA.Foundations.GroupScheme.GroupFunctorModuleAbelian
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ShortExact

/-!
# The cohomology of a representable group functor is a derived functor

Let `G` be a presheaf of groups on a category `C` with finite products, representable by an object
of `C`.

* `UniversalPoint X S`: an object which represents `X × h_S`, with its universal point.
* `GModule.shortExact_cochains`, `GModule.shortExact_globalCochains`: the standard complex is an
  exact functor of the `G`-`O`-module.
* `GModule.cohomologyDelta`, `GModule.cohomologyPresheafDelta`: the cohomology functors form
  universal δ-functors (no hypothesis on injective objects is needed).
* `GModule.cohomologyIsoRightDerived`, `GModule.cohomologyPresheafIsoRightDerived`: if there are
  enough injective `G`-`O`-modules, they are the right derived functors of `H⁰`, resp. `H̲⁰`.
* `GModule.enoughInjectives_of_forget`: there are enough injective `G`-`O`-modules if there are
  enough injective `O`-modules.

## References

* SGA 3, Exposé I, 5.2.1–5.2.3.
-/

universe t w' w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- An object `Z` over `S` with a point `x` of `X` which is universal: every point of `X` over an
object `T` over `S` comes from `x` by a unique map. So `Z` represents `X × h_S`. -/
structure UniversalPoint (X : Cᵒᵖ ⥤ Type w') (S : Cᵒᵖ) where
  /-- The representing object. -/
  obj : Cᵒᵖ
  /-- Its map to `S`. -/
  hom : S ⟶ obj
  /-- The universal point. -/
  point : X.obj obj
  /-- The map which corresponds to a point. -/
  lift {T : Cᵒᵖ} (f : S ⟶ T) (y : X.obj T) : obj ⟶ T
  hom_lift {T : Cᵒᵖ} (f : S ⟶ T) (y : X.obj T) : hom ≫ lift f y = f
  map_lift {T : Cᵒᵖ} (f : S ⟶ T) (y : X.obj T) : X.map (lift f y) point = y
  uniq {T : Cᵒᵖ} (f : S ⟶ T) (y : X.obj T) (k : obj ⟶ T) (h₁ : hom ≫ k = f)
    (h₂ : X.map k point = y) : k = lift f y

namespace UniversalPoint

variable {X : Cᵒᵖ ⥤ Type w'} {S : Cᵒᵖ} (z : UniversalPoint X S)

lemma lift_comp {T T' : Cᵒᵖ} (f : S ⟶ T) (y : X.obj T) (h : T ⟶ T') :
    z.lift f y ≫ h = z.lift (f ≫ h) (X.map h y) := by
  refine z.uniq _ _ _ ?_ ?_
  · rw [← Category.assoc, hom_lift]
  · rw [X.map_comp]
    exact congrArg (X.map h) (z.map_lift f y)

lemma lift_hom_point : z.lift z.hom z.point = 𝟙 _ :=
  (z.uniq _ _ (𝟙 _) (Category.comp_id _) (by rw [X.map_id]; rfl)).symm

/-- The sections of `Hom(X, P)` over `S` are the sections of `P` over the object which represents
`X × h_S`. -/
noncomputable def sectionsEquiv (P : PresheafOfModules.{t} O) :
    internalMapsSubgroup X P S ≃+ P.obj z.obj where
  toFun φ := φ.1 z.obj z.hom z.point
  invFun p := ⟨fun T f y ↦ P.restrictₛₗ (z.lift f y) p, fun T T' f h y ↦ by
    dsimp only
    rw [← z.lift_comp]
    exact (P.map_comp_apply _ _ p).symm⟩
  left_inv φ := internalMapsSubgroup.ext fun T f y ↦ by
    refine (internalMapsSubgroup.restrict_apply φ z.hom (z.lift f y) z.point).trans ?_
    rw [z.hom_lift, z.map_lift]
  right_inv p := by
    change P.restrictₛₗ (z.lift z.hom z.point) p = p
    rw [lift_hom_point]
    exact congr(($(P.map_id z.obj)).hom p)
  map_add' _ _ := rfl

lemma sectionsEquiv_apply (P : PresheafOfModules.{t} O) (φ : internalMapsSubgroup X P S) :
    z.sectionsEquiv P φ = φ.1 z.obj z.hom z.point := rfl

/-- A presheaf of groups represented by `G₀`: the object `G₀ⁿ × S` represents `Gⁿ × h_S`. -/
noncomputable def ofRepresentableBy [HasFiniteProducts C] {G₀ : C}
    (r : (groupSets G).RepresentableBy G₀) (n : ℕ) (S : Cᵒᵖ) :
    UniversalPoint (groupPower G n) S where
  obj := op ((∏ᶜ fun _ : Fin n ↦ G₀) ⨯ S.unop)
  hom := (prod.snd : _ ⨯ S.unop ⟶ S.unop).op
  point i := r.homEquiv (prod.fst ≫ Pi.π (fun _ : Fin n ↦ G₀) i)
  lift f y := (prod.lift (Pi.lift fun i ↦ r.homEquiv.symm (y i)) f.unop).op
  hom_lift f y := by
    rw [← op_comp, prod.lift_snd]
    rfl
  map_lift {T} f y := funext fun i ↦ by
    refine (r.homEquiv_comp (prod.lift (Pi.lift fun i ↦ r.homEquiv.symm (y i)) f.unop) _).symm.trans
      ?_
    rw [prod.lift_fst_assoc, Pi.lift_π, Equiv.apply_symm_apply]
  uniq {T} f y k h₁ h₂ := by
    refine Quiver.Hom.unop_inj ?_
    change k.unop = prod.lift _ _
    refine prod.hom_ext (Pi.hom_ext _ _ fun i ↦ ?_) ?_
    · rw [prod.lift_fst, Pi.lift_π, Category.assoc, Equiv.eq_symm_apply]
      exact (r.homEquiv_comp k.unop _).trans (congrFun h₂ i)
    · rw [prod.lift_snd, ← h₁]
      rfl

end UniversalPoint

instance (X : Cᵒᵖ ⥤ Type w') : (internalMapsFunctor (O := O) X).Additive where

namespace GModule

instance (U : Cᵒᵖ) : (sectionsFunctor.{t} (O := O) (G := G) U).Additive :=
  inferInstanceAs (forget.{t} O G ⋙ PresheafOfModules.toPresheaf O ⋙
    (evaluation _ _).obj U).Additive

/-- A short exact sequence of `G`-`O`-modules is short exact on sections over any object. -/
lemma shortExact_sections {S : ShortComplex (GModule.{t} O G)} (hS : S.ShortExact) (U : Cᵒᵖ) :
    (S.map (sectionsFunctor U)).ShortExact :=
  hS.map_of_exact (toGroupRingModule O G ⋙ PresheafOfModules.toPresheaf _ ⋙
    (evaluation _ _).obj U)

lemma injective_of_shortExact {S : ShortComplex (GModule.{t} O G)} (hS : S.ShortExact) (U : Cᵒᵖ) :
    Function.Injective (S.f.hom.app U).hom :=
  (shortExact_sections hS U).ab_injective_f

lemma surjective_of_shortExact {S : ShortComplex (GModule.{t} O G)} (hS : S.ShortExact)
    (U : Cᵒᵖ) : Function.Surjective (S.g.hom.app U).hom :=
  (shortExact_sections hS U).ab_surjective_g

lemma exact_of_shortExact {S : ShortComplex (GModule.{t} O G)} (hS : S.ShortExact) (U : Cᵒᵖ)
    (x : S.X₂.module.obj U) (hx : (S.g.hom.app U).hom x = 0) :
    ∃ y : S.X₁.module.obj U, (S.f.hom.app U).hom y = x :=
  (ShortComplex.ab_exact_iff _).mp (shortExact_sections hS U).exact x hx

/-- If all the products `X × h_S` are representable, `Hom(X, -)` is an exact functor. -/
lemma shortExact_internalMaps {S : ShortComplex (GModule.{t} O G)} (hS : S.ShortExact)
    (X : Cᵒᵖ ⥤ Type w) (z : ∀ U, UniversalPoint X U) :
    (S.map (forget O G ⋙ internalMapsFunctor X)).ShortExact := by
  refine PresheafOfModules.shortExact_of_objectwise _ fun U ↦ ?_
  have hmap {M N : GModule.{t} O G} (α : M ⟶ N) (φ : internalMapsSubgroup X M.module U) :
      (z U).sectionsEquiv N.module (((internalMapsMap α.hom).app U).hom φ) =
        (α.hom.app (z U).obj).hom ((z U).sectionsEquiv M.module φ) := rfl
  refine { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun φ hφ ↦ ?_
           mono_f := (ModuleCat.mono_iff_injective _).mpr fun φ ψ h ↦ ?_
           epi_g := (ModuleCat.epi_iff_surjective _).mpr fun φ ↦ ?_ }
  · have hφ' := (congrArg ((z U).sectionsEquiv S.X₃.module) hφ).trans
      (map_zero ((z U).sectionsEquiv S.X₃.module))
    obtain ⟨y, hy⟩ := exact_of_shortExact hS (z U).obj ((z U).sectionsEquiv S.X₂.module φ)
      ((hmap S.g φ).symm.trans hφ')
    refine ⟨((z U).sectionsEquiv S.X₁.module).symm y, ?_⟩
    refine ((z U).sectionsEquiv S.X₂.module).injective ?_
    refine (hmap S.f _).trans ?_
    rw [AddEquiv.apply_symm_apply, hy]
  · refine ((z U).sectionsEquiv S.X₁.module).injective ?_
    refine injective_of_shortExact hS (z U).obj ?_
    exact congrArg ((z U).sectionsEquiv S.X₂.module) h
  · obtain ⟨y, hy⟩ := surjective_of_shortExact hS (z U).obj ((z U).sectionsEquiv S.X₃.module φ)
    refine ⟨((z U).sectionsEquiv S.X₂.module).symm y, ?_⟩
    refine ((z U).sectionsEquiv S.X₃.module).injective ?_
    refine (hmap S.g _).trans ?_
    rw [AddEquiv.apply_symm_apply, hy]

end GModule

/-- If `C` has a final object `e`, the global sections are the sections over `e`. -/
noncomputable def globalSectionsEquiv {e : C} (he : IsTerminal e) (P : PresheafOfModules.{t} O) :
    P.globalSectionsSubgroup ≃+ P.obj (op e) where
  toFun s := s.1 (op e)
  invFun x := ⟨fun U ↦ P.restrictₛₗ (he.from U.unop).op x, fun U V f ↦ by
    exact (P.map_comp_apply _ _ x).symm.trans
      (P.congr_map_apply (Quiver.Hom.unop_inj (he.hom_ext _ _)) x)⟩
  left_inv s := Subtype.ext (funext fun U ↦ s.2 _)
  right_inv x := by
    change P.restrictₛₗ (he.from e).op x = x
    rw [show he.from e = 𝟙 e from he.hom_ext _ _]
    exact congr(($(P.map_id (op e))).hom x)
  map_add' _ _ := rfl

/-- If `C` has a final object `e`, the functor of global sections is exact. -/
lemma shortExact_globalSections {e : C} (he : IsTerminal e)
    {S : ShortComplex (PresheafOfModules.{t} O)} (hS : S.ShortExact) :
    (S.map (PresheafOfModules.globalSections C O)).ShortExact := by
  have h : (S.map (PresheafOfModules.toPresheaf O ⋙ (evaluation _ _).obj (op e))).ShortExact :=
    hS.map_of_exact _
  have hmap {P Q : PresheafOfModules.{t} O} (α : P ⟶ Q) (s : P.globalSectionsSubgroup) :
      globalSectionsEquiv he Q (((PresheafOfModules.globalSections C O).map α).hom s) =
        (α.app (op e)).hom (globalSectionsEquiv he P s) := rfl
  refine { exact := (ShortComplex.ab_exact_iff _).mpr fun s hs ↦ ?_
           mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun s t hst ↦ ?_
           epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun s ↦ ?_ }
  · have hs' := (congrArg (globalSectionsEquiv he S.X₃) hs).trans
      (map_zero (globalSectionsEquiv he S.X₃))
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp h.exact (globalSectionsEquiv he S.X₂ s)
      ((hmap S.g s).symm.trans hs')
    refine ⟨(globalSectionsEquiv he S.X₁).symm y, (globalSectionsEquiv he S.X₂).injective ?_⟩
    exact ((hmap S.f _).trans (congrArg (S.f.app (op e)).hom
      ((globalSectionsEquiv he S.X₁).apply_symm_apply y))).trans hy
  · refine (globalSectionsEquiv he S.X₁).injective (h.ab_injective_f ?_)
    exact congrArg (globalSectionsEquiv he S.X₂) hst
  · obtain ⟨y, hy⟩ := h.ab_surjective_g (globalSectionsEquiv he S.X₃ s)
    refine ⟨(globalSectionsEquiv he S.X₂).symm y, (globalSectionsEquiv he S.X₃).injective ?_⟩
    exact ((hmap S.g _).trans (congrArg (S.g.app (op e)).hom
      ((globalSectionsEquiv he S.X₂).apply_symm_apply y))).trans hy

namespace GModule

/-- The map from a `G`-`O`-module to the coinduced module of its underlying `O`-module is a
monomorphism: it has a retraction of `O`-modules (SGA 3 I 5.2.0.3). -/
lemma coindLift_id_coindEvalOne (M : GModule.{max u v w t} O G) :
    (coindLiftHom.{t} (𝟙 M.module)).hom ≫ coindEvalOne.{t} G M.module = 𝟙 M.module :=
  (coindHomEquiv.{t} M M.module).left_inv (𝟙 M.module)

lemma mono_coindLiftHom (M : GModule.{max u v w t} O G) :
    Mono (coindLiftHom.{t} (𝟙 M.module)) := by
  have h' : Mono ((coindLiftHom.{t} (𝟙 M.module)).hom ≫ coindEvalOne.{t} G M.module) := by
    rw [coindLift_id_coindEvalOne.{t} M]
    infer_instance
  have h : Mono (coindLiftHom.{t} (𝟙 M.module)).hom :=
    mono_of_mono _ (coindEvalOne.{t} G M.module)
  exact (forget O G).mono_of_mono_map h

instance (n : ℕ) : (cohomologyPresheaf.{t} O G n).Additive :=
  inferInstanceAs (cochainsFunctor.{t} O G ⋙ HomologicalComplex.homologyFunctor _ _ n).Additive

instance (n : ℕ) : (cohomology.{t} O G n).Additive :=
  inferInstanceAs (globalCochainsFunctor.{t} O G ⋙
    HomologicalComplex.homologyFunctor _ _ n).Additive

/-- A monomorphism of `G`-`O`-modules is injective on sections. -/
lemma injective_of_mono {M N : GModule.{t} O G} (f : M ⟶ N) [Mono f] (U : Cᵒᵖ) :
    Function.Injective (f.hom.app U).hom := by
  have : Mono ((toGroupRingModule O G).map f) := inferInstance
  exact PresheafOfModules.injective_of_mono ((toGroupRingModule O G).map f) U

instance : (forget.{t} O G).PreservesMonomorphisms where
  preserves f _ := PresheafOfModules.mono_of_injective fun U ↦ injective_of_mono f U

section Exact

variable (hG : ∀ (n : ℕ) (U : Cᵒᵖ), Nonempty (UniversalPoint (groupPower G n) U))

include hG

/-- If the products `Gⁿ × h_S` are representable, the standard complex is an exact functor of the
`G`-`O`-module. -/
lemma shortExact_cochains (S : ShortComplex (GModule.{t} O G)) (hS : S.ShortExact) :
    (S.map (cochainsFunctor O G)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    shortExact_internalMaps hS (groupPower G n) fun U ↦ (hG n U).some

/-- If the products `Gⁿ × h_S` are representable and `C` has a final object, the complex of global
sections of the standard complex is an exact functor of the `G`-`O`-module. -/
lemma shortExact_globalCochains {e : C} (he : IsTerminal e) (S : ShortComplex (GModule.{t} O G))
    (hS : S.ShortExact) : (S.map (globalCochainsFunctor O G)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    shortExact_globalSections he
      (shortExact_internalMaps hS (groupPower G n) fun U ↦ (hG n U).some)

/-- The δ-functor `H̲ⁿ(G, -)` (SGA 3 I 5.2.1, 5.2.3). -/
noncomputable def cohomologyPresheafDelta :
    DeltaFunctor (GModule.{t} O G) (PresheafOfModules.{max u v w t} O) :=
  DeltaFunctor.ofCochainFunctor (cochainsFunctor O G) (shortExact_cochains hG)

/-- The δ-functor `Hⁿ(G, -)` (SGA 3 I 5.2.1, 5.2.3). -/
noncomputable def cohomologyDelta {e : C} (he : IsTerminal e) :
    DeltaFunctor (GModule.{t} O G) AddCommGrpCat.{max u v w t} :=
  DeltaFunctor.ofCochainFunctor (globalCochainsFunctor O G) (shortExact_globalCochains hG he)

omit hG in
/-- Every `G`-`O`-module embeds in one whose standard complex is exact in positive degrees. -/
lemma exists_mono_cochains_exactAt (M : GModule.{max u v w t} O G) :
    ∃ (N : GModule.{max u v w t} O G) (i : M ⟶ N), Mono i ∧
      ∀ n, ((cochainsFunctor O G).obj N).ExactAt (n + 1) :=
  ⟨coind.{max u v w t} G M.module, coindLiftHom.{t} (𝟙 M.module), mono_coindLiftHom.{t} M,
    cochains_coind_exactAt G M.module⟩

omit hG in
/-- Every `G`-`O`-module embeds in one whose complex of global cochains is exact in positive
degrees. -/
lemma exists_mono_globalCochains_exactAt (M : GModule.{max u v w t} O G) :
    ∃ (N : GModule.{max u v w t} O G) (i : M ⟶ N), Mono i ∧
      ∀ n, ((globalCochainsFunctor O G).obj N).ExactAt (n + 1) :=
  ⟨coind.{max u v w t} G M.module, coindLiftHom.{t} (𝟙 M.module), mono_coindLiftHom.{t} M,
    globalCochains_coind_exactAt G M.module⟩

/-- The δ-functor `H̲ⁿ(G, -)` is universal (SGA 3 I 5.2.3). -/
lemma isUniversal_cohomologyPresheafDelta :
    (cohomologyPresheafDelta.{max u v w t} (O := O) hG).IsUniversal :=
  DeltaFunctor.isUniversal_ofCochainFunctor _ _ exists_mono_cochains_exactAt.{t}

/-- The δ-functor `Hⁿ(G, -)` is universal (SGA 3 I 5.2.3). -/
lemma isUniversal_cohomologyDelta {e : C} (he : IsTerminal e) :
    (cohomologyDelta.{max u v w t} (O := O) hG he).IsUniversal :=
  DeltaFunctor.isUniversal_ofCochainFunctor _ _ exists_mono_globalCochains_exactAt.{t}

/-- `H̲ⁿ(G, -)` is the right derived functor of `H̲⁰(G, -)` (SGA 3 I 5.2.1). -/
noncomputable def cohomologyPresheafIsoRightDerived [EnoughInjectives (GModule.{max u v w t} O G)]
    (n : ℕ) : cohomologyPresheaf.{max u v w t} O G n ≅
      (cohomologyPresheaf.{max u v w t} O G 0).rightDerived n :=
  cochainFunctorIsoRightDerived (cochainsFunctor O G) (shortExact_cochains hG)
    exists_mono_cochains_exactAt.{t} n

/-- `Hⁿ(G, -)` is the right derived functor of `H⁰(G, -)` (SGA 3 I 5.2.1). -/
noncomputable def cohomologyIsoRightDerived [EnoughInjectives (GModule.{max u v w t} O G)]
    {e : C} (he : IsTerminal e) (n : ℕ) : cohomology.{max u v w t} O G n ≅
      (cohomology.{max u v w t} O G 0).rightDerived n :=
  cochainFunctorIsoRightDerived (globalCochainsFunctor O G) (shortExact_globalCochains hG he)
    exists_mono_globalCochains_exactAt.{t} n

end Exact

/-- If there are enough injective `O`-modules, there are enough injective `G`-`O`-modules: embed `M`
in the coinduced module of an injective `O`-module (SGA 3 I 3.2.1, 5.2.0.2 (ii)). -/
lemma enoughInjectives_of_forget [EnoughInjectives (PresheafOfModules.{max u v w t} O)] :
    EnoughInjectives (GModule.{max u v w t} O G) :=
  EnoughInjectives.of_adjunction (forgetAdjCoind.{t} (O := O) (G := G))

end GModule

end CategoryTheory
