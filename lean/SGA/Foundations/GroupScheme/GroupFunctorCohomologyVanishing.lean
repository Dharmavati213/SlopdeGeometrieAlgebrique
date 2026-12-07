/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Abelian
import SGA.Foundations.GroupScheme.GroupFunctorCohomology

/-!
# Cohomology of group functors: functoriality and vanishing for coinduced modules

Continuation of `SGA.Foundations.GroupScheme.GroupFunctorCohomology`.

* `GModule.cochainsFunctor`: the standard complex as a functor of the `G`-`O`-module.
* `PresheafOfModules.globalSections`: the functor of global sections, with values in abelian groups.
* `GModule.globalCochainsFunctor`: the complex of global sections of the standard complex.
* `GModule.cohomologyPresheaf n`, `GModule.cohomology n`: the functors `H̲ⁿ(G, -)` and `Hⁿ(G, -)`.
* `GModule.cochainsZeroEquiv`, `GModule.cochainsD_zero_eq_zero_iff`: cochains of degree `0` are
  sections of `M`, and the cocycles among them are the invariants.
* `GModule.isZero_cohomologyPresheaf_coind`, `GModule.isZero_cohomology_coind`: the cohomology of
  a coinduced module vanishes in positive degrees.
* `GModule.isZero_cohomology_of_retract`: the same for a direct factor of a coinduced module.

## References

* SGA 3, Exposé I, 5.1, 5.2.2.
-/

universe t w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

/-- A short complex with a contracting homotopy in the middle is exact. -/
lemma ShortComplex.exact_of_homotopy {A : Type*} [Category* A] [Preadditive A]
    (S : ShortComplex A) [S.HasHomology] (r : S.X₂ ⟶ S.X₁) (s : S.X₃ ⟶ S.X₂)
    (h : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂) : S.Exact := by
  rw [S.exact_iff_iCycles_pOpcycles_zero, ← Category.id_comp S.pOpcycles, ← h,
    Preadditive.add_comp, Preadditive.comp_add]
  simp

end CategoryTheory

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}

/-- The group of global sections of a presheaf of modules: the compatible families of sections. -/
def globalSectionsSubgroup (P : PresheafOfModules.{t} O) : AddSubgroup (∀ U : Cᵒᵖ, P.obj U) where
  carrier := {s | ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), P.restrictₛₗ f (s U) = s V}
  zero_mem' _ _ f := map_zero (P.restrictₛₗ f)
  add_mem' hs ht _ _ f := (map_add (P.restrictₛₗ f) _ _).trans (congrArg₂ _ (hs f) (ht f))
  neg_mem' hs _ _ f := (map_neg (P.restrictₛₗ f) _).trans (congrArg _ (hs f))

variable (C O) in
/-- The functor of global sections of presheaves of modules, with values in abelian groups. -/
def globalSections : PresheafOfModules.{t} O ⥤ AddCommGrpCat.{max u t} where
  obj P := AddCommGrpCat.of P.globalSectionsSubgroup
  map α := AddCommGrpCat.ofHom
    { toFun s := ⟨fun U ↦ (α.app U).hom (s.1 U), fun U V f ↦
        (naturality_apply α f (s.1 U)).symm.trans (congrArg (α.app V).hom (s.2 f))⟩
      map_zero' := Subtype.ext (funext fun U ↦ map_zero (α.app U).hom)
      map_add' _ _ := Subtype.ext (funext fun U ↦ map_add (α.app U).hom _ _) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (globalSections C O).Additive where

end PresheafOfModules

namespace CategoryTheory.GModule

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- A morphism of `G`-`O`-modules commutes with the differentials. -/
lemma internalMapsMap_cochainsDHom {M N : GModule.{t} O G} (α : M ⟶ N) (n : ℕ) :
    internalMapsMap α.hom ≫ N.cochainsDHom n = M.cochainsDHom n ≫ internalMapsMap α.hom := by
  ext S φ
  exact internalMapsSubgroup.ext fun T f g ↦
    GroupCochain.d_map (α.hom.app T).hom.toAddMonoidHom (fun g x ↦ app_smul α g x) _ g

variable (O G) in
/-- The standard complex, as a functor of the `G`-`O`-module. -/
noncomputable def cochainsFunctor :
    GModule.{t} O G ⥤ CochainComplex (PresheafOfModules.{max u v w t} O) ℕ where
  obj M := M.cochains
  map {M N} α := CochainComplex.ofHom (X := M.cochains) (Y := N.cochains)
    (fun n ↦ (internalMapsMap α.hom : internalMaps (groupPower G n) M.module ⟶ _)) fun n ↦ by
      rw [cochains_d, cochains_d]
      exact internalMapsMap_cochainsDHom α n
  map_id _ := rfl
  map_comp _ _ := rfl

lemma cochainsFunctor_map_f {M N : GModule.{t} O G} (α : M ⟶ N) (n : ℕ) :
    ((cochainsFunctor O G).map α).f n =
      (internalMapsMap α.hom : internalMaps (groupPower G n) M.module ⟶ _) := rfl

instance : (cochainsFunctor.{t} O G).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

variable (O G) in
/-- The complex of global sections of the standard complex, as a functor of the `G`-`O`-module. Its
elements of degree `n` are the families of maps `G(T)ⁿ → M(T)` compatible with restriction (see
`globalMapsEquiv`). -/
noncomputable def globalCochainsFunctor :
    GModule.{t} O G ⥤ CochainComplex AddCommGrpCat.{max u v w t} ℕ :=
  cochainsFunctor.{t} O G ⋙
    (PresheafOfModules.globalSections.{max u v w t} C O).mapHomologicalComplex _

instance : (globalCochainsFunctor.{t} O G).Additive :=
  inferInstanceAs (cochainsFunctor.{t} O G ⋙
    (PresheafOfModules.globalSections.{max u v w t} C O).mapHomologicalComplex _).Additive

variable (O G) in
/-- The functor `H̲ⁿ(G, -)` with values in `O`-modules (SGA 3 I 5.1). -/
noncomputable def cohomologyPresheaf (n : ℕ) :
    GModule.{t} O G ⥤ PresheafOfModules.{max u v w t} O :=
  cochainsFunctor.{t} O G ⋙ HomologicalComplex.homologyFunctor _ _ n

variable (O G) in
/-- The functor `Hⁿ(G, -)` with values in abelian groups (SGA 3 I 5.1). -/
noncomputable def cohomology (n : ℕ) : GModule.{t} O G ⥤ AddCommGrpCat.{max u v w t} :=
  globalCochainsFunctor.{t} O G ⋙ HomologicalComplex.homologyFunctor _ _ n

section Global

/-- The maps from a presheaf of sets `X` to `P`: the families of maps `X(T) → P(T)` compatible with
restriction. -/
def globalMaps (X : Cᵒᵖ ⥤ Type w) (P : PresheafOfModules.{t} O) :
    AddSubgroup (∀ T : Cᵒᵖ, X.obj T → P.obj T) where
  carrier := {φ | ∀ ⦃T T' : Cᵒᵖ⦄ (h : T ⟶ T') (x : X.obj T),
    P.restrictₛₗ h (φ T x) = φ T' (X.map h x)}
  zero_mem' _ _ h _ := map_zero (P.restrictₛₗ h)
  add_mem' hφ hψ _ _ h x :=
    (map_add (P.restrictₛₗ h) _ _).trans (congrArg₂ _ (hφ h x) (hψ h x))
  neg_mem' hφ _ _ h x := (map_neg (P.restrictₛₗ h) _).trans (congrArg _ (hφ h x))

/-- The global sections of `Hom(X, P)` are the morphisms of presheaves of sets `X ⟶ P`
(SGA 3 I 5.1). -/
def globalMapsEquiv (X : Cᵒᵖ ⥤ Type w) (P : PresheafOfModules.{t} O) :
    (internalMaps X P).globalSectionsSubgroup ≃+ globalMaps X P where
  toFun s := ⟨fun T x ↦ (show internalMapsSubgroup X P T from s.1 T).1 T (𝟙 T) x,
    fun T T' h x ↦ by
      refine (internalMapsSubgroup.restrict_apply
        (show internalMapsSubgroup X P T from s.1 T) (𝟙 T) h x).trans ?_
      have hs := s.2 h
      have hs' := congrArg (fun φ : internalMapsSubgroup X P T' ↦ φ.1 T' (𝟙 T') (X.map h x)) hs
      rw [Category.id_comp]
      refine Eq.trans ?_ hs'
      change _ = (show internalMapsSubgroup X P T from s.1 T).1 T' (h ≫ 𝟙 T') _
      rw [Category.comp_id]⟩
  invFun φ := ⟨fun S ↦ (⟨fun T _ x ↦ φ.1 T x, fun _ _ _ h x ↦ φ.2 h x⟩ :
    internalMapsSubgroup X P S), fun _ _ _ ↦ rfl⟩
  left_inv s := by
    refine Subtype.ext (funext fun S ↦ internalMapsSubgroup.ext fun T f x ↦ ?_)
    have hs := congrArg (fun φ : internalMapsSubgroup X P T ↦ φ.1 T (𝟙 T) x) (s.2 f)
    refine hs.symm.trans ?_
    change (show internalMapsSubgroup X P S from s.1 S).1 T (f ≫ 𝟙 T) x = _
    rw [Category.comp_id]
  right_inv _ := rfl
  map_add' _ _ := rfl

end Global

section DegreeZero

variable (M : GModule.{t} O G) (S : Cᵒᵖ)

/-- The cochains of degree `0` over `S` are the sections of `M` over `S`. -/
noncomputable def cochainsZeroEquiv :
    internalMapsSubgroup (groupPower G 0) M.module S ≃+ M.module.obj S where
  toFun φ := φ.1 S (𝟙 S) default
  invFun m := ⟨fun _ f _ ↦ M.module.restrictₛₗ f m, fun _ _ f h _ ↦
    (M.module.map_comp_apply f h m).symm⟩
  left_inv φ := internalMapsSubgroup.ext fun T f x ↦ by
    refine (internalMapsSubgroup.restrict_apply φ (𝟙 S) f default).trans ?_
    rw [Category.id_comp, Subsingleton.elim x]
  right_inv m := congr(($(M.module.map_id S)).hom m)
  map_add' _ _ := rfl

/-- The cocycles of degree `0` are the invariants: the sections `m` such that `g • m = m` after
every base change. In other words `H̲⁰(G, M) = M^G` (SGA 3 I 5.1). -/
lemma cochainsD_zero_eq_zero_iff (φ : internalMapsSubgroup (groupPower G 0) M.module S) :
    M.cochainsD 0 S φ = 0 ↔ ∀ (T : Cᵒᵖ) (f : S ⟶ T) (g : G.obj T),
      g • M.module.restrictₛₗ f (cochainsZeroEquiv M S φ) =
        M.module.restrictₛₗ f (cochainsZeroEquiv M S φ) := by
  have hφ (T : Cᵒᵖ) (f : S ⟶ T) :
      M.module.restrictₛₗ f (cochainsZeroEquiv M S φ) = φ.1 T f default := by
    refine (internalMapsSubgroup.restrict_apply φ (𝟙 S) f default).trans ?_
    rw [Category.id_comp, Subsingleton.elim ((groupPower G 0).map f default)]
  simp only [hφ]
  refine ⟨fun h T f g ↦ ?_, fun h ↦ internalMapsSubgroup.ext fun T f g ↦ ?_⟩
  · have h' : GroupCochain.d 0 (φ.1 T f) (fun _ ↦ g) = 0 :=
      congrArg (fun ψ : internalMapsSubgroup (groupPower G 1) M.module S ↦ ψ.1 T f fun _ ↦ g) h
    rw [GroupCochain.d_zero_apply] at h'
    exact sub_eq_zero.mp h'
  · refine (GroupCochain.d_zero_apply (φ.1 T f) g).trans ?_
    rw [h T f (g 0), sub_self]
    rfl

end DegreeZero

section Vanishing

variable {P : PresheafOfModules.{t} O}

/-- The homotopy `coindHomotopy`, as a morphism of `O`-modules. -/
noncomputable def coindHomotopyHom (n : ℕ) :
    internalMaps (groupPower G (n + 1)) (coind G P).module ⟶
      internalMaps (groupPower G n) (coind G P).module where
  app S := ModuleCat.ofHom (coindHomotopy n S)
  naturality {S S'} i := by
    ext φ
    refine internalMapsSubgroup.ext fun T f g ↦ coind_ext fun T' f' x ↦ ?_
    change coindVal (Subtype.val (p := (· ∈ internalMapsSubgroup (groupPower G (n + 1))
        (coind G P).module S)) φ T' (i ≫ f ≫ f') _) (𝟙 T') 1 =
      coindVal (Subtype.val (p := (· ∈ internalMapsSubgroup (groupPower G (n + 1))
        (coind G P).module S)) φ T' ((i ≫ f) ≫ f') _) (𝟙 T') 1
    rw [Category.assoc]

lemma coindHomotopyHom_comp (n : ℕ) :
    coindHomotopyHom n ≫ (coind G P).cochainsDHom n +
      (coind G P).cochainsDHom (n + 1) ≫ coindHomotopyHom (n + 1) = 𝟙 _ := by
  ext S φ
  exact coindHomotopy_identity n φ

variable (G P)

/-- The standard complex of a coinduced module is exact in positive degrees (SGA 3 I 5.2.2). -/
lemma cochains_coind_exactAt (n : ℕ) : (coind G P).cochains.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  refine ShortComplex.exact_of_homotopy _ (coindHomotopyHom n) (coindHomotopyHom (n + 1)) ?_
  have h := coindHomotopyHom_comp (G := G) (P := P) n
  rw [← cochains_d, ← cochains_d] at h
  exact h

/-- The complex of global sections of the standard complex of a coinduced module is exact in
positive degrees (SGA 3 I 5.2.2). -/
lemma globalCochains_coind_exactAt (n : ℕ) :
    ((globalCochainsFunctor O G).obj (coind G P)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  refine ShortComplex.exact_of_homotopy _
    ((PresheafOfModules.globalSections C O).map (coindHomotopyHom (G := G) (P := P) n))
    ((PresheafOfModules.globalSections C O).map (coindHomotopyHom (G := G) (P := P) (n + 1))) ?_
  have h := congrArg (PresheafOfModules.globalSections C O).map
    (coindHomotopyHom_comp (G := G) (P := P) n)
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_id, ← cochains_d,
    ← cochains_d] at h
  exact h

/-- `H̲ⁿ(G, Hom(G, P)) = 0` for `n > 0` (SGA 3 I 5.2.2). -/
lemma isZero_cohomologyPresheaf_coind (n : ℕ) :
    IsZero ((cohomologyPresheaf O G (n + 1)).obj (coind G P)) :=
  (cochains_coind_exactAt G P n).isZero_homology

/-- `Hⁿ(G, Hom(G, P)) = 0` for `n > 0` (SGA 3 I 5.2.2). -/
lemma isZero_cohomology_coind (n : ℕ) : IsZero ((cohomology O G (n + 1)).obj (coind G P)) :=
  (globalCochains_coind_exactAt G P n).isZero_homology

variable {G P}

/-- A `G`-`O`-module which is a direct factor of one with zero cohomology has zero cohomology. -/
lemma isZero_cohomology_of_retract {M N : GModule.{t} O G} (i : M ⟶ N) (r : N ⟶ M)
    (h : i ≫ r = 𝟙 M) (n : ℕ) (hN : IsZero ((cohomology O G n).obj N)) :
    IsZero ((cohomology O G n).obj M) := by
  rw [IsZero.iff_id_eq_zero, ← Functor.map_id, ← h, Functor.map_comp,
    hN.eq_zero_of_tgt ((cohomology O G n).map i), zero_comp]

end Vanishing

end CategoryTheory.GModule
