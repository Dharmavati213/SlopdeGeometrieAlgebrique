/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorDerived

/-!
# Cohomology of group functors computed on sections

Let `C` be a category with a final object `e`.

* `UniversalPoint.power`: if the products `G × h_S` are representable, so are the products
  `Gⁿ × h_S`.
* `GModule.shortExact_globalCochains_of_sections`: the complex of cochains of a sequence of modules
  is short exact as soon as the sequence is short exact on the objects which represent `Gⁿ`.
* `GModule.globalCochains_exactAt_of_coind`: the complex of cochains of a module whose sections are
  the maps from `G` to an `O`-module `P`, as for the coinduced module, is exact in positive degrees.
  (The coinduced module itself lies in a larger universe than `P`.)
-/

universe t t' w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- If the products `G × h_S` are representable, so are the products `Gⁿ × h_S`. -/
def UniversalPoint.power (z : ∀ S, UniversalPoint (groupSets G) S) (S : Cᵒᵖ) :
    ∀ n, UniversalPoint (groupPower G n) S
  | 0 =>
    { obj := S
      hom := 𝟙 S
      point := fun i ↦ i.elim0
      lift f _ := f
      hom_lift f _ := Category.id_comp f
      map_lift _ _ := funext fun i ↦ i.elim0
      uniq f _ k h₁ _ := (Category.id_comp k).symm.trans h₁ }
  | n + 1 =>
    let y := UniversalPoint.power z S n
    { obj := (z y.obj).obj
      hom := y.hom ≫ (z y.obj).hom
      point := Fin.cons (z y.obj).point fun i ↦ (G.map (z y.obj).hom).hom (y.point i)
      lift f p := (z y.obj).lift (y.lift f (Fin.tail p)) (p 0)
      hom_lift f p := by rw [Category.assoc, (z y.obj).hom_lift, y.hom_lift]
      map_lift {T} f p := by
        have h₁ := (z y.obj).map_lift (y.lift f (Fin.tail p)) (p 0)
        have h₂ := y.map_lift f (Fin.tail p)
        have h₃ := (z y.obj).hom_lift (y.lift f (Fin.tail p)) (p 0)
        refine funext fun i ↦ ?_
        refine Fin.cases h₁ (fun j ↦ ?_) i
        change (G.map ((z y.obj).lift (y.lift f (Fin.tail p)) (p 0))).hom
          ((G.map (z y.obj).hom).hom (y.point j)) = p j.succ
        rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← Functor.map_comp, h₃]
        exact congrFun h₂ j
      uniq {T} f p k h₁ h₂ := by
        refine (z y.obj).uniq _ _ k (y.uniq _ _ _ ?_ ?_) ?_
        · rw [← Category.assoc, h₁]
        · refine funext fun i ↦ ?_
          have h := congrFun h₂ i.succ
          change (G.map ((z y.obj).hom ≫ k)).hom (y.point i) = p i.succ
          rw [Functor.map_comp, ← h]
          rfl
        · exact congrFun h₂ 0 }

namespace GModule

variable {e : C} (he : IsTerminal e)

/-- The group of global cochains of degree `n` is the group of sections of the module over the
object which represents `Gⁿ`. -/
noncomputable def globalCochainsEquiv (M : GModule.{t} O G) {n : ℕ}
    (z : UniversalPoint (groupPower G n) (op e)) :
    (internalMaps (groupPower G n) M.module).globalSectionsSubgroup ≃+ M.module.obj z.obj :=
  (globalSectionsEquiv he (internalMaps (groupPower G n) M.module)).trans
    (z.sectionsEquiv M.module)

include he in
/-- The complex of cochains of a sequence of modules is short exact as soon as the sequence is short
exact on the objects which represent the powers of `G`. -/
lemma shortExact_globalCochains_of_sections (S : ShortComplex (GModule.{t} O G))
    (z : ∀ n, UniversalPoint (groupPower G n) (op e))
    (hS : ∀ n, (S.map (sectionsFunctor (z n).obj)).ShortExact) :
    (S.map (globalCochainsFunctor O G)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hmap {M N : GModule.{t} O G} (α : M ⟶ N)
      (s : (internalMaps (groupPower G n) M.module).globalSectionsSubgroup) :
      globalCochainsEquiv he N (z n) (((PresheafOfModules.globalSections C O).map
        (internalMapsMap α.hom : internalMaps (groupPower G n) M.module ⟶ _)).hom s) =
        (α.hom.app (z n).obj).hom (globalCochainsEquiv he M (z n) s) := rfl
  refine { exact := (ShortComplex.ab_exact_iff _).mpr fun s hs ↦ ?_
           mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun s s' h ↦ ?_
           epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr fun s ↦ ?_ }
  · have hs' := (congrArg (globalCochainsEquiv he S.X₃ (z n)) hs).trans
      (map_zero (globalCochainsEquiv he S.X₃ (z n)))
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (hS n).exact
      (globalCochainsEquiv he S.X₂ (z n) s) ((hmap S.g s).symm.trans hs')
    refine ⟨(globalCochainsEquiv he S.X₁ (z n)).symm y,
      (globalCochainsEquiv he S.X₂ (z n)).injective ?_⟩
    exact ((hmap S.f _).trans (congrArg (S.f.hom.app (z n).obj).hom
      ((globalCochainsEquiv he S.X₁ (z n)).apply_symm_apply y))).trans hy
  · refine (globalCochainsEquiv he S.X₁ (z n)).injective ((hS n).ab_injective_f ?_)
    exact congrArg (globalCochainsEquiv he S.X₂ (z n)) h
  · obtain ⟨y, hy⟩ := (hS n).ab_surjective_g (globalCochainsEquiv he S.X₃ (z n) s)
    refine ⟨(globalCochainsEquiv he S.X₂ (z n)).symm y,
      (globalCochainsEquiv he S.X₃ (z n)).injective ?_⟩
    exact ((hmap S.g _).trans (congrArg (S.g.hom.app (z n).obj).hom
      ((globalCochainsEquiv he S.X₂ (z n)).apply_symm_apply y))).trans hy

include he in
/-- If cocycles over the final object are coboundaries, the complex of global cochains is exact. -/
lemma globalCochains_exactAt_of_forall (M : GModule.{t} O G) (n : ℕ)
    (h : ∀ φ : internalMapsSubgroup (groupPower G (n + 1)) M.module (op e),
      M.cochainsD (n + 1) (op e) φ = 0 → ∃ ψ, M.cochainsD n (op e) ψ = φ) :
    ((globalCochainsFunctor O G).obj M).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  have hd (k : ℕ) (s : (internalMaps (groupPower G k) M.module).globalSectionsSubgroup) :
      globalSectionsEquiv he (internalMaps (groupPower G (k + 1)) M.module)
        (((PresheafOfModules.globalSections C O).map (M.cochainsDHom k)).hom s) =
      M.cochainsD k (op e)
        (globalSectionsEquiv he (internalMaps (groupPower G k) M.module) s) := rfl
  have hf : (((globalCochainsFunctor O G).obj M).sc' n (n + 1) (n + 2)).f =
      (PresheafOfModules.globalSections C O).map (M.cochainsDHom n) :=
    congrArg (PresheafOfModules.globalSections C O).map (M.cochains_d n)
  have hg : (((globalCochainsFunctor O G).obj M).sc' n (n + 1) (n + 2)).g =
      (PresheafOfModules.globalSections C O).map (M.cochainsDHom (n + 1)) :=
    congrArg (PresheafOfModules.globalSections C O).map (M.cochains_d (n + 1))
  refine (ShortComplex.ab_exact_iff _).mpr fun s hs ↦ ?_
  have hs' : ((PresheafOfModules.globalSections C O).map (M.cochainsDHom (n + 1))).hom s = 0 :=
    (congr(($hg).hom s)).symm.trans hs
  obtain ⟨ψ, hψ⟩ := h
    (globalSectionsEquiv he (internalMaps (groupPower G (n + 1)) M.module) s)
    ((hd (n + 1) s).symm.trans ((congrArg
      (globalSectionsEquiv he (internalMaps (groupPower G (n + 2)) M.module)) hs').trans
        (map_zero _)))
  refine ⟨(globalSectionsEquiv he (internalMaps (groupPower G n) M.module)).symm ψ, ?_⟩
  refine (congr(($hf).hom _)).trans ?_
  refine (globalSectionsEquiv he (internalMaps (groupPower G (n + 1)) M.module)).injective ?_
  refine (hd n _).trans ?_
  exact (congrArg (M.cochainsD n (op e)) ((globalSectionsEquiv he
    (internalMaps (groupPower G n) M.module)).apply_symm_apply ψ)).trans hψ

/-- A module `E` whose sections over `S` are the maps from `G` to an `O`-module `P` over `S`, with
the action `(g • φ)(h) = φ (h * g)`. This is the coinduced module of `P`, possibly in another
universe. -/
structure IsCoind (E : GModule.{t} O G) (P : PresheafOfModules.{t'} O) where
  /-- The identification of the sections. -/
  equiv (S : Cᵒᵖ) : E.module.obj S ≃+ internalMapsSubgroup (groupSets G) P S
  equiv_restrict {S S' : Cᵒᵖ} (f : S ⟶ S') (x : E.module.obj S) :
    equiv S' (E.module.restrictₛₗ f x) = internalMapsSubgroup.restrict f (equiv S x)
  equiv_smul {S : Cᵒᵖ} (g : G.obj S) (x : E.module.obj S) :
    equiv S (g • x) = coindAct G P S g (equiv S x)

variable {E : GModule.{t} O G} {P : PresheafOfModules.{t'} O} (hE : IsCoind E P)

namespace IsCoind

/-- The identification of the cochains with values in `E` and in the coinduced module. -/
noncomputable def cochainsMap (n : ℕ) (S : Cᵒᵖ)
    (φ : internalMapsSubgroup (groupPower G n) E.module S) :
    internalMapsSubgroup (groupPower G n) (coind G P).module S :=
  ⟨fun T f g ↦ hE.equiv T (φ.1 T f g), fun _ T' f h g ↦
    (hE.equiv_restrict h (φ.1 _ f g)).symm.trans
      (congrArg (hE.equiv T') (internalMapsSubgroup.restrict_apply φ f h g))⟩

/-- The inverse of `cochainsMap`. -/
noncomputable def cochainsInv (n : ℕ) (S : Cᵒᵖ)
    (φ : internalMapsSubgroup (groupPower G n) (coind G P).module S) :
    internalMapsSubgroup (groupPower G n) E.module S :=
  ⟨fun T f g ↦ (hE.equiv T).symm (φ.1 T f g), fun T T' f h g ↦ (hE.equiv T').injective <|
    ((hE.equiv_restrict h _).trans (congrArg (internalMapsSubgroup.restrict h)
      ((hE.equiv T).apply_symm_apply (φ.1 T f g)))).trans
        ((internalMapsSubgroup.restrict_apply φ f h g).trans
          ((hE.equiv T').apply_symm_apply _).symm)⟩

lemma cochainsMap_cochainsInv (n : ℕ) (S : Cᵒᵖ)
    (φ : internalMapsSubgroup (groupPower G n) (coind G P).module S) :
    hE.cochainsMap n S (hE.cochainsInv n S φ) = φ :=
  internalMapsSubgroup.ext fun T _ _ ↦ (hE.equiv T).apply_symm_apply _

lemma cochainsMap_injective (n : ℕ) (S : Cᵒᵖ) : Function.Injective (hE.cochainsMap n S) :=
  fun _ _ h ↦ internalMapsSubgroup.ext fun T f g ↦ (hE.equiv T).injective
    congr(($h).1 T f g)

lemma cochainsMap_cochainsD (n : ℕ) (S : Cᵒᵖ)
    (φ : internalMapsSubgroup (groupPower G n) E.module S) :
    hE.cochainsMap (n + 1) S (E.cochainsD n S φ) =
      (coind G P).cochainsD n S (hE.cochainsMap n S φ) := by
  refine internalMapsSubgroup.ext fun T f g ↦ ?_
  exact (GroupCochain.d_map (A := E.module.obj T) (B := (coind G P).module.obj T)
    (hE.equiv T).toAddMonoidHom (fun g x ↦ hE.equiv_smul g x) (φ.1 T f) g).symm

include hE in
/-- The cocycles with values in `E` are coboundaries in positive degrees (SGA 3 I 5.2.2). -/
lemma exists_cochainsD_eq (n : ℕ) (S : Cᵒᵖ)
    (φ : internalMapsSubgroup (groupPower G (n + 1)) E.module S)
    (hφ : E.cochainsD (n + 1) S φ = 0) : ∃ ψ, E.cochainsD n S ψ = φ := by
  have h₁ := coindHomotopy_identity n (hE.cochainsMap (n + 1) S φ)
  have h₂ : (coind G P).cochainsD (n + 1) S (hE.cochainsMap (n + 1) S φ) = 0 := by
    rw [← cochainsMap_cochainsD, hφ]
    exact internalMapsSubgroup.ext fun T f g ↦ map_zero (hE.equiv T)
  rw [h₂, map_zero, add_zero] at h₁
  refine ⟨hE.cochainsInv n S (coindHomotopy n S (hE.cochainsMap (n + 1) S φ)), ?_⟩
  refine hE.cochainsMap_injective (n + 1) S ?_
  rw [cochainsMap_cochainsD, cochainsMap_cochainsInv, h₁]

end IsCoind

include he hE in
/-- The complex of global cochains of a coinduced module is exact in positive degrees
(SGA 3 I 5.2.2). -/
lemma globalCochains_exactAt_of_coind (n : ℕ) :
    ((globalCochainsFunctor O G).obj E).ExactAt (n + 1) :=
  globalCochains_exactAt_of_forall he E n fun φ hφ ↦ hE.exists_cochainsD_eq n (op e) φ hφ

end GModule

end CategoryTheory
