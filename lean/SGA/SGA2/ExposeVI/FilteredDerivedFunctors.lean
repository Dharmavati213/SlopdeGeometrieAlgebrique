/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.CohomologicalFunctors
import SGA.SGA2.ExposeI.RightDerivedFunctorSequence
import SGA.SGA2.ExposeI.RightDerivedPostcomposition
import SGA.SGA2.ExposeI.RightDerivedZeroNaturality
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Derived functors of a system of functors

Let `Φ : J ⥤ C ⥤ D` be a system of additive functors. Its derived functors form systems
`j ↦ Rⁿ(Φ j)(G)` (`derivedSystem`). Let `Φ → T → Ψ` be a sequence of systems, with `T` constant, that is short exact
at all injective objects. If colimits over `J` are exact in `D` and the colimits of the systems `Rⁿ(Ψ j)(G)` are zero,
then `Rⁿ T(G)` is the colimit of the system `Rⁿ(Φ j)(G)` (`isColimitDerivedCocone`).

This is used in SGA 2 II.6 and VI.2.3.
-/

noncomputable section

universe w

open CategoryTheory Limits HomologicalComplex
open CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeVI

section FunctorCategory

variable {J : Type w} [SmallCategory J] {D : Type*} [Category D] [Abelian D]

/-- A short complex of functors is exact if it is exact at each object. -/
theorem exact_of_forall_evaluation (S : ShortComplex (J ⥤ D))
    (h : ∀ j, (S.map ((evaluation J D).obj j)).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  refine Functor.isZero _ fun j => ?_
  exact ((S.map ((evaluation J D).obj j)).exact_iff_isZero_homology.mp (h j)).of_iso
    (S.mapHomologyIso ((evaluation J D).obj j)).symm

/-- A short complex of functors is short exact if it is short exact at each object. -/
theorem shortExact_of_forall_evaluation (S : ShortComplex (J ⥤ D))
    (h : ∀ j, (S.map ((evaluation J D).obj j)).ShortExact) : S.ShortExact where
  exact := exact_of_forall_evaluation S fun j => (h j).exact
  mono_f := by
    have : ∀ j, Mono (S.f.app j) := fun j => (h j).mono_f
    exact NatTrans.mono_of_mono_app _
  epi_g := by
    have : ∀ j, Epi (S.g.app j) := fun j => (h j).epi_g
    exact NatTrans.epi_of_epi_app _

end FunctorCategory

section Postcompose

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]

/-- `Rⁿ(F ⋙ G) ≅ RⁿF ⋙ G` is natural in `F`. -/
theorem rightDerivedPostcomposeIso_naturality_left {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    (α : F ⟶ F') (G : D ⥤ E) [G.Additive] [G.PreservesHomology] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerRight α G) n).app X ≫
        (ExposeI.rightDerivedPostcomposeIso F' G n).hom.app X =
      (ExposeI.rightDerivedPostcomposeIso F G n).hom.app X ≫
        G.map ((NatTrans.rightDerived α n).app X) := by
  let I := injectiveResolution X
  change (NatTrans.rightDerived (whiskerRight α G) n).app X ≫
      (I.isoRightDerivedObj (F' ⋙ G) n).hom ≫
        (ExposeI.complexHomologyMapIso G (ComplexShape.up ℕ)
          ((F'.mapHomologicalComplex _).obj I.cocomplex) n).hom ≫
        G.map (I.isoRightDerivedObj F' n).inv =
    ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        (ExposeI.complexHomologyMapIso G (ComplexShape.up ℕ)
          ((F.mapHomologicalComplex _).obj I.cocomplex) n).hom ≫
        G.map (I.isoRightDerivedObj F n).inv) ≫ _
  rw [ExposeI.rightDerived_natTrans_comp_resolutionIso_assoc, Category.assoc, Category.assoc,
    ← G.map_comp]
  have h1 : (I.isoRightDerivedObj F n).inv ≫ (NatTrans.rightDerived α n).app X =
      homologyMap ((α.mapHomologicalComplex _).app I.cocomplex) n ≫
        (I.isoRightDerivedObj F' n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ExposeI.rightDerived_natTrans_comp_resolutionIso,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h1, G.map_comp, ← ExposeI.complexHomologyMapIso_hom_naturality_assoc]
  rfl

/-- `Rⁿ(F ⋙ G) ≅ RⁿF ⋙ G` is natural in `G`. -/
theorem rightDerivedPostcomposeIso_naturality_right (F : C ⥤ D) [F.Additive] {G G' : D ⥤ E}
    [G.Additive] [G.PreservesHomology] [G'.Additive] [G'.PreservesHomology] (β : G ⟶ G') (n : ℕ)
    (X : C) :
    (NatTrans.rightDerived (whiskerLeft F β) n).app X ≫
        (ExposeI.rightDerivedPostcomposeIso F G' n).hom.app X =
      (ExposeI.rightDerivedPostcomposeIso F G n).hom.app X ≫
        β.app ((F.rightDerived n).obj X) := by
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  change (NatTrans.rightDerived (whiskerLeft F β) n).app X ≫
      (I.isoRightDerivedObj (F ⋙ G') n).hom ≫
        (ExposeI.complexHomologyMapIso G' (ComplexShape.up ℕ) K n).hom ≫
        G'.map (I.isoRightDerivedObj F n).inv =
    ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        (ExposeI.complexHomologyMapIso G (ComplexShape.up ℕ) K n).hom ≫
        G.map (I.isoRightDerivedObj F n).inv) ≫ _
  rw [ExposeI.rightDerived_natTrans_comp_resolutionIso_assoc, Category.assoc, Category.assoc,
    β.naturality]
  have h2 : homologyMap ((β.mapHomologicalComplex (ComplexShape.up ℕ)).app K) n ≫
      (ExposeI.complexHomologyMapIso G' (ComplexShape.up ℕ) K n).hom =
      (ExposeI.complexHomologyMapIso G (ComplexShape.up ℕ) K n).hom ≫ β.app (K.homology n) := by
    have h := NatTrans.app_homology β (K.sc n)
    change _ = _ ≫ β.app (K.sc n).homology
    rw [h]
    change _ = ((K.sc n).mapHomologyIso G).hom ≫ ((K.sc n).mapHomologyIso G).inv ≫ _
    rw [Iso.hom_inv_id_assoc]
    rfl
  have h3 := reassoc_of% h2
  exact congrArg (fun k => (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ k) (h3 _)

end Postcompose

section System

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [EnoughInjectives C]
  {J : Type w} [SmallCategory J]

instance additive_flip (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive] : Φ.flip.Additive where
  map_add := NatTrans.ext (funext fun j => (Φ.obj j).map_add)

/-- The system `j ↦ Rⁿ(Φ j)(G)`. -/
def derivedSystem (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive] (n : ℕ) (G : C) : J ⥤ D where
  obj j := ((Φ.obj j).rightDerived n).obj G
  map a := (NatTrans.rightDerived (Φ.map a) n).app G
  map_id j := by
    rw [Φ.map_id, NatTrans.rightDerived_id]
    rfl
  map_comp a b := by
    rw [Φ.map_comp, NatTrans.rightDerived_comp]
    rfl

variable (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive]

/-- The system of derived functors is the derived functor of `G ↦ (j ↦ Φ j G)`. -/
def derivedSystemIso (n : ℕ) (G : C) : (Φ.flip.rightDerived n).obj G ≅ derivedSystem Φ n G :=
  NatIso.ofComponents
    (fun j => ((ExposeI.rightDerivedPostcomposeIso Φ.flip ((evaluation J D).obj j) n).app G).symm)
    (fun {j j'} a => by
      have h := rightDerivedPostcomposeIso_naturality_right Φ.flip ((evaluation J D).map a) n G
      change ((Φ.flip.rightDerived n).obj G).map a ≫
          (ExposeI.rightDerivedPostcomposeIso Φ.flip ((evaluation J D).obj j') n).inv.app G =
        (ExposeI.rightDerivedPostcomposeIso Φ.flip ((evaluation J D).obj j) n).inv.app G ≫
          (NatTrans.rightDerived (Φ.map a) n).app G
      rw [← cancel_epi ((ExposeI.rightDerivedPostcomposeIso Φ.flip
        ((evaluation J D).obj j) n).hom.app G), Iso.hom_inv_id_app_assoc]
      have h' := h =≫ (ExposeI.rightDerivedPostcomposeIso Φ.flip
        ((evaluation J D).obj j') n).inv.app G
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h'
      refine h'.symm.trans ?_
      exact Category.comp_id _)

/-- A map of systems gives a map of the derived systems. -/
def derivedSystemMap {Φ Φ' : J ⥤ C ⥤ D} [∀ j, (Φ.obj j).Additive] [∀ j, (Φ'.obj j).Additive]
    (α : Φ ⟶ Φ') (n : ℕ) (G : C) : derivedSystem Φ n G ⟶ derivedSystem Φ' n G where
  app j := (NatTrans.rightDerived (α.app j) n).app G
  naturality j j' a := by
    change (NatTrans.rightDerived (Φ.map a) n).app G ≫ (NatTrans.rightDerived (α.app j') n).app G =
      (NatTrans.rightDerived (α.app j) n).app G ≫ (NatTrans.rightDerived (Φ'.map a) n).app G
    rw [← NatTrans.comp_app, ← NatTrans.rightDerived_comp, α.naturality, NatTrans.rightDerived_comp,
      NatTrans.comp_app]

/-- The identification `derivedSystemIso` is natural in the system. -/
theorem derivedSystemIso_hom_naturality {Φ Φ' : J ⥤ C ⥤ D} [∀ j, (Φ.obj j).Additive]
    [∀ j, (Φ'.obj j).Additive] (α : Φ ⟶ Φ') (n : ℕ) (G : C) :
    (NatTrans.rightDerived (F := Φ.flip) (G := Φ'.flip) ((flipFunctor J C D).map α) n).app G ≫
        (derivedSystemIso Φ' n G).hom =
      (derivedSystemIso Φ n G).hom ≫ derivedSystemMap α n G := by
  refine NatTrans.ext (funext fun j => ?_)
  let ev := (evaluation J D).obj j
  have h := rightDerivedPostcomposeIso_naturality_left (F := Φ.flip) (F' := Φ'.flip)
    ((flipFunctor J C D).map α) ev n G
  change ev.map ((NatTrans.rightDerived (F := Φ.flip) (G := Φ'.flip)
      ((flipFunctor J C D).map α) n).app G) ≫
        (ExposeI.rightDerivedPostcomposeIso Φ'.flip ev n).inv.app G =
      (ExposeI.rightDerivedPostcomposeIso Φ.flip ev n).inv.app G ≫
        (NatTrans.rightDerived (α.app j) n).app G
  rw [← cancel_epi ((ExposeI.rightDerivedPostcomposeIso Φ.flip ev n).hom.app G),
    Iso.hom_inv_id_app_assoc]
  have h' := h =≫ (ExposeI.rightDerivedPostcomposeIso Φ'.flip ev n).inv.app G
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h'
  refine h'.symm.trans ?_
  exact Category.comp_id _

variable (S : ShortComplex (J ⥤ C ⥤ D)) [∀ j, (S.X₁.obj j).Additive] [∀ j, (S.X₂.obj j).Additive]
  [∀ j, (S.X₃.obj j).Additive]

/-- A short complex of systems, as a short complex of functors to systems. -/
def flipShortComplex : ShortComplex (C ⥤ J ⥤ D) :=
  ShortComplex.mk (X₁ := S.X₁.flip) (X₂ := S.X₂.flip) (X₃ := S.X₃.flip)
    ((flipFunctor J C D).map S.f) ((flipFunctor J C D).map S.g) (by
      rw [← Functor.map_comp, S.zero]
      rfl)

instance : (flipShortComplex S).X₁.Additive := inferInstanceAs S.X₁.flip.Additive

instance : (flipShortComplex S).X₂.Additive := inferInstanceAs S.X₂.flip.Additive

instance : (flipShortComplex S).X₃.Additive := inferInstanceAs S.X₃.flip.Additive

variable (hS : ∀ (j : J) (I : C) [Injective I],
  ((S.map ((evaluation J (C ⥤ D)).obj j)).map ((evaluation C D).obj I)).ShortExact)

include hS in
theorem flipShortComplex_shortExact (I : C) [Injective I] :
    ((flipShortComplex S).map ((evaluation C (J ⥤ D)).obj I)).ShortExact :=
  shortExact_of_forall_evaluation _ fun j => hS j I

variable [HasColimitsOfShape J D] [HasExactColimitsOfShape J D]

include hS in
/-- Let `0 → Φ → Φ' → Φ'' → 0` be a sequence of systems that is short exact at the injective objects. If the colimits
of the systems `Rⁿ(Φ'' j)(G)` are zero, then the systems `Rⁿ(Φ j)(G)` and `Rⁿ(Φ' j)(G)` have the same colimit. -/
theorem isIso_colim_map_derivedSystemMap (G : C) (hG : ∀ n, IsZero (colimit (derivedSystem S.X₃ n G)))
    (n : ℕ) : IsIso (colim.map (derivedSystemMap S.f n G)) := by
  have : PreservesFiniteLimits (colim (J := J) (C := D)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have : PreservesFiniteColimits (colim (J := J) (C := D)) := inferInstance
  have : (colim (J := J) (C := D)).Additive := Functor.additive_of_preserves_binary_products _
  have : (colim (J := J) (C := D)).PreservesHomology := Functor.preservesHomologyOfExact _
  let T := flipShortComplex S
  have hT : ∀ (I : C) [Injective I], (T.map ((evaluation C (J ⥤ D)).obj I)).ShortExact :=
    fun I _ => flipShortComplex_shortExact S hS I
  have hzero : ∀ m, IsZero (colim.obj ((T.X₃.rightDerived m).obj G)) := fun m =>
    (hG m).of_iso (colim.mapIso (derivedSystemIso S.X₃ m G))
  have hepi : Epi (colim.map ((T.f.rightDerived n).app G)) := by
    have h := (ExposeI.rightDerivedFunctorSequence_exact₂ T hT G n).exact 0
    exact (h.map colim).epi_f ((hzero n).eq_of_tgt _ _)
  have hmono : Mono (colim.map ((T.f.rightDerived n).app G)) := by
    cases n with
    | zero =>
      have := ExposeI.rightDerivedFunctorSequence_zero_mono T hT G
      infer_instance
    | succ m =>
      have h := (ExposeI.rightDerivedFunctorSequence_exact₁ T hT G m).exact 0
      exact (h.map colim).mono_g ((hzero m).eq_of_src _ _)
  have hiso : IsIso (colim.map ((T.f.rightDerived n).app G)) := isIso_of_mono_of_epi _
  have hnat := congrArg colim.map (derivedSystemIso_hom_naturality S.f n G)
  rw [colim.map_comp, colim.map_comp] at hnat
  have h1 : IsIso (colim.map (derivedSystemIso S.X₁ n G).hom) := inferInstance
  have h2 : IsIso (colim.map (derivedSystemIso S.X₂ n G).hom) := inferInstance
  have h3 : IsIso (colim.map (derivedSystemIso S.X₁ n G).hom ≫ colim.map (derivedSystemMap S.f n G)) := by
    rw [← hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiso h2
  exact IsIso.of_isIso_comp_left (colim.map (derivedSystemIso S.X₁ n G).hom) _

end System

section Cocone

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [EnoughInjectives C]
  {J : Type w} [SmallCategory J]
  (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive] (T : C ⥤ D) [T.Additive]
  (Ψ : J ⥤ C ⥤ D) [∀ j, (Ψ.obj j).Additive]
  (ι : Φ ⟶ (Functor.const J).obj T) (π : (Functor.const J).obj T ⟶ Ψ)

instance additive_const_obj (j : J) : (((Functor.const J).obj T).obj j).Additive :=
  inferInstanceAs T.Additive

/-- The derived system of a constant system is constant. -/
def derivedSystemConstIso (n : ℕ) (G : C) :
    derivedSystem ((Functor.const J).obj T) n G ≅ (Functor.const J).obj ((T.rightDerived n).obj G) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    change (NatTrans.rightDerived (𝟙 T) n).app G ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [NatTrans.rightDerived_id]
    rfl)

/-- The cocone `Rⁿ(Φ j)(G) → RⁿT(G)` given by a system of maps `Φ j → T`. -/
def derivedCocone (n : ℕ) (G : C) : Cocone (derivedSystem Φ n G) where
  pt := (T.rightDerived n).obj G
  ι := derivedSystemMap ι n G ≫ (derivedSystemConstIso T n G).hom

theorem derivedCocone_ι_app (n : ℕ) (G : C) (j : J) :
    (derivedCocone Φ T ι n G).ι.app j = (NatTrans.rightDerived (ι.app j) n).app G :=
  Category.comp_id _

variable {Φ T Ψ ι π}

/-- Let `0 → Φ → T → Ψ → 0` be a sequence of systems, `T` constant, that is short exact at the injective objects. If
the colimits of the systems `Rⁿ(Ψ j)(G)` are zero, then `RⁿT(G)` is the colimit of the system `Rⁿ(Φ j)(G)`. -/
def isColimitDerivedCocone [IsConnected J] [HasColimitsOfShape J D] [HasExactColimitsOfShape J D]
    (w : ι ≫ π = 0)
    (hS : ∀ (j : J) (I : C) [Injective I],
      (((ShortComplex.mk ι π w).map ((evaluation J (C ⥤ D)).obj j)).map
        ((evaluation C D).obj I)).ShortExact)
    (G : C) (hG : ∀ n, IsZero (colimit (derivedSystem Ψ n G))) (n : ℕ) :
    IsColimit (derivedCocone Φ T ι n G) := by
  have h1 : IsIso (colim.map (derivedSystemMap ι n G)) :=
    isIso_colim_map_derivedSystemMap (ShortComplex.mk ι π w) hS G hG n
  have : IsIso (colimMap (derivedCocone Φ T ι n G).ι) := by
    change IsIso (colim.map (derivedSystemMap ι n G ≫ (derivedSystemConstIso T n G).hom))
    rw [colim.map_comp]
    infer_instance
  exact Cocone.isColimitOfIsIsoColimMapι _

end Cocone

section Shift

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [EnoughInjectives C]

/-- Shift of degree: if `RⁱT` is zero at the quotient and `Rⁱ⁺¹T` is zero in the middle of a short exact sequence, then
`Rⁱ⁺¹T` is zero at the subobject. -/
theorem isZero_rightDerived_succ_of_shortExact (T : C ⥤ D) [T.Additive] {S : ShortComplex C}
    (hS : S.ShortExact) (i : ℕ) (h₃ : IsZero ((T.rightDerived i).obj S.X₃))
    (h₂ : IsZero ((T.rightDerived (i + 1)).obj S.X₂)) : IsZero ((T.rightDerived (i + 1)).obj S.X₁) :=
  ((ExposeI.derivedDeltaFunctor T).exact_δ₂ hS i).isZero_of_both_zeros
    (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)

variable {J : Type w} [SmallCategory J] [HasColimitsOfShape J D] [HasExactColimitsOfShape J D]
  (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive]

/-- In degree `0` the system of derived functors of left exact functors is the system itself. -/
def derivedSystemZeroIso [∀ j, PreservesFiniteLimits (Φ.obj j)] (G : C) :
    derivedSystem Φ 0 G ≅ Φ.flip.obj G :=
  NatIso.ofComponents (fun j => (Φ.obj j).rightDerivedZeroIsoSelf.app G)
    (fun a => ExposeI.rightDerivedZeroIsoSelf_natTrans (Φ.map a) G)

/-- The limit of the systems `Rⁱ(Φ j)(G)` is the derived functor of the limit of the functors `Φ j`. -/
theorem nonempty_rightDerived_colim_iso (i : ℕ) (G : C) :
    haveI : PreservesFiniteLimits (colim (J := J) (C := D)) :=
      HasExactColimitsOfShape.preservesFiniteLimits
    haveI : (colim (J := J) (C := D)).Additive := Functor.additive_of_preserves_binary_products _
    Nonempty (((Φ.flip ⋙ colim).rightDerived i).obj G ≅ colimit (derivedSystem Φ i G)) := by
  have : PreservesFiniteLimits (colim (J := J) (C := D)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have : (colim (J := J) (C := D)).Additive := Functor.additive_of_preserves_binary_products _
  have : (colim (J := J) (C := D)).PreservesHomology := Functor.preservesHomologyOfExact _
  exact ⟨(ExposeI.rightDerivedPostcomposeIso Φ.flip colim i).app G ≪≫
    colim.mapIso (derivedSystemIso Φ i G)⟩

/-- Let `P` be a class of objects `G` with `lim Φ j G = 0`. Suppose that each `G` in `P` embeds in an object `E` with
`Rⁱ(Φ j)(E) = 0` for `i > 0`, such that the quotient is in `P`. Then `lim Rⁱ(Φ j)(G) = 0` for all `i`. -/
theorem isZero_colimit_derivedSystem_of_shift [∀ j, PreservesFiniteLimits (Φ.obj j)]
    (P : ObjectProperty C) (hP : ∀ G, P G → IsZero (colimit (Φ.flip.obj G)))
    (hshift : ∀ G, P G → ∃ S : ShortComplex C, S.X₁ = G ∧ S.ShortExact ∧ P S.X₃ ∧
      ∀ (j : J) (i : ℕ), IsZero (((Φ.obj j).rightDerived (i + 1)).obj S.X₂)) (i : ℕ) :
    ∀ G, P G → IsZero (colimit (derivedSystem Φ i G)) := by
  have : PreservesFiniteLimits (colim (J := J) (C := D)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have : (colim (J := J) (C := D)).Additive := Functor.additive_of_preserves_binary_products _
  induction i with
  | zero => exact fun G hG => (hP G hG).of_iso (HasColimit.isoOfNatIso (derivedSystemZeroIso Φ G))
  | succ i ih =>
    intro G hG
    obtain ⟨S, rfl, hS, hS₃, hE⟩ := hshift G hG
    obtain ⟨e₁⟩ := nonempty_rightDerived_colim_iso Φ (i + 1) S.X₁
    obtain ⟨e₂⟩ := nonempty_rightDerived_colim_iso Φ (i + 1) S.X₂
    obtain ⟨e₃⟩ := nonempty_rightDerived_colim_iso Φ i S.X₃
    have h₂ : IsZero (colimit (derivedSystem Φ (i + 1) S.X₂)) :=
      colim.map_isZero (Functor.isZero _ fun j => hE j i)
    exact (isZero_rightDerived_succ_of_shortExact (Φ.flip ⋙ colim) hS i ((ih _ hS₃).of_iso e₃)
      (h₂.of_iso e₂)).of_iso e₁.symm

end Shift

end SGA.SGA2.ExposeVI
