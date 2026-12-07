/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtQuasicoherent
import SGA.SGA2.ExposeVI.LocalCohomologyQuasicoherent
import SGA.SGA2.ExposeVI.ModuleLocallyClosedSheafExtLinear
import SGA.SGA2.ExposeVI.SupportedHomFlasque

/-!
# SGA 2, II.3 and VI.2.1 for locally closed supports

A locally closed `W` (an open `V` and a closed subset of `V`) has a closed hull `Y` in `X`, and
`W = Y - Y'` with `Y' = Y - V` closed. For a module `M` whose abelian sheaf is flasque the sequence
`0 → Γ_{Y'}(M) → Γ_Y(M) → Γ_W(M) → 0` is exact. Deriving it and using the closed case:

* `derivedModuleGammaLocallyClosed_isQuasicoherent` (II.3): the modules `ℋⁿ_W(G)` are
  quasi-coherent for `G` quasi-coherent;
* `locallyClosedSheafExt_isQuasicoherent` (VI.2.1): the modules `ℰxtⁿ_W(F, G)` are quasi-coherent
  for `F` coherent and `G` quasi-coherent,

on a locally noetherian scheme, for every locally closed `W`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (W : ExposeI.LocallyClosedIn X.toTopCat)

/-- The closed hull `Y` of `W`. -/
def locallyClosedHull : Closeds X := W.closedHull

/-- The open `V` in which `W` is closed. -/
def locallyClosedOpen : X.Opens := W.V

/-- The closed subset `Y' = Y - V`, where `Y` is the closed hull of `W` and `V` its open. -/
def locallyClosedBoundary : Closeds X :=
  ⟨(locallyClosedHull W : Set X) ∩ (locallyClosedOpen W : Set X)ᶜ,
    (locallyClosedHull W).isClosed.inter (locallyClosedOpen W).isOpen.isClosed_compl⟩

/-- `Γ_W`, as a functor on the modules of a scheme. -/
def schemeGammaWFunctor : X.Modules ⥤ X.Modules :=
  moduleGammaLocallyClosedSheafFunctor X.ringCatSheaf W

instance : (schemeGammaWFunctor W).Additive where
  map_add {_ _ f g} := (moduleGammaLocallyClosedSheafFunctor X.ringCatSheaf W).map_add
    (f := f) (g := g)

/-- The inclusion `Γ_{Y'} ⟶ Γ_Y`. -/
def gammaBoundaryInclusion :
    schemeGammaZFunctor (locallyClosedBoundary W) ⟶ schemeGammaZFunctor (locallyClosedHull W) where
  app M := ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun s := ⟨s.val, by
            let Y' := locallyClosedBoundary W
            let i : U.unop ⊓ (locallyClosedHull W).compl ⟶ U.unop ⊓ Y'.compl :=
              homOfLE (inf_le_inf_left _ fun x hx hx' => hx hx'.1)
            have hs : M.val.presheaf.map
                (homOfLE (inf_le_left : U.unop ⊓ Y'.compl ≤ U.unop)).op s.val = 0 := s.property
            change M.val.presheaf.map
              (homOfLE (inf_le_left : U.unop ⊓ (locallyClosedHull W).compl ≤ U.unop)).op s.val = 0
            have hc : M.val.presheaf.map
                (homOfLE (inf_le_left : U.unop ⊓ (locallyClosedHull W).compl ≤ U.unop)).op =
                M.val.presheaf.map (homOfLE (inf_le_left : U.unop ⊓ Y'.compl ≤ U.unop)).op ≫
                  M.val.presheaf.map i.op := by
              rw [← Functor.map_comp]; rfl
            rw [hc]
            exact (congrArg (M.val.presheaf.map i.op) hs).trans (map_zero _)⟩
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality _ _ _ := rfl }
    (fun _ _ _ => rfl)⟩
  naturality _ _ _ := rfl

/-- The restriction `Γ_Y ⟶ Γ_W`: on sections over `U`, restriction to `V ∩ U`. -/
def gammaHullRestriction : schemeGammaZFunctor (locallyClosedHull W) ⟶ schemeGammaWFunctor W where
  app M := ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (ExposeI.gammaZSectionsRestriction
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) (locallyClosedHull W)
          (homOfLE (inf_le_right : locallyClosedOpen W ⊓ U.unop ≤ U.unop)))
      naturality {U V} i := by
        ext s
        apply Subtype.ext
        change M.val.presheaf.map _ (M.val.presheaf.map _ s.val) =
          M.val.presheaf.map _ (M.val.presheaf.map _ s.val)
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]
        rfl }
    (fun U r s => Subtype.ext (M.val.map_smul _ r s.val))⟩
  naturality M N a := by
    ext U s
    apply Subtype.ext
    exact (PresheafOfModules.naturality_apply a.val (homOfLE (inf_le_right :
      locallyClosedOpen W ⊓ U ≤ U)).op s.val).symm

theorem gammaBoundary_comp :
    gammaBoundaryInclusion W ≫ gammaHullRestriction W = 0 := by
  ext M U s
  apply Subtype.ext
  change M.val.presheaf.map (homOfLE (inf_le_right : locallyClosedOpen W ⊓ U ≤ U)).op s.val = 0
  let i : locallyClosedOpen W ⊓ U ⟶ U ⊓ (locallyClosedBoundary W).compl :=
    homOfLE (le_inf inf_le_right fun x hx hx' => hx'.2 hx.1)
  have hs : M.val.presheaf.map
      (homOfLE (inf_le_left : U ⊓ (locallyClosedBoundary W).compl ≤ U)).op s.val = 0 := s.property
  have hc : M.val.presheaf.map (homOfLE (inf_le_right : locallyClosedOpen W ⊓ U ≤ U)).op =
      M.val.presheaf.map (homOfLE (inf_le_left : U ⊓ (locallyClosedBoundary W).compl ≤ U)).op ≫
        M.val.presheaf.map i.op := by
    rw [← Functor.map_comp]; rfl
  rw [hc]
  exact (congrArg (M.val.presheaf.map i.op) hs).trans (map_zero _)

/-- For `M` flasque, `0 → Γ_{Y'}(M) → Γ_Y(M) → Γ_W(M) → 0` is exact. -/
theorem gammaLocallyClosed_shortExact (M : X.Modules)
    (hM : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)) :
    (ShortComplex.mk (C := X.Modules) ((gammaBoundaryInclusion W).app M)
      ((gammaHullRestriction W).app M)
      (congrArg (fun a => a.app M) (gammaBoundary_comp W))).ShortExact := by
  refine module_shortExact_of_sections (R := X.ringCatSheaf)
    (ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) ((gammaBoundaryInclusion W).app M)
      ((gammaHullRestriction W).app M) (congrArg (fun a => a.app M) (gammaBoundary_comp W)))
    fun U => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ab_exact_iff]
    intro s hs
    refine ⟨⟨s.val, ?_⟩, rfl⟩
    -- `s` is zero on `V ∩ U` and on `U - Y`, which cover `U - Y'`
    have h1 : M.val.presheaf.map (homOfLE (inf_le_right : locallyClosedOpen W ⊓ U ≤ U)).op s.val =
        0 := congrArg Subtype.val hs
    have h2 : M.val.presheaf.map
        (homOfLE (inf_le_left : U ⊓ (locallyClosedHull W).compl ≤ U)).op s.val = 0 := s.property
    change M.val.presheaf.map
      (homOfLE (inf_le_left : U ⊓ (locallyClosedBoundary W).compl ≤ U)).op s.val = 0
    let i₁ : locallyClosedOpen W ⊓ U ⟶ U ⊓ (locallyClosedBoundary W).compl :=
      homOfLE (le_inf inf_le_right fun x hx hx' => hx'.2 hx.1)
    let i₂ : U ⊓ (locallyClosedHull W).compl ⟶ U ⊓ (locallyClosedBoundary W).compl :=
      homOfLE (inf_le_inf_left _ fun x hx hx' => hx hx'.1)
    refine TopCat.Sheaf.eq_of_locally_eq₂ ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) i₁ i₂
      ?_ _ 0 ?_ ?_
    · intro x hx
      by_cases hxV : x ∈ locallyClosedOpen W
      · exact Or.inl ⟨hxV, hx.1⟩
      · exact Or.inr ⟨hx.1, fun hxY => hx.2 ⟨hxY, hxV⟩⟩
    · rw [map_zero]
      refine Eq.trans ?_ h1
      exact (ConcreteCategory.congr_hom (M.val.presheaf.map_comp
        (homOfLE (inf_le_left : U ⊓ (locallyClosedBoundary W).compl ≤ U)).op i₁.op) s.val).symm
    · rw [map_zero]
      refine Eq.trans ?_ h2
      exact (ConcreteCategory.congr_hom (M.val.presheaf.map_comp
        (homOfLE (inf_le_left : U ⊓ (locallyClosedBoundary W).compl ≤ U)).op i₂.op) s.val).symm
  · refine (AddCommGrpCat.mono_iff_injective _).mpr fun s t h => ?_
    have h' := congrArg (fun z : ExposeI.gammaZSections
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) (locallyClosedHull W) U => z.val) h
    exact Subtype.ext h'
  · refine (AddCommGrpCat.epi_iff_surjective _).mpr ?_
    exact gammaZSectionsRestriction_surjective_of_isFlasque _ _ _

section Derived

variable (H : X.Modules ⥤ X.Modules) [H.Additive]

/-- The complex of functors `Γ_{Y'} H → Γ_Y H → Γ_W H`. -/
def gammaLocallyClosedSequence : ShortComplex (X.Modules ⥤ X.Modules) :=
  ShortComplex.mk (X₁ := H ⋙ schemeGammaZFunctor (locallyClosedBoundary W))
    (X₂ := H ⋙ schemeGammaZFunctor (locallyClosedHull W)) (X₃ := H ⋙ schemeGammaWFunctor W)
    (Functor.whiskerLeft H (gammaBoundaryInclusion W))
    (Functor.whiskerLeft H (gammaHullRestriction W)) (by
      ext M : 2
      exact congrArg (fun a => a.app (H.obj M)) (gammaBoundary_comp W))

instance : (gammaLocallyClosedSequence W H).X₁.Additive :=
  inferInstanceAs (H ⋙ schemeGammaZFunctor (locallyClosedBoundary W)).Additive

instance : (gammaLocallyClosedSequence W H).X₂.Additive :=
  inferInstanceAs (H ⋙ schemeGammaZFunctor (locallyClosedHull W)).Additive

instance : (gammaLocallyClosedSequence W H).X₃.Additive :=
  inferInstanceAs (H ⋙ schemeGammaWFunctor W).Additive

/-- Quasi-coherent modules are closed under kernels, cokernels and extensions. -/
theorem closedUnderSequences_isQuasicoherent (X : Scheme.{u}) :
    ClosedUnderSequences (D := X.Modules) (fun M => M.IsQuasicoherent) := by
  let Q : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have hQ : Q.IsWeakSerreClass :=
    Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerreClass X
  exact
    { zero := fun _ hA => Q.prop_of_isZero hA
      of_iso := fun e h => Q.prop_of_iso e h
      kernel := fun f hA hB => Q.prop_kernel f hA hB
      cokernel := fun f hA hB => Q.prop_cokernel f hA hB
      extension := fun hS h₁ h₃ => Q.prop_X₂_of_shortExact hS h₁ h₃ }

/-- If the derived functors of `Γ_Z H` are quasi-coherent at `G` for closed `Z`, so are those of
`Γ_W H` for locally closed `W`, when `H` sends injective modules to flasque ones. -/
theorem rightDerived_gammaW_isQuasicoherent
    (hH : ∀ (I : X.Modules) [Injective I],
      TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj (H.obj I)))
    (G : X.Modules) (hq : ∀ (Z : Closeds X) (n : ℕ),
      (((H ⋙ schemeGammaZFunctor Z).rightDerived n).obj G).IsQuasicoherent) (n : ℕ) :
    (((H ⋙ schemeGammaWFunctor W).rightDerived n).obj G).IsQuasicoherent := by
  have hS : ∀ (I : X.Modules) [Injective I], ((gammaLocallyClosedSequence W H).map
      ((evaluation X.Modules X.Modules).obj I)).ShortExact := fun I _ =>
    gammaLocallyClosed_shortExact W (H.obj I) (hH I)
  obtain ⟨w₂, e₂⟩ := rightDerived_exact₂ (gammaLocallyClosedSequence W H) hS G n
  obtain ⟨w₃, e₃⟩ := rightDerived_exact₃ (gammaLocallyClosedSequence W H) hS G n
  obtain ⟨w₁, e₁⟩ := rightDerived_exact₁ (gammaLocallyClosedSequence W H) hS G n
  exact (closedUnderSequences_isQuasicoherent X).mid _ _ _ _ w₂ w₃ w₁ e₂ e₃ e₁
    (hq (locallyClosedBoundary W) n) (hq (locallyClosedHull W) n)
    (hq (locallyClosedBoundary W) (n + 1)) (hq (locallyClosedHull W) (n + 1))

variable [IsLocallyNoetherian X]

/-- **II.3**: on a locally noetherian scheme, the modules `ℋⁿ_W(G)` are quasi-coherent for every
locally closed `W` and quasi-coherent `G`. -/
theorem derivedModuleGammaLocallyClosed_isQuasicoherent (G : X.Modules) [G.IsQuasicoherent]
    (n : ℕ) : (((schemeGammaWFunctor W).rightDerived n).obj G).IsQuasicoherent := by
  have h := rightDerived_gammaW_isQuasicoherent W (𝟭 X.Modules)
    (fun I hI => by
      have : Injective (C := SheafOfModules.{u} X.ringCatSheaf) I := hI
      exact ExposeV.moduleIsFlasque_of_injective X.ringCatSheaf I) G
    (fun Z m => (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((ExposeI.rightDerivedFunctorIso (Functor.leftUnitor (schemeGammaZFunctor Z)) m).app G).symm
      (schemeLocalCohomology_isQuasicoherent_of_isLocallyNoetherian Z G m)) n
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((ExposeI.rightDerivedFunctorIso (Functor.leftUnitor (schemeGammaWFunctor W)) n).app G) h

/-- **SGA 2 VI.2.1**: on a locally noetherian scheme, `ℰxtⁿ_W(F, G)` is quasi-coherent for every
locally closed `W`, `F` coherent and `G` quasi-coherent. -/
theorem locallyClosedSheafExt_isQuasicoherent (F G : X.Modules) [F.IsFinitePresentation]
    [G.IsQuasicoherent] (n : ℕ) :
    (((schemeHomFunctor F ⋙ schemeGammaWFunctor W).rightDerived n).obj G).IsQuasicoherent :=
  rightDerived_gammaW_isQuasicoherent W (schemeHomFunctor F)
    (fun I hI => by
      have : Injective (C := SheafOfModules.{u} X.ringCatSheaf) I := hI
      exact moduleSheafHomAb_isFlasque_of_injective X.ringCatSheaf F I) G
    (fun Z m => schemeClosedExt_isQuasicoherent F G Z m) n

omit [IsLocallyNoetherian X] in
/-- The functor in `locallyClosedSheafExt_isQuasicoherent` is the module-valued `ℰxtⁿ_W(F, -)` of
VI.1.1. -/
theorem locallyClosedSheafExt_eq (F : X.Modules) (n : ℕ) :
    (schemeHomFunctor F ⋙ schemeGammaWFunctor W).rightDerived n =
      moduleLocallyClosedSheafExtLinearFunctor X.sheaf F W n := rfl

end Derived

end SGA.SGA2.ExposeVI
