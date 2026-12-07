/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.NestedSupportedSections
import SGA.SGA2.ExposeVI.GlobalSupportedExtAffine
import SGA.SGA2.ExposeVI.SupportedExtColimitGlobal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToSheafColimits
import StacksFrontier.Topology.Sheaves.Cohomology.FilteredColimits.SectionsOverAQuasiCompactOpen

/-!
# SGA 2, II.7 and VI.2.3 b): the groups `Extⁱ_Y(X; JⁿF, G)` vanish in the limit

Let `X` be a noetherian scheme, and let `K_n` be a system as in `isZero_colimit_derivedSystem`. The limit over `n` of the
sheaves `ℰxtⁱ_Z(K_n, G)` is zero for quasi-coherent `G`. This file shows the same for the global groups
`Extⁱ_Z(X; K_n, G)` (`isZero_colimit_globalSystem`).

On a noetherian space, sections commute with limits of sequences of sheaves, and a limit of flasque sheaves is flasque. So
global sections can be taken of the limit of the sheaves `ℋom(K_n, Γ_Z I)`, where `I` is an injective resolution of `G`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Sections

variable (X : TopCat.{u}) [NoetherianSpace X]

/-- On a noetherian space, sections over an open set commute with limits of sequences of sheaves. -/
theorem preservesColimitsOfShape_nat_sections (U : Opens X) :
    PreservesColimitsOfShape ℕ
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) := by
  have : IsFiltered (AsSmall.{u} ℕ) := IsFiltered.of_equivalence AsSmall.equiv
  have h : PreservesColimitsOfShape (AsSmall.{u} ℕ)
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) :=
    Stacks.Cohomology.Sections.preservesColimitsOfShape_sheafSections_of_isCompact
      inferInstance inferInstance U (NoetherianSpace.isCompact _)
  let S := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)
  let e : (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U) ≅ S := Iso.refl _
  have h' : PreservesColimitsOfShape (AsSmall.{u} ℕ) S := preservesColimitsOfShape_of_natIso e
  exact preservesColimitsOfShape_of_equiv (AsSmall.equiv.{0, 0, u} (C := ℕ)).symm S

/-- On a noetherian space, the limit of a sequence of flasque sheaves is flasque. -/
theorem isFlasque_colimit_nat (E : ℕ ⥤ TopCat.Sheaf AddCommGrpCat.{u} X)
    (hE : ∀ n, TopCat.Sheaf.IsFlasque (E.obj n)) : TopCat.Sheaf.IsFlasque (colimit E) := by
  refine ⟨fun {U V} i => (AddCommGrpCat.epi_iff_surjective _).mpr fun t => ?_⟩
  have := preservesColimitsOfShape_nat_sections X V.unop
  let S := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V.unop)
  have hforget : PreservesColimitsOfShape ℕ (forget AddCommGrpCat.{u}) :=
    haveI : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
      preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, 0} _
    inferInstance
  obtain ⟨n, s, hs⟩ := Concrete.isColimit_exists_rep (E ⋙ S)
    (isColimitOfPreserves S (colimit.isColimit E)) t
  have := (hE n).epi i
  obtain ⟨s', rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((E.obj n).1.map i)).mp inferInstance s
  refine ⟨(colimit.ι E n).hom.app U s', ?_⟩
  rw [← hs]
  exact (ConcreteCategory.congr_hom ((colimit.ι E n).hom.naturality i) s').symm

end Sections

section Space

variable (Y : TopCat.{u})

/-- The global sections of abelian sheaves. -/
def abGlobalSections : TopCat.Sheaf AddCommGrpCat.{u} Y ⥤ AddCommGrpCat.{u} :=
  ExposeI.globalSectionsFunctor Y

/-- Sections with support in the whole space are sections. -/
def gammaZTopIso : ExposeI.gammaZSectionsFunctor (X := Y) ⊤ ⊤ ≅ abGlobalSections Y :=
  NatIso.ofComponents
    (fun F => AddEquiv.toAddCommGrpIso
      ((AddEquiv.addSubgroupCongr (ExposeI.gammaZSections_top F ⊤)).trans AddSubgroup.topEquiv))
    (fun f => by ext s; rfl)

instance : (abGlobalSections Y).Additive where
  map_add := rfl

instance : PreservesFiniteLimits (abGlobalSections Y) :=
  preservesFiniteLimits_of_natIso (gammaZTopIso Y)

/-- A flasque sheaf has no higher cohomology. -/
theorem isZero_abGlobalSections_rightDerived_of_isFlasque (F : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (hF : TopCat.Sheaf.IsFlasque F) (n : ℕ) :
    IsZero (((abGlobalSections Y).rightDerived (n + 1)).obj F) :=
  (ExposeI.derivedGammaZSections_isZero_of_isFlasque ⊤ ⊤ F n).of_iso
    ((ExposeI.rightDerivedFunctorIso (gammaZTopIso Y) (n + 1)).symm.app F)

end Space

section Global

variable (X : Scheme.{u})

/-- The global sections of modules, as a functor to abelian groups. -/
def moduleGlobalSections : X.Modules ⥤ AddCommGrpCat.{u} :=
  schemeForget X ⋙ abGlobalSections X

instance : (moduleGlobalSections X).Additive := by
  dsimp only [moduleGlobalSections]; infer_instance

instance : PreservesFiniteLimits (moduleGlobalSections X) := by
  dsimp only [moduleGlobalSections]; exact comp_preservesFiniteLimits _ _

/-- A module whose abelian sheaf is flasque has no higher cohomology. -/
theorem isZero_moduleGlobalSections_rightDerived_of_isFlasque (M : X.Modules)
    (hM : TopCat.Sheaf.IsFlasque ((schemeForget X).obj M)) (n : ℕ) :
    IsZero (((moduleGlobalSections X).rightDerived (n + 1)).obj M) := by
  have hinj : ∀ I : X.Modules, Injective I →
      (abGlobalSections X).rightAcyclic ((schemeForget X).obj I) := by
    intro I hI
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hfl : TopCat.Sheaf.IsFlasque ((schemeForget X).obj I) := by
      have h := schemeHom_isFlasque_of_injective (SheafOfModules.unit X.ringCatSheaf : X.Modules) I
      exact ExposeI.isFlasque_of_iso ((schemeForget X).mapIso (schemeHomUnitIso.app I).symm)
    exact isZero_abGlobalSections_rightDerived_of_isFlasque X _ hfl m
  have hac : (schemeForget X).rightAcyclic M := by
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact isZero_rightDerived_succ_of_preservesHomology (schemeForget X) m M
  exact (isZero_abGlobalSections_rightDerived_of_isFlasque X _ hM n).of_iso
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (schemeForget X)
      (abGlobalSections X) hinj M hac (n + 1))

/-- On a noetherian scheme, global sections commute with limits of sequences of modules. -/
theorem preservesColimitsOfShape_moduleGlobalSections [NoetherianSpace X] :
    PreservesColimitsOfShape ℕ (moduleGlobalSections X) := by
  have h1 : PreservesColimitsOfShape ℕ (schemeForget X) :=
    SheafOfModules.preservesColimitsOfShape_toSheaf X.ringCatSheaf
  have h2 : PreservesColimitsOfShape ℕ (abGlobalSections X) :=
    preservesColimitsOfShape_nat_sections X ⊤
  dsimp only [moduleGlobalSections]
  infer_instance

/-- On a noetherian scheme, the limit of a sequence of modules whose abelian sheaves are flasque has no higher
cohomology. -/
theorem isZero_moduleGlobalSections_rightDerived_colimit [NoetherianSpace X] (E : ℕ ⥤ X.Modules)
    (hE : ∀ n, TopCat.Sheaf.IsFlasque ((schemeForget X).obj (E.obj n))) (n : ℕ) :
    IsZero (((moduleGlobalSections X).rightDerived (n + 1)).obj (colimit E)) := by
  have h1 : PreservesColimitsOfShape ℕ (schemeForget X) :=
    SheafOfModules.preservesColimitsOfShape_toSheaf X.ringCatSheaf
  have h2 : TopCat.Sheaf.IsFlasque (colimit (E ⋙ schemeForget X)) :=
    isFlasque_colimit_nat X (E ⋙ schemeForget X) hE
  exact isZero_moduleGlobalSections_rightDerived_of_isFlasque X _
    (ExposeI.isFlasque_of_iso (preservesColimitIso (schemeForget X) E)) n

end Global

section Abstract

universe w

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives D] {J : Type w} [SmallCategory J] [HasColimitsOfShape J D]
  [HasExactColimitsOfShape J D] [HasColimitsOfShape J E] [HasExactColimitsOfShape J E]

/-- The system `j ↦ Φ j ⋙ M`. -/
abbrev systemComp (Φ : J ⥤ C ⥤ D) (M : D ⥤ E) : J ⥤ C ⥤ E :=
  Φ ⋙ (Functor.whiskeringRight C D E).obj M

instance additive_systemComp (Φ : J ⥤ C ⥤ D) (M : D ⥤ E) [∀ j, (Φ.obj j).Additive] [M.Additive] (j : J) :
    ((systemComp Φ M).obj j).Additive :=
  inferInstanceAs ((Φ.obj j) ⋙ M).Additive

/-- Let `M` be a left exact functor that commutes with limits over `J`. Suppose that the limit of `Φ j I` has no higher
derived functors of `M`, for each injective object `I`. If `lim Rⁱ(Φ j)(G) = 0` for all `i`, then
`lim Rⁱ(Φ j ⋙ M)(G) = 0` for all `i`. -/
theorem isZero_colimit_derivedSystem_comp (Φ : J ⥤ C ⥤ D) [∀ j, (Φ.obj j).Additive]
    [∀ j, PreservesFiniteLimits (Φ.obj j)] (M : D ⥤ E) [M.Additive] [PreservesFiniteLimits M]
    [PreservesColimitsOfShape J M]
    (hM : ∀ (I : C) [Injective I] (p : ℕ), IsZero ((M.rightDerived (p + 1)).obj (colimit (Φ.flip.obj I))))
    (G : C) (hG : ∀ i, IsZero (colimit (derivedSystem Φ i G))) (i : ℕ) :
    IsZero (colimit (derivedSystem (systemComp Φ M) i G)) := by
  have hD : PreservesFiniteLimits (colim (J := J) (C := D)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have hDa : (colim (J := J) (C := D)).Additive := Functor.additive_of_preserves_binary_products _
  have hflip : PreservesFiniteLimits Φ.flip := ⟨fun S _ _ => preservesLimitsOfShape_of_evaluation Φ.flip S
    fun j => inferInstanceAs (PreservesLimitsOfShape S (Φ.obj j))⟩
  let T : C ⥤ D := Φ.flip ⋙ colim
  have hT : PreservesFiniteLimits T := comp_preservesFiniteLimits _ _
  have hTzero : ∀ p, IsZero ((T.rightDerived p).obj G) := fun p => by
    obtain ⟨e⟩ := nonempty_rightDerived_colim_iso Φ p G
    exact (hG p).of_iso e
  have hTG : IsZero (T.obj G) := (hTzero 0).of_iso (T.rightDerivedZeroIsoSelf.symm.app G)
  have hinj : ∀ I : C, Injective I → M.rightAcyclic (T.obj I) := by
    intro I hI
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact hM I m
  have hac : T.rightAcyclic G := by
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    exact fun p _ => hTzero p
  have hadd : (M.rightDerived i).Additive := (ExposeI.derivedDeltaFunctor M).additive i
  have hcomp : IsZero (((T ⋙ M).rightDerived i).obj G) :=
    ((M.rightDerived i).map_isZero hTG).of_iso
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso T M hinj G hac i)
  have hE : PreservesFiniteLimits (colim (J := J) (C := E)) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have hEa : (colim (J := J) (C := E)).Additive := Functor.additive_of_preserves_binary_products _
  let e : T ⋙ M ≅ (systemComp Φ M).flip ⋙ colim :=
    Functor.isoWhiskerLeft Φ.flip (preservesColimitNatIso (J := J) M)
  obtain ⟨e'⟩ := nonempty_rightDerived_colim_iso (systemComp Φ M) i G
  exact (hcomp.of_iso ((ExposeI.rightDerivedFunctorIso e i).symm.app G)).of_iso e'.symm

end Abstract

section Vanishing

instance hasExactColimitsOfShape_nat_ab : HasExactColimitsOfShape ℕ AddCommGrpCat.{u} :=
  (AB5OfSize_of_univLE.{0, 0, u, u} AddCommGrpCat.{u}).ofShape ℕ

variable {X : Scheme.{u}} [NoetherianSpace X]

/-- II.7, VI.2.3 b): the groups `Extⁱ_Z(X; K_n, G)`, that is, the derived functors of `G ↦ Hom(K_n, Γ_Z G)`, have limit
zero, for `G` quasi-coherent on a noetherian scheme. -/
theorem isZero_colimit_globalSystem (Z : Closeds X) (K : ℕᵒᵖ ⥤ X.Modules) (hK : IsLocallyAdic Z K)
    (G : X.Modules) [G.IsQuasicoherent] (i : ℕ) :
    IsZero (colimit (derivedSystem (systemComp (schemeHomGammaSystem Z K) (moduleGlobalSections X)) i G)) := by
  have := preservesColimitsOfShape_moduleGlobalSections X
  have hleft : ∀ n, PreservesFiniteLimits ((schemeHomGammaSystem Z K).obj n) := fun n =>
    inferInstanceAs (PreservesFiniteLimits (schemeHomGamma Z (K.obj (op n))))
  refine isZero_colimit_derivedSystem_comp (schemeHomGammaSystem Z K) (moduleGlobalSections X)
    (fun I _ p => ?_) G (fun m => isZero_colimit_derivedSystem Z K hK G m) i
  refine isZero_moduleGlobalSections_rightDerived_colimit X _ (fun n => ?_) p
  have : Injective ((schemeGammaZFunctor Z).obj I) := inferInstance
  exact schemeHom_isFlasque_of_injective (K.obj (op n)) ((schemeGammaZFunctor Z).obj I)

end Vanishing

end SGA.SGA2.ExposeVI
