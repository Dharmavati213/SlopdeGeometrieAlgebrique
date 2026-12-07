/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.ModuleSheafExtLinear
import SGA.SGA2.ExposeVI.ModuleHomInjectiveFlasque
import SGA.SGA2.ExposeVI.ModuleOpenRestrictionExt
import SGA.SGA2.ExposeI.RightDerivedFunctorSequence

/-!
# SGA 2, VI: the exact sequence of `ℰxt_Z` in the first variable

Let `0 → F' → F → F'' → 0` be a short exact sequence of modules on a ringed space and `Z` a closed
subset. For an injective module `G` the sequence
`0 → Γ_Z ℋom(F'', G) → Γ_Z ℋom(F, G) → Γ_Z ℋom(F', G) → 0` is exact: restriction to an open keeps
injectives, so the sequence of Hom sheaves is exact on every open, and its first term is flasque
(VI.1.5). Hence the long exact sequence

`… → ℰxtⁿ_Z(F'', G) → ℰxtⁿ_Z(F, G) → ℰxtⁿ_Z(F', G) → ℰxtⁿ⁺¹_Z(F'', G) → …`

of module sheaves (`closedSheafExtFirstVariableSequence_exact`). SGA uses it in VII.1.5 without
stating it. The ordinary sheaf Ext is the case `Z = X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TopCat

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{u}}

/-- Forgetting the sheaf condition of an abelian sheaf on a space. -/
def abSheafToPresheaf : Sheaf AddCommGrpCat.{u} X ⥤ X.Presheaf AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

instance : (abSheafToPresheaf (X := X)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Sections over `U` of an abelian sheaf. -/
def abSheafSections (U : Opens X) : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  abSheafToPresheaf ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)

instance (U : Opens X) : (abSheafSections (X := X) U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- A short complex of abelian sheaves whose sections over every open form a short exact sequence
is short exact. -/
theorem sheaf_shortExact_of_sections (T : ShortComplex (Sheaf AddCommGrpCat.{u} X))
    (h : ∀ U : Opens X, (T.map (abSheafSections U)).ShortExact) : T.ShortExact := by
  let L : X.Presheaf AddCommGrpCat.{u} ⥤ Sheaf AddCommGrpCat.{u} X :=
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  have hp : (T.map abSheafToPresheaf).ShortExact := by
    have : Mono (T.map abSheafToPresheaf).f := by
      rw [NatTrans.mono_iff_mono_app]
      exact fun U => (h U.unop).mono_f
    have : Epi (T.map abSheafToPresheaf).g := by
      rw [NatTrans.epi_iff_epi_app]
      exact fun U => (h U.unop).epi_g
    refine ⟨?_⟩
    rw [ShortComplex.exact_iff_isZero_homology]
    refine (Functor.isZero_iff _).mpr fun U => ?_
    have hU := (h U.unop).exact
    have : ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).Additive := ⟨rfl⟩
    have : ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).PreservesHomology := inferInstance
    exact (((ShortComplex.exact_iff_isZero_homology _).mp hU).of_iso
      ((T.map abSheafToPresheaf).mapHomologyIso
        ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U)).symm)
  have : PreservesFiniteLimits L :=
    inferInstanceAs (PreservesFiniteLimits
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
  have : PreservesFiniteColimits L :=
    inferInstanceAs (PreservesFiniteColimits
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
  have : L.PreservesZeroMorphisms :=
    (inferInstanceAs (presheafToSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).PreservesZeroMorphisms)
  have hs := hp.map_of_exact L
  let c := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).counit
  let e : (T.map abSheafToPresheaf).map L ≅ T :=
    ShortComplex.isoMk (asIso (c.app T.X₁)) (asIso (c.app T.X₂)) (asIso (c.app T.X₃))
      (c.naturality T.f).symm (c.naturality T.g).symm
  exact ShortComplex.shortExact_of_iso e hs

/-- Sections over `U` of a module sheaf, as an abelian group. -/
def moduleSectionsAb (R : Sheaf RingCat.{u} X) (U : Opens X) :
    SheafOfModules.{u} R ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf R ⋙ abSheafSections U

instance (R : Sheaf RingCat.{u} X) (U : Opens X) :
    (moduleSectionsAb R U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- A short complex of module sheaves whose sections over every open form a short exact sequence
is short exact. -/
theorem module_shortExact_of_sections {R : Sheaf RingCat.{u} X}
    (T : ShortComplex (SheafOfModules.{u} R))
    (h : ∀ U : Opens X, (T.map (moduleSectionsAb R U)).ShortExact) : T.ShortExact := by
  have hs : (T.map (SheafOfModules.toSheaf R)).ShortExact :=
    sheaf_shortExact_of_sections _ h
  have hf : Mono ((SheafOfModules.toSheaf R).map T.f) := hs.mono_f
  have hg : Epi ((SheafOfModules.toSheaf R).map T.g) := hs.epi_g
  have : Mono T.f := (SheafOfModules.toSheaf R).mono_of_mono_map hf
  have : Epi T.g := (SheafOfModules.toSheaf R).epi_of_epi_map hg
  exact ⟨(T.exact_map_iff_of_faithful (SheafOfModules.toSheaf R)).mp hs.exact⟩

/-- `Γ_Z` sends a short exact sequence of module sheaves with flasque first term to a short exact
sequence. -/
theorem moduleGammaZSheafFunctor_map_shortExact (R : Sheaf RingCat.{u} X) (Z : Closeds X)
    {T : ShortComplex (SheafOfModules.{u} R)} (hT : T.ShortExact)
    (hfl : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj T.X₁)) :
    (T.map (moduleGammaZSheafFunctor R Z)).ShortExact := by
  have hT' : (T.map (SheafOfModules.toSheaf R)).ShortExact :=
    hT.map_of_exact (SheafOfModules.toSheaf R)
  have : TopCat.Sheaf.IsFlasque (T.map (SheafOfModules.toSheaf R)).X₁ := hfl
  exact module_shortExact_of_sections _ fun U =>
    ExposeI.gammaZSectionsFunctor_map_shortExact hT' Z U

variable (S : Sheaf CommRingCat.{u} X)

local notation "R" => commRingSheafToRing (Opens.grothendieckTopology X) S

/-- The map `ℋom(F, -) ⟶ ℋom(E, -)` of module-valued functors given by `a : E ⟶ F`. -/
def moduleSheafHomPrecompNat {E F : SheafOfModules.{u} R} (a : E ⟶ F) :
    moduleSheafHomFunctor (Opens.grothendieckTopology X) F ⟶
      moduleSheafHomFunctor (Opens.grothendieckTopology X) E where
  app G := moduleSheafHomPrecomp (Opens.grothendieckTopology X) a G
  naturality _ _ _ := by ext U φ; rfl

/-- The complex of functors `ℋom(F'', -) → ℋom(F, -) → ℋom(F', -)`. -/
def moduleSheafHomSequence (T : ShortComplex (SheafOfModules.{u} R)) :
    ShortComplex (SheafOfModules.{u} R ⥤ SheafOfModules.{u} R) :=
  ShortComplex.mk (moduleSheafHomPrecompNat S T.g) (moduleSheafHomPrecompNat S T.f) (by
    ext G U φ
    apply moduleLocalHom_ext
    intro V x
    have hz : T.f.val.app (op V.left) ≫ T.g.val.app (op V.left) = 0 :=
      congrArg (fun a ↦ a.val.app (op V.left)) T.zero
    have hx : T.g.val.app (op V.left) (T.f.val.app (op V.left) x) = 0 :=
      ConcreteCategory.congr_hom hz x
    change φ.val.app (op V) (T.g.val.app (op V.left) (T.f.val.app (op V.left) x)) = 0
    rw [hx]
    exact map_zero (φ.val.app (op V)).hom)

/-- For an injective `G`, the sequence `0 → ℋom(F'', G) → ℋom(F, G) → ℋom(F', G) → 0` is exact on
every open. -/
theorem moduleSheafHomSequence_sections (T : ShortComplex (SheafOfModules.{u} R))
    (hT : T.ShortExact) (G : SheafOfModules.{u} R) [Injective G] (U : Opens X) :
    (((moduleSheafHomSequence S T).map ((evaluation _ _).obj G)).map
      (moduleSectionsAb R U)).ShortExact := by
  have hU : (T.map (moduleOpenRestriction R U)).ShortExact :=
    hT.map_of_exact (moduleOpenRestriction R U)
  have hmono : Mono ((moduleOpenRestriction R U).map T.f) := hU.mono_f
  have hepi : Epi ((moduleOpenRestriction R U).map T.g) := hU.epi_g
  have hepi' : Epi (T.map (moduleOpenRestriction R U)).g := hepi
  have : Injective (G.over U) := moduleOpenRestriction_injective U R G
  let e₁ := moduleLocalHomSheafOverAddEquiv R T.X₁ G U
  let e₂ := moduleLocalHomSheafOverAddEquiv R T.X₂ G U
  let e₃ := moduleLocalHomSheafOverAddEquiv R T.X₃ G U
  have hg : ∀ φ : moduleLocalHom T.X₃.val G.val U,
      e₂ (moduleLocalHomPrecomp T.g.val G.val U φ) =
        (moduleOpenRestriction R U).map T.g ≫ e₃ φ := fun _ => rfl
  have hf : ∀ φ : moduleLocalHom T.X₂.val G.val U,
      e₁ (moduleLocalHomPrecomp T.f.val G.val U φ) =
        (moduleOpenRestriction R U).map T.f ≫ e₂ φ := fun _ => rfl
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ab_exact_iff_function_exact]
    change Function.Exact (moduleLocalHomPrecomp T.g.val G.val U)
      (moduleLocalHomPrecomp T.f.val G.val U)
    intro φ
    constructor
    · intro h
      have h' : (moduleOpenRestriction R U).map T.f ≫ e₂ φ = 0 := by
        rw [← hf, h, map_zero]
      refine ⟨e₃.symm (hU.exact.desc (e₂ φ) h'), e₂.injective ?_⟩
      rw [hg, AddEquiv.apply_symm_apply]
      exact hU.exact.g_desc (e₂ φ) h'
    · rintro ⟨ψ, rfl⟩
      apply e₁.injective
      rw [hf, hg, map_zero, ← Category.assoc]
      have hz : (moduleOpenRestriction R U).map T.f ≫ (moduleOpenRestriction R U).map T.g = 0 :=
        (T.map (moduleOpenRestriction R U)).zero
      rw [hz, zero_comp]
  · refine (AddCommGrpCat.mono_iff_injective _).mpr ?_
    change Function.Injective (moduleLocalHomPrecomp T.g.val G.val U)
    intro φ ψ h
    apply e₃.injective
    rw [← cancel_epi ((moduleOpenRestriction R U).map T.g), ← hg, ← hg, h]
  · refine (AddCommGrpCat.epi_iff_surjective _).mpr ?_
    change Function.Surjective (moduleLocalHomPrecomp T.f.val G.val U)
    intro φ
    refine ⟨e₂.symm (Injective.factorThru (e₁ φ) ((moduleOpenRestriction R U).map T.f)),
      e₁.injective ?_⟩
    rw [hf, AddEquiv.apply_symm_apply]
    exact Injective.comp_factorThru _ _

/-- For an injective `G`, the sequence `0 → ℋom(F'', G) → ℋom(F, G) → ℋom(F', G) → 0` is exact. -/
theorem moduleSheafHomSequence_shortExact (T : ShortComplex (SheafOfModules.{u} R))
    (hT : T.ShortExact) (G : SheafOfModules.{u} R) [Injective G] :
    ((moduleSheafHomSequence S T).map ((evaluation _ _).obj G)).ShortExact :=
  module_shortExact_of_sections _ (moduleSheafHomSequence_sections S T hT G)

/-- The complex of functors `Γ_Z ℋom(F'', -) → Γ_Z ℋom(F, -) → Γ_Z ℋom(F', -)`. -/
def moduleClosedSheafHomSequence (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R)) :
    ShortComplex (SheafOfModules.{u} R ⥤ SheafOfModules.{u} R) :=
  ShortComplex.mk
    (X₁ := moduleClosedSheafHomFunctor S T.X₃ Z) (X₂ := moduleClosedSheafHomFunctor S T.X₂ Z)
    (X₃ := moduleClosedSheafHomFunctor S T.X₁ Z)
    (Functor.whiskerRight (moduleSheafHomPrecompNat S T.g) (moduleGammaZSheafFunctor R Z))
    (Functor.whiskerRight (moduleSheafHomPrecompNat S T.f) (moduleGammaZSheafFunctor R Z)) (by
      refine NatTrans.ext (funext fun G => ?_)
      have h0 : (moduleSheafHomPrecompNat S T.g).app G ≫ (moduleSheafHomPrecompNat S T.f).app G =
          0 := congrArg (fun a => a.app G) (moduleSheafHomSequence S T).zero
      exact ((moduleGammaZSheafFunctor R Z).map_comp _ _).symm.trans
        ((congrArg (moduleGammaZSheafFunctor R Z).map h0).trans
          ((moduleGammaZSheafFunctor R Z).map_zero _ _)))

instance (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R)) :
    (moduleClosedSheafHomSequence S Z T).X₁.Additive :=
  inferInstanceAs (moduleClosedSheafHomFunctor S T.X₃ Z).Additive

instance (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R)) :
    (moduleClosedSheafHomSequence S Z T).X₂.Additive :=
  inferInstanceAs (moduleClosedSheafHomFunctor S T.X₂ Z).Additive

instance (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R)) :
    (moduleClosedSheafHomSequence S Z T).X₃.Additive :=
  inferInstanceAs (moduleClosedSheafHomFunctor S T.X₁ Z).Additive

/-- For an injective `G`, the sequence
`0 → Γ_Z ℋom(F'', G) → Γ_Z ℋom(F, G) → Γ_Z ℋom(F', G) → 0` is exact. -/
theorem moduleClosedSheafHomSequence_shortExact (Z : Closeds X)
    (T : ShortComplex (SheafOfModules.{u} R)) (hT : T.ShortExact)
    (G : SheafOfModules.{u} R) [Injective G] :
    ((moduleClosedSheafHomSequence S Z T).map ((evaluation _ _).obj G)).ShortExact := by
  have h := moduleSheafHomSequence_shortExact S T hT G
  have hm := moduleGammaZSheafFunctor_map_shortExact R Z h
    (moduleSheafHomAb_isFlasque_of_injective R T.X₃ G)
  exact hm

/-- The map `ℰxtⁿ_Z(F, G) ⟶ ℰxtⁿ_Z(E, G)` given by `a : E ⟶ F`. -/
def moduleClosedSheafExtPrecomp {E F : SheafOfModules.{u} R} (a : E ⟶ F) (Z : Closeds X) (n : ℕ) :
    moduleClosedSheafExtFunctor S F Z n ⟶ moduleClosedSheafExtFunctor S E Z n :=
  NatTrans.rightDerived (F := moduleClosedSheafHomFunctor S F Z)
    (G := moduleClosedSheafHomFunctor S E Z)
    (Functor.whiskerRight (moduleSheafHomPrecompNat S a) (moduleGammaZSheafFunctor R Z)) n

/-- The connecting map `ℰxtⁿ_Z(F', G) ⟶ ℰxtⁿ⁺¹_Z(F'', G)` of a short exact sequence
`0 → F' → F → F'' → 0`. -/
def moduleClosedSheafExtδ (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R))
    (hT : T.ShortExact) (n : ℕ) :
    moduleClosedSheafExtFunctor S T.X₁ Z n ⟶ moduleClosedSheafExtFunctor S T.X₃ Z (n + 1) :=
  ExposeI.rightDerivedFunctorBoundary (moduleClosedSheafHomSequence S Z T)
    (fun G _ => moduleClosedSheafHomSequence_shortExact S Z T hT G) n

/-- The first map of the derived sequence is `moduleClosedSheafExtPrecomp`. -/
theorem moduleClosedSheafExtPrecomp_g (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R))
    (n : ℕ) : moduleClosedSheafExtPrecomp S T.g Z n =
      NatTrans.rightDerived (moduleClosedSheafHomSequence S Z T).f n := rfl

/-- The second map of the derived sequence is `moduleClosedSheafExtPrecomp`. -/
theorem moduleClosedSheafExtPrecomp_f (Z : Closeds X) (T : ShortComplex (SheafOfModules.{u} R))
    (n : ℕ) : moduleClosedSheafExtPrecomp S T.f Z n =
      NatTrans.rightDerived (moduleClosedSheafHomSequence S Z T).g n := rfl

/-- **The long exact sequence of `ℰxt_Z` in the first variable** (used in SGA 2 VII.1.5): for
`0 → F' → F → F'' → 0` exact, the sequence `ℰxtⁿ_Z(F'', G) → ℰxtⁿ_Z(F, G) → ℰxtⁿ_Z(F', G) →
ℰxtⁿ⁺¹_Z(F'', G) → ℰxtⁿ⁺¹_Z(F, G) → ℰxtⁿ⁺¹_Z(F', G)` is exact. -/
theorem closedSheafExtFirstVariableSequence_exact (Z : Closeds X)
    (T : ShortComplex (SheafOfModules.{u} R)) (hT : T.ShortExact) (G : SheafOfModules.{u} R)
    (n : ℕ) :
    (ComposableArrows.mk₅ ((moduleClosedSheafExtPrecomp S T.g Z n).app G)
      ((moduleClosedSheafExtPrecomp S T.f Z n).app G)
      ((moduleClosedSheafExtδ S Z T hT n).app G)
      ((moduleClosedSheafExtPrecomp S T.g Z (n + 1)).app G)
      ((moduleClosedSheafExtPrecomp S T.f Z (n + 1)).app G)).Exact := by
  have h := ExposeI.rightDerivedFunctorSequence_exact (moduleClosedSheafHomSequence S Z T)
    (fun G _ => moduleClosedSheafHomSequence_shortExact S Z T hT G) G n
  rw [moduleClosedSheafExtPrecomp_g, moduleClosedSheafExtPrecomp_f, moduleClosedSheafExtPrecomp_g,
    moduleClosedSheafExtPrecomp_f]
  exact h

/-- The long exact sequence starts with a monomorphism `ℰxt⁰_Z(F'', G) → ℰxt⁰_Z(F, G)`. -/
theorem moduleClosedSheafExtPrecomp_zero_mono (Z : Closeds X)
    (T : ShortComplex (SheafOfModules.{u} R)) (hT : T.ShortExact) (G : SheafOfModules.{u} R) :
    Mono ((moduleClosedSheafExtPrecomp S T.g Z 0).app G) := by
  have h := ExposeI.rightDerivedFunctorSequence_zero_mono (moduleClosedSheafHomSequence S Z T)
    (fun G _ => moduleClosedSheafHomSequence_shortExact S Z T hT G) G
  rw [moduleClosedSheafExtPrecomp_g]
  exact h

end SGA.SGA2.ExposeVI
