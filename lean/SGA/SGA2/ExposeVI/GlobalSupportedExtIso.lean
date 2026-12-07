/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.GlobalSupportedExtColimit
import SGA.SGA2.ExposeVI.LocalCohomologyColimit

/-!
# SGA 2, VI.2.3 b) and II.6 b): `Extⁱ_Y(X; F, G)` is the limit of the `Extⁱ(X; F/JⁿF, G)`

Let `X` be a noetherian scheme, `J` a coherent ideal, `Y` its closed set, `F` a coherent module and `G` a quasi-coherent
module. The maps `F → F/JⁿF` give maps `Extⁱ(X; F/JⁿF, G) → Extⁱ_Y(X; F, G)`. The map from the limit over `n` is an
isomorphism.

* `globalExtCocone`: the maps `Extⁱ(X; F/JⁿF, G) → Extⁱ_Y(X; F, G)`, for all `n` together;
* `nonempty_isColimit_globalExtCocone`: VI.2.3 b);
* `homGlobalSectionsIso`, `closedHomGlobalSectionsIso`: the functors that are derived here are `Hom(F/JⁿF, -)` and
  `Hom_Y(X; F, -)`;
* `nonempty_isColimit_globalLocalCohomologyCocone`: II.6 b), the case `F = 𝒪_X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVII (schemeModuleSupport)
open Stacks.Algebraization (idealPowerMultiple adicQuotientSystem)

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- Global sections of a short exact sequence of modules form a short exact sequence, if the first abelian sheaf is
flasque. -/
theorem moduleGlobalSections_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hfl : TopCat.Sheaf.IsFlasque ((schemeForget X).obj S.X₁)) :
    (S.map (moduleGlobalSections X)).ShortExact := by
  have hf := hS.mono_f
  have hex := hS.exact.map_of_mono_of_preservesKernel (moduleGlobalSections X) hf inferInstance
  have hS' : (S.map (schemeForget X)).ShortExact := hS.map_of_exact (schemeForget X)
  have hepi : Epi ((S.map (schemeForget X)).g.1.app (op ⊤)) := by
    have : TopCat.Sheaf.IsFlasque (S.map (schemeForget X)).X₁ := hfl
    exact TopCat.Sheaf.IsFlasque.epi_of_shortExact hS'
  exact { exact := hex, mono_f := inferInstanceAs (Mono ((moduleGlobalSections X).map S.f)), epi_g := hepi }

section System

variable (Z : Closeds X) (F : X.Modules) (K Q : ℕᵒᵖ ⥤ X.Modules) (ι : K ⟶ (Functor.const ℕᵒᵖ).obj F)
  (p : (Functor.const ℕᵒᵖ).obj F ⟶ Q) (w : ∀ n, ι.app n ≫ p.app n = 0)
  (hex : ∀ n, (ShortComplex.mk (ι.app n) (p.app n) (w n)).ShortExact)
  (hQ : ∀ n, schemeModuleSupport (Q.obj n) ⊆ Z)

/-- The maps `Hom(Q_n, -) → Hom_Z(X; F, -)` given by `F → Q_n`. -/
def globalQuotientHom :
    systemComp (schemeHomFunctorSystem Q) (moduleGlobalSections X) ⟶
      (Functor.const ℕ).obj (schemeClosedHomFunctor F Z ⋙ moduleGlobalSections X) where
  app n := Functor.whiskerRight ((quotientHomToClosedHom Z F Q p hQ).app n) (moduleGlobalSections X)
  naturality n m a := by
    have h := (quotientHomToClosedHom Z F Q p hQ).naturality a
    have h' := congrArg (fun g => Functor.whiskerRight g (moduleGlobalSections X)) h
    refine (Functor.whiskerRight_comp _ _ _).symm.trans (h'.trans ?_)
    exact congrArg (fun g => Functor.whiskerRight g (moduleGlobalSections X)) (Category.comp_id _)

/-- The maps `Hom_Z(X; F, -) → Hom(K_n, Γ_Z -)` given by `K_n → F`. -/
def globalClosedHom :
    (Functor.const ℕ).obj (schemeClosedHomFunctor F Z ⋙ moduleGlobalSections X) ⟶
      systemComp (schemeHomGammaSystem Z K) (moduleGlobalSections X) where
  app n := Functor.whiskerRight ((closedHomToHomGamma Z F K ι).app n) (moduleGlobalSections X)
  naturality n m a := by
    have h := (closedHomToHomGamma Z F K ι).naturality a
    have h' := congrArg (fun g => Functor.whiskerRight g (moduleGlobalSections X)) h
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (h'.trans (Functor.whiskerRight_comp _ _ _))
    exact congrArg (fun g => Functor.whiskerRight g (moduleGlobalSections X)) (Category.id_comp _).symm

include w in
theorem globalQuotientHom_comp :
    globalQuotientHom Z F Q p hQ ≫ globalClosedHom Z F K ι = 0 := by
  refine NatTrans.ext (funext fun n => ?_)
  have h := NatTrans.congr_app (quotientHomToClosedHom_comp Z F K Q ι p w hQ) n
  have h' := congrArg (fun g => Functor.whiskerRight g (moduleGlobalSections X)) h
  refine (Functor.whiskerRight_comp _ _ _).symm.trans (h'.trans ?_)
  ext G : 2
  exact (moduleGlobalSections X).map_zero _ _

include hex in
/-- At an injective module `G` the sequence `0 → Hom(Q_n, G) → Hom_Z(X; F, G) → Hom(K_n, Γ_Z G) → 0` is exact. -/
theorem globalQuotientHom_shortExact (n : ℕ) (G : X.Modules) [Injective G] :
    (((ShortComplex.mk (globalQuotientHom Z F Q p hQ) (globalClosedHom Z F K ι)
      (globalQuotientHom_comp Z F K Q ι p w hQ)).map
        ((evaluation ℕ (X.Modules ⥤ AddCommGrpCat.{u})).obj n)).map
          ((evaluation X.Modules AddCommGrpCat.{u}).obj G)).ShortExact := by
  have h := quotientHomToClosedHom_shortExact Z F K Q ι p w hex hQ n G
  exact moduleGlobalSections_shortExact h (schemeHom_isFlasque_of_injective (Q.obj (op n)) G)

end System

section Main

variable (J : X.IdealSheafData) (F : X.Modules) [IsLocallyNoetherian X] [F.IsFinitePresentation]

/-- VI.2.3 b), the map `φ` of SGA: the maps `Extⁱ(X; F/JⁿF, G) → Extⁱ_Y(X; F, G)`, for all `n` together. -/
def globalExtCocone (i : ℕ) (G : X.Modules) :
    Cocone (derivedSystem (systemComp (schemeHomFunctorSystem (adicQuotientSystem J F))
      (moduleGlobalSections X)) i G) :=
  derivedCocone _ (schemeClosedHomFunctor F J.support ⋙ moduleGlobalSections X)
    (globalQuotientHom J.support F (adicQuotientSystem J F) (adicQuotientSystemπ J F)
      (support_adicQuotientSystem_subset J F)) i G

/-- **VI.2.3 b)**: let `X` be a noetherian scheme, `J` a coherent ideal, `Y` its closed set, `F` coherent and `G`
quasi-coherent. The map `φ : lim Extⁱ(X; F/JⁿF, G) → Extⁱ_Y(X; F, G)` is an isomorphism.

SGA writes `F ⊗ 𝒪_X/J^{n+1}` for `F/J^{n+1}F`; here the system starts with `F/J⁰F = 0`. The groups are written as the
derived functors of the global sections of `ℋom(F/JⁿF, -)` and `Γ_Y ℋom(F, -)`; see `homGlobalSectionsIso` and
`closedHomGlobalSectionsIso`. -/
theorem nonempty_isColimit_globalExtCocone [NoetherianSpace X] (i : ℕ) (G : X.Modules)
    [G.IsQuasicoherent] : Nonempty (IsColimit (globalExtCocone J F i G)) :=
  ⟨isColimitDerivedCocone
    (globalQuotientHom_comp J.support F (idealPowerSystem J F) (adicQuotientSystem J F)
      (idealPowerSystemι J F) (adicQuotientSystemπ J F)
      (fun n => cokernel.condition (C := X.Modules) (idealPowerMultiple J n.unop F).ι)
      (support_adicQuotientSystem_subset J F))
    (fun n G _ => globalQuotientHom_shortExact J.support F (idealPowerSystem J F) (adicQuotientSystem J F)
      (idealPowerSystemι J F) (adicQuotientSystemπ J F) _
      (fun n => idealPowerSystem_shortExact J F n) (support_adicQuotientSystem_subset J F) n G) G
    (fun m => isZero_colimit_globalSystem J.support (idealPowerSystem J F)
      (isLocallyAdic_idealPowerSystem J F) G m) i⟩

/-- `Γ(X, ℋom(Q, G)) = Hom(Q, G)`. So the derived functors are the groups `Extⁱ(X; Q, G)`. -/
def homGlobalSectionsIso (Q : X.Modules) :
    schemeHomFunctor Q ⋙ moduleGlobalSections X ≅ preadditiveCoyoneda.obj (op Q) :=
  moduleSheafHomAbGlobalFunctorIso X.ringCatSheaf Q

/-- `Γ(X, Γ_Z ℋom(F, G)) = Hom_Z(X; F, G)`. So the derived functors are the groups `Extⁱ_Z(X; F, G)`. -/
def closedHomGlobalSectionsIso (F : X.Modules) (Z : Closeds X) :
    schemeClosedHomFunctor F Z ⋙ moduleGlobalSections X ≅ schemeSupportedHomAb F Z :=
  Iso.refl _

/-- The vertex of `globalExtCocone` is `Extⁱ_Y(X; F, G)`. -/
def globalExtCoconePtIso (i : ℕ) (G : X.Modules) :
    (globalExtCocone J F i G).pt ≅
      (moduleSupportedExtFunctor X.ringCatSheaf F J.support i).obj G :=
  (ExposeI.rightDerivedFunctorIso (closedHomGlobalSectionsIso F J.support) i).app G

/-- The terms of the system in `globalExtCocone` are the groups `Extⁱ(X; F/JⁿF, G)`. -/
def globalExtSystemObjIso (i n : ℕ) (G : X.Modules) :
    (derivedSystem (systemComp (schemeHomFunctorSystem (adicQuotientSystem J F))
        (moduleGlobalSections X)) i G).obj n ≅
      ((preadditiveCoyoneda.obj (op ((adicQuotientSystem J F).obj (op n)))).rightDerived i).obj G :=
  (ExposeI.rightDerivedFunctorIso (homGlobalSectionsIso ((adicQuotientSystem J F).obj (op n))) i).app G

end Main

section LocalCohomology

variable (J : X.IdealSheafData)

/-- `Γ(X, Γ_Z G) = Γ_Z(X, G)`. So the derived functors are the groups `Hⁱ_Z(X, G)`. -/
def globalClosedHomUnitIso (Z : Closeds X) :
    schemeClosedHomFunctor (SheafOfModules.unit X.ringCatSheaf : X.Modules) Z ⋙ moduleGlobalSections X ≅
      schemeGammaZFunctor Z ⋙ moduleGlobalSections X :=
  Functor.isoWhiskerRight (schemeClosedHomUnitIso Z) (moduleGlobalSections X)

/-- II.6 b), the map `φ` of SGA: the maps `Extⁱ(X; 𝒪_X/Jⁿ, G) → Hⁱ_Y(X, G)`, for all `n` together. Here `Hⁱ_Y(X, -)` is
written as the derived functor of `G ↦ Γ(X, Γ_Y G)` on modules. -/
def globalLocalCohomologyCocone (i : ℕ) (G : X.Modules) :
    Cocone (derivedSystem (systemComp (schemeHomFunctorSystem
      (adicQuotientSystem J (SheafOfModules.unit X.ringCatSheaf : X.Modules))) (moduleGlobalSections X)) i G) :=
  (globalExtCocone J (SheafOfModules.unit X.ringCatSheaf : X.Modules) i G).extend
    ((ExposeI.rightDerivedFunctorIso (globalClosedHomUnitIso J.support) i).hom.app G)

/-- **II.6 b)**: let `X` be a noetherian scheme, `J` a coherent ideal, `Y` its closed set and `G` quasi-coherent. The map
`φ : lim Extⁱ(X; 𝒪_X/Jⁿ, G) → Hⁱ_Y(X, G)` is an isomorphism. The cohomology `Hⁱ_Y(X, G)` is derived on modules. -/
theorem nonempty_isColimit_globalLocalCohomologyCocone [IsLocallyNoetherian X] [NoetherianSpace X] (i : ℕ)
    (G : X.Modules) [G.IsQuasicoherent] : Nonempty (IsColimit (globalLocalCohomologyCocone J i G)) := by
  obtain ⟨h⟩ := nonempty_isColimit_globalExtCocone J (SheafOfModules.unit X.ringCatSheaf : X.Modules) i G
  let c := globalExtCocone J (SheafOfModules.unit X.ringCatSheaf : X.Modules) i G
  let f : c.pt ⟶ ((schemeGammaZFunctor J.support ⋙ moduleGlobalSections X).rightDerived i).obj G :=
    (ExposeI.rightDerivedFunctorIso (globalClosedHomUnitIso J.support) i).hom.app G
  have hf : IsIso f :=
    inferInstanceAs (IsIso ((ExposeI.rightDerivedFunctorIso (globalClosedHomUnitIso J.support) i).hom.app G))
  exact ⟨IsColimit.extendIso f h⟩

end LocalCohomology

end SGA.SGA2.ExposeVI
