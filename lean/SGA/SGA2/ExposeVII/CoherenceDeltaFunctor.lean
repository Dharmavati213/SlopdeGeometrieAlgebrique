/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.CoherenceBelowDepth

/-!
# SGA 2, VII.1.5 for a contravariant `∂`-functor

Let `X` be locally noetherian and `Y ⊆ X` closed.

* `ContravariantDeltaFunctor`: an exact contravariant `∂`-functor from coherent modules to modules.
* `ContravariantDeltaFunctor.isCoherent_iff_quotient` (VII.1.5): suppose that `TⁱF` and `Tⁱ⁻¹F` are coherent if `F` has support
  in `Y`. Then `TⁱF` is coherent if and only if `Tⁱ(F / Γ_Y(F))` is. The values `TⁱF` and `Tⁱ(F / Γ_Y(F))` must be
  quasi-coherent.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVII

variable (X : Scheme.{u})

/-- The category of coherent modules on `X`. -/
abbrev CoherentModules := ObjectProperty.FullSubcategory (fun M : X.Modules ↦ SheafOfModules.IsCoherent M)

/-- An exact contravariant `∂`-functor, defined on coherent modules, with values in all modules. -/
structure ContravariantDeltaFunctor where
  /-- The functors `Tⁱ`. -/
  T : ℤ → (CoherentModules X)ᵒᵖ ⥤ X.Modules
  /-- The map `TⁱF' → Tⁱ⁺¹F''` of an exact sequence `0 → F' → F → F'' → 0`. -/
  δ (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (T i).obj (op S.X₁) ⟶ (T (i + 1)).obj (op S.X₃)
  /-- `δ` is natural. -/
  naturality (i : ℤ) {S S' : ShortComplex (CoherentModules X)} (hS : (S.map (ObjectProperty.ι _)).ShortExact)
    (hS' : (S'.map (ObjectProperty.ι _)).ShortExact) (φ : S ⟶ S') :
    (T i).map φ.τ₁.op ≫ δ i S hS = δ i S' hS' ≫ (T (i + 1)).map φ.τ₃.op
  /-- The composite `TⁱF'' → TⁱF → TⁱF'` is zero. -/
  map_comp_map (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (T i).map S.g.op ≫ (T i).map S.f.op = 0
  /-- The composite `TⁱF → TⁱF' → Tⁱ⁺¹F''` is zero. -/
  map_comp_δ (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (T i).map S.f.op ≫ δ i S hS = 0
  /-- The composite `TⁱF' → Tⁱ⁺¹F'' → Tⁱ⁺¹F` is zero. -/
  δ_comp_map (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    δ i S hS ≫ (T (i + 1)).map S.g.op = 0
  /-- Exactness at `TⁱF`. -/
  exact₂ (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (ShortComplex.mk _ _ (map_comp_map i S hS)).Exact
  /-- Exactness at `TⁱF'`. -/
  exact₁ (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (ShortComplex.mk _ _ (map_comp_δ i S hS)).Exact
  /-- Exactness at `Tⁱ⁺¹F''`. -/
  exact₃ (i : ℤ) (S : ShortComplex (CoherentModules X)) (hS : (S.map (ObjectProperty.ι _)).ShortExact) :
    (ShortComplex.mk _ _ (δ_comp_map i S hS)).Exact

variable {X} [IsLocallyNoetherian X]

/-- The exact sequence `0 → Γ_Y(F) → F → F / Γ_Y(F) → 0` of coherent modules. -/
def coherentGammaZSequence (Y : Closeds X) (F : CoherentModules X) : ShortComplex (CoherentModules X) :=
  ShortComplex.mk (X₁ := ⟨_, schemeGammaZ_isCoherent Y F.obj F.property⟩) (X₂ := F)
    (X₃ := ⟨_, quotientGammaZ_isCoherent Y F.obj F.property⟩)
    (ObjectProperty.homMk (gammaZSequence Y F.obj).f) (ObjectProperty.homMk (gammaZSequence Y F.obj).g)
    (ObjectProperty.hom_ext _ (gammaZSequence Y F.obj).zero)

/-- **VII.1.5**: let `X` be locally noetherian, `T` an exact contravariant `∂`-functor from coherent modules to modules, `Y ⊆ X`
closed and `i` an integer. Suppose that `TⁱE` and `Tⁱ⁻¹E` are coherent for every coherent module `E` with support in `Y`. Let
`F` be coherent, and `F'' = F / Γ_Y(F)`. Then `TⁱF` is coherent if and only if `TⁱF''` is.

SGA does not ask that `TⁱF` and `TⁱF''` are quasi-coherent. The proof needs it: there, the submodules and quotients of `TⁱΓ_Y(F)`
and `Tⁱ⁻¹Γ_Y(F)` must be coherent. -/
theorem ContravariantDeltaFunctor.isCoherent_iff_quotient (T : ContravariantDeltaFunctor X) (Y : Closeds X) (i : ℤ)
    (hT : ∀ E : CoherentModules X, schemeModuleSupport E.obj ⊆ Y →
      SheafOfModules.IsCoherent ((T.T i).obj (op E)) ∧ SheafOfModules.IsCoherent ((T.T (i - 1)).obj (op E)))
    (F : CoherentModules X) (hF : ((T.T i).obj (op F)).IsQuasicoherent)
    (hF' : ((T.T i).obj (op (coherentGammaZSequence Y F).X₃)).IsQuasicoherent) :
    SheafOfModules.IsCoherent ((T.T i).obj (op F)) ↔
      SheafOfModules.IsCoherent ((T.T i).obj (op (coherentGammaZSequence Y F).X₃)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [add_sub_cancel_right] at hT
  have hS : ((coherentGammaZSequence Y F).map (ObjectProperty.ι _)).ShortExact := gammaZSequence_shortExact Y F.obj
  have h := hT (coherentGammaZSequence Y F).X₁ (schemeModuleSupport_schemeGammaZ_subset Y F.obj)
  exact isCoherent_iff_of_exact (hB := hF') (hC := hF) _ _ _ _ _ (T.exact₃ j _ hS) (T.exact₂ (j + 1) _ hS) h.2 h.1

end SGA.SGA2.ExposeVII
