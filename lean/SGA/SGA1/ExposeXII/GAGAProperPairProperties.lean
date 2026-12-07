/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperPair
import SGA.SGA1.ExposeXII.GAGAProperModules

/-!
# SGA 1, Exposé XII, §4: properties of the comparison of `H^q(X, F)` and `H^q(X^an, F^an)`

For the pair `gagaPair X` of `SGA.SGA1.ExposeXII.GAGAProperPair`:

* `gagaPair_bij_iff`: the comparison is bijective at `F` in all degrees if and only if the maps
  `pullbackCohomologyMap` of XII.4.3 are bijective;
* `finite_gagaPair_A`, `finite_gagaPair_B`: for `X` proper and `F` coherent both sides are
  finite-dimensional;
* `gagaPair_inj_zero`: `H⁰(X, F) → H⁰(X^an, F^an)` is injective (`F ↦ F^an` is exact and `F^an = 0`
  only for `F = 0`);
* `gagaPair_A_map_smulEnd`, `gagaPair_B_map_smulEnd`: multiplication by a constant `c` on `F` acts as
  `c` on both sides.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)

/-- Multiplication by a global section `r` of `𝒪_X`, as an endomorphism of `𝒪_X`-modules. -/
def smulEnd (M : X.Modules) (r : X.presheaf.obj (op ⊤)) : M ⟶ M :=
  ⟨PresheafOfModules.homMk (M.smulHom r).hom fun V s m ↦ by
    let r' : X.presheaf.obj V := X.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op r
    change (show X.ringCatSheaf.obj.obj V from r') • s • m =
      s • (show X.ringCatSheaf.obj.obj V from r') • m
    rw [smul_smul, smul_smul]
    congr 1
    exact mul_comm (show X.presheaf.obj V from r') (show X.presheaf.obj V from s)⟩

lemma toAbFunctor_map_smulEnd (M : X.Modules) (r : X.presheaf.obj (op ⊤)) :
    (toAbFunctor X).map (smulEnd M r) = M.smulHom r := rfl

/-- A map of `𝒪_X`-modules is determined by the map of abelian sheaves. -/
lemma toAbFunctor_map_injective {M N : X.Modules} {g h : M ⟶ N}
    (e : (toAbFunctor X).map g = (toAbFunctor X).map h) : g = h := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ ?_))
  have h₁ : ((toAbFunctor X).map g).hom.app U = ((toAbFunctor X).map h).hom.app U :=
    congrArg (fun k ↦ k.hom.app U) e
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h₁) x

/-- `f^*` of the multiplication by `r` is the multiplication by `f^♯ r`. -/
lemma pullback_map_smulEnd (M : Y.Modules) (r : Y.presheaf.obj (op ⊤)) :
    (pullback f).map (smulEnd M r) = smulEnd ((pullback f).obj M) (f.c.app (op ⊤) r) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h₁ : (pullbackPushforwardAdjunction f).unit.app M ≫
      (pushforward f).map ((pullback f).map (smulEnd M r)) =
        smulEnd M r ≫ (pullbackPushforwardAdjunction f).unit.app M :=
    ((pullbackPushforwardAdjunction f).unit.naturality (smulEnd M r)).symm
  rw [h₁]
  apply toAbFunctor_map_injective
  rw [Functor.map_comp, Functor.map_comp, toAbFunctor_map_smulEnd]
  have h₂ := toAbFunctor_map_comp_smulHom ((pullbackPushforwardAdjunction f).unit.app M) r
  refine h₂.symm.trans ?_
  exact congrArg (fun k ↦ (toAbFunctor Y).map ((pullbackPushforwardAdjunction f).unit.app M) ≫ k)
    (smulHom_pushforward f ((pullback f).obj M) r)

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

section

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

lemma bijective_comparisonHom_iff (M : X.Modules) (q : ℕ) :
    Function.Bijective (comparisonHom M q) ↔
      Function.Bijective (pullbackCohomologyMap (X := analyticSpace X)
        (Y := X.toLocallyRingedSpace) (toScheme X) M q) := by
  have h : ⇑(CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens (analyticSpace X)))
        ((analytification X).obj M).toAbSheaf q) ∘ ⇑(comparisonHom M q) =
      ⇑(pullbackCohomologyMap (X := analyticSpace X)
        (Y := X.toLocallyRingedSpace) (toScheme X) M q) ∘
        ⇑(CategoryTheory.Sheaf.H'.addEquivH
          (isTerminalTop (α := Opens X.toLocallyRingedSpace))
          (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M) q) :=
    funext fun x ↦ TopCat.Sheaf.addEquivH_cohomologyPullbackMap
      (f := (toScheme X).base) (abPullbackToPullback (toScheme X) M) q x
  have h₁ := Function.Bijective.of_comp_iff' (AddEquiv.bijective
    (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens (analyticSpace X)))
      ((analytification X).obj M).toAbSheaf q)) (comparisonHom M q)
  have h₂ := Function.Bijective.of_comp_iff (pullbackCohomologyMap (X := analyticSpace X)
    (Y := X.toLocallyRingedSpace) (toScheme X) M q) (AddEquiv.bijective
      (CategoryTheory.Sheaf.H'.addEquivH (isTerminalTop (α := Opens X.toLocallyRingedSpace))
        (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M) q))
  exact h₁.symm.trans ((iff_of_eq (congrArg Function.Bijective h)).trans h₂)

/-- The comparison is bijective at `M` in all degrees if and only if the maps of XII.4.3 are. -/
lemma gagaPair_bij_iff (M : X.Modules) : (gagaPair X).Bij M ↔
    ∀ q, Function.Bijective (pullbackCohomologyMap (X := analyticSpace X)
      (Y := X.toLocallyRingedSpace) (toScheme X) M q) := by
  refine forall_congr' fun q ↦ ?_
  rw [← bijective_comparisonHom_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨(injective_iff_map_eq_zero (comparisonHom M q).hom).mpr h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₂, (injective_iff_map_eq_zero (comparisonHom M q).hom).mp h₁⟩

lemma gagaPair_A_map_smulEnd (M : X.Modules) (c : ℂ) (q : ℕ) (x : ((gagaPair X).A q).obj M) :
    (((gagaPair X).A q).map (smulEnd (X := X.toLocallyRingedSpace) M (constHom X c))).hom x =
      c • x := rfl

lemma gagaPair_B_map_smulEnd (M : X.Modules) (c : ℂ) (q : ℕ) (x : ((gagaPair X).B q).obj M) :
    (((gagaPair X).B q).map (smulEnd (X := X.toLocallyRingedSpace) M (constHom X c))).hom x =
      c • x := by
  have h : (analytification X).map (smulEnd (X := X.toLocallyRingedSpace) M (constHom X c)) =
      smulEnd ((analytification X).obj M) (anConstHom X c) := by
    rw [anConstHom_apply]
    exact pullback_map_smulEnd (toScheme X) M (constHom X c)
  change H'.map ((analytification X).map (smulEnd (X := X.toLocallyRingedSpace) M (constHom X c)))
    q ⊤ x = H'.map (smulEnd ((analytification X).obj M) (anConstHom X c)) q ⊤ x
  rw [h]

/-- The unit `M → φ_* M^an`. -/
def unitToScheme (M : X.Modules) : M ⟶ (show X.Modules from
    (LocallyRingedSpace.Modules.pushforward (toScheme X)).obj ((analytification X).obj M)) :=
  (LocallyRingedSpace.Modules.pullbackPushforwardAdjunction (toScheme X)).unit.app M

/-- The unit `M → φ_* M^an` is a monomorphism. -/
instance mono_unitToScheme (M : X.Modules) : Mono (unitToScheme M) := by
  have h₀ : (analytification X).map (kernel.ι (unitToScheme M)) = 0 := by
    apply ((LocallyRingedSpace.Modules.pullbackPushforwardAdjunction (toScheme X)).homEquiv
      _ _).injective
    have e₁ := (LocallyRingedSpace.Modules.pullbackPushforwardAdjunction (toScheme X)).homEquiv_unit
      (f := (LocallyRingedSpace.Modules.pullback (toScheme X)).map (kernel.ι (unitToScheme M)))
    have e₂ := (LocallyRingedSpace.Modules.pullbackPushforwardAdjunction (toScheme X)).unit.naturality
      (kernel.ι (unitToScheme M))
    have e₃ := (LocallyRingedSpace.Modules.pullbackPushforwardAdjunction (toScheme X)).homEquiv_unit
      (f := (0 : (analytification X).obj (kernel (unitToScheme M)) ⟶ (analytification X).obj M))
    have e₄ : (LocallyRingedSpace.Modules.pushforward (toScheme X)).map
        (0 : (analytification X).obj (kernel (unitToScheme M)) ⟶ (analytification X).obj M) = 0 :=
      Functor.map_zero _ _ _
    refine e₁.trans (e₂.symm.trans (Eq.trans (kernel.condition (unitToScheme M)) (e₃.trans ?_).symm))
    exact (congrArg (fun k ↦ (LocallyRingedSpace.Modules.pullbackPushforwardAdjunction
      (toScheme X)).unit.app (kernel (unitToScheme M)) ≫ k) e₄).trans comp_zero
  have h₁ : IsZero ((analytification X).obj (kernel (unitToScheme M))) :=
    IsZero.of_mono_eq_zero _ h₀
  exact Preadditive.mono_of_isZero_kernel _ (isZero_of_isZero_analytification _ h₁)

/-- `H⁰(X, M) → H⁰(X^an, M^an)` is injective. -/
lemma gagaPair_inj_zero (M : X.Modules) : (gagaPair X).Inj 0 M := by
  intro x hx
  have hx' : comparisonHom M 0 x = 0 := hx
  have h := TopCat.Sheaf.H'_equiv₀_cohomologyPullbackMap (f := (toScheme X).base)
    (abPullbackToPullback (toScheme X) M)
    (W' := ⊤) (W := ⊤) (TopCat.Sheaf.top_le_map_top (toScheme X).base) x
  have h₀ : CategoryTheory.Sheaf.H'.equiv₀ ((analytification X).obj M).toAbSheaf ⊤
      (TopCat.Sheaf.cohomologyPullbackMap (f := (toScheme X).base)
        (abPullbackToPullback (toScheme X) M)
          (TopCat.Sheaf.top_le_map_top (toScheme X).base) 0 x) = 0 := by
    refine (congrArg _ hx').trans ?_
    exact map_zero _
  have h₂ := h.symm.trans h₀
  let y : Γ(M, ⊤) := CategoryTheory.Sheaf.H'.equiv₀
    (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M) ⊤ x
  have hy : (unitToScheme M).app ⊤ y = 0 := by
    have e := congrArg (fun k ↦ k.app (op ⊤) y)
      (pullbackAdjoint_abPullbackToPullback (toScheme X) M)
    refine e.symm.trans ?_
    have e' := ConcreteCategory.congr_hom
      (((analytification X).obj M).toAbSheaf.obj.map_id (op ⊤))
        ((TopCat.Sheaf.pullbackAdjoint (f := (toScheme X).base)
          (abPullbackToPullback (toScheme X) M)).app (op ⊤) y)
    exact e'.symm.trans h₂
  have hy₀ : y = 0 := CohomologyAux.app_injective_of_mono (unitToScheme M) ⊤
    (hy.trans (map_zero _).symm)
  exact (CategoryTheory.Sheaf.H'.equiv₀
    (Modules.toAbSheaf (X := X.toLocallyRingedSpace) M) ⊤).injective (hy₀.trans (map_zero _).symm)

end

section

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

lemma finite_gagaPair_B (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite ℂ (((gagaPair X).B q).obj M) :=
  finite_H'_analytification M q

lemma finite_gagaPair_A (M : X.Modules) [M.IsCoherent] (q : ℕ) :
    Module.Finite ℂ (((gagaPair X).A q).obj M) := by
  have : IsNoetherianRing (CommRingCat.of ℂ) := inferInstanceAs (IsNoetherianRing ℂ)
  have h := properFinitenessStatement (.of ℂ) X (X ↘ Spec (.of ℂ)) M q
  exact h

end

end AnalyticGluing

end SGA.SGA1.ExposeXII
