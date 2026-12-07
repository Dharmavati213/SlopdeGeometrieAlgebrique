/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeIV.ModuleExtDerivedLinear
import SGA.SGA2.ExposeVI.GlobalSupportedExtAffine
import SGA.SGA2.ExposeVIII.BidualityResolution
import SGA.SGA2.ExposeXII.SheafExtStalk

/-!
# SGA 2, VIII.1.1: the spectral sequence of biduality for local cohomology

Let `R` be a noetherian ring, `X = Spec R`, `Y = V(I)`, and `F = M~` for a module `M` of finite type and of
finite projective dimension. There are spectral sequences

1. `E₂^{p,q} = Extᵖ_Y(X; Ext^{-q}(M, R)~, 𝒪_X)` with limit `Hⁿ_Y(X, F)`
   (`exists_spectralSequence_localCohomology`);
2. `E₂^{p,q} = ℰxtᵖ_Y(ℰxt^{-q}(F, 𝒪_X), 𝒪_X)` with limit `ℋⁿ_Y(F)`
   (`exists_spectralSequence_schemeLocalCohomology`).

Both come from VIII.1.2.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry ZeroObject
open SGA.SGA2.ExposeVI

namespace SGA.SGA2.ExposeVIII

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{u}} [IsNoetherianRing R] (I : Ideal R)

/-- `Γ_I` is left exact. -/
theorem powerTorsionFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (ExposeII.powerTorsionFunctor I) := by
  have h1 : PreservesFiniteLimits (tilde.functor R ⋙
      schemeGammaZFunctor (ExposeII.affineSupportClosed I)) :=
    comp_preservesFiniteLimits _ _
  let e : tilde.functor R ⋙ schemeGammaZFunctor (ExposeII.affineSupportClosed I) ≅
      ExposeII.powerTorsionFunctor I ⋙ tilde.functor R :=
    (affineSupportedModuleSheafFunctorIsoTorsion I (IsNoetherian.noetherian I)).symm
  have h2 : PreservesFiniteLimits (ExposeII.powerTorsionFunctor I ⋙ tilde.functor R) :=
    preservesFiniteLimits_of_natIso e
  exact preservesFiniteLimits_of_reflects_of_preserves (ExposeII.powerTorsionFunctor I)
    (tilde.functor R)

/-- The modules `Hom(M, N)`, in the two forms of the library. -/
def homModuleIso (M N : ModuleCat.{u} R) :
    (affineModuleHomFunctor M).obj N ≅ ModuleCat.of R (M ⟶ N) :=
  (ModuleCat.homLinearEquiv (S := R) (M := M) (N := N)).symm.toModuleIso

/-- `Γ_I` satisfies the condition of VIII.1.2, followed by any exact functor. -/
theorem isAcyclicOnHom_powerTorsionFunctor_comp {D : Type*} [Category D] [Abelian D]
    (G : ModuleCat.{u} R ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    IsAcyclicOnHom (ExposeII.powerTorsionFunctor I ⋙ G) := by
  intro N C _ _
  have : G.PreservesHomology := Functor.preservesHomologyOfExact G
  exact (G.map_isZero (isZero_torsionCohomology_hom I N C 0)).of_iso
    ((ExposeI.rightDerivedPostcomposeIso (ExposeII.powerTorsionFunctor I) G 1).app _ ≪≫
      G.mapIso ((torsionCohomology I 1).mapIso (homModuleIso N C).symm))

/-- `Γ_I(Hom(N, X)) = Hom(N, Γ_I(X))`, if `N` is of finite type. -/
def powerTorsionHomEquiv (N X : ModuleCat.{u} R) [Module.Finite R N] :
    ExposeII.powerTorsion I (N ⟶ X) ≃ₗ[R] (N →ₗ[R] ExposeII.powerTorsion I X) where
  toFun f := f.1.hom.codRestrict (ExposeII.powerTorsion I X) fun n => by
    obtain ⟨k, hk⟩ := (ExposeII.mem_powerTorsion_iff I (N ⟶ X) f.1).mp f.2
    refine (ExposeII.mem_powerTorsion_iff I X _).mpr ⟨k, fun a ha => ?_⟩
    exact congrArg (fun φ : N ⟶ X => φ.hom n) (hk a ha)
  map_add' f g := rfl
  map_smul' a f := rfl
  invFun g := ⟨ModuleCat.ofHom ((ExposeII.powerTorsion I X).subtype ∘ₗ g), by
    refine (ExposeII.mem_powerTorsion_iff I (N ⟶ X) _).mpr ?_
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R N).FG)
    choose k hk using fun n : N => (ExposeII.mem_powerTorsion_iff I X (g n : X)).mp (g n).2
    refine ⟨s.sup k, fun a ha => ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext_on_range (v := ((↑) : s → N)) ?_ fun n => ?_)
    · rw [Subtype.range_coe_subtype]
      exact hs
    · exact hk n a (Ideal.pow_le_pow_right (Finset.le_sup n.2) ha)⟩
  left_inv f := rfl
  right_inv g := rfl

/-- `Γ_I(Hom(N, -)) ≅ Hom(N, Γ_I(-))`, if `N` is of finite type. -/
def homCompPowerTorsionIso (N : ModuleCat.{u} R) [Module.Finite R N] :
    (linearCoyoneda R (ModuleCat.{u} R)).obj (op N) ⋙ ExposeII.powerTorsionFunctor I ≅
      supportedHomFunctor I N :=
  NatIso.ofComponents (fun X => (powerTorsionHomEquiv I N X).toModuleIso) (fun _ => rfl)

/-- `Extᵖ_T(N, -)`, for `T = Γ_I` followed by an exact functor `G`, is `G` of the derived functor of
`Hom(N, Γ_I(-))`. -/
def extFunctorPowerTorsionIso {D : Type*} [Category D] [Abelian D]
    (G : ModuleCat.{u} R ⥤ D) [G.Additive] [G.PreservesHomology] (N : ModuleCat.{u} R)
    [Module.Finite R N] (p : ℕ) :
    extFunctor (ExposeII.powerTorsionFunctor I ⋙ G) N p ≅
      (supportedHomFunctor I N).rightDerived p ⋙ G :=
  ExposeI.rightDerivedFunctorIso ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (homCompPowerTorsionIso I N) G) p ≪≫
    ExposeI.rightDerivedPostcomposeIso (supportedHomFunctor I N) G p

/-- A family of objects indexed by the natural numbers, extended by zero to the integers. -/
def extendByZero {D : Type*} [Category D] [Abelian D] (H : ℕ → D) : ℤ → D
  | .ofNat n => H n
  | .negSucc _ => 0

/-- `rightDerivedInt` as a family extended by zero. -/
def rightDerivedIntIso {D : Type*} [Category D] [Abelian D] {T : ModuleCat.{u} R ⥤ D} [T.Additive]
    {H : ℕ → D} {M : ModuleCat.{u} R} (e : ∀ n, (T.rightDerived n).obj M ≅ H n) (n : ℤ) :
    rightDerivedInt T n M ≅ extendByZero H n :=
  match n with
  | .ofNat n => e n
  | .negSucc _ => Iso.refl _

variable (M : ModuleCat.{u} R) [Module.Finite R M]

instance finite_ext (N : ModuleCat.{u} R) [Module.Finite R N] (q : ℕ) :
    Module.Finite R (((Ext R (ModuleCat.{u} R) q).obj (op M)).obj N) :=
  Module.Finite.equiv (ExposeIV.moduleExtLinearEquivAbelianExt M N q).symm

/-- VIII.1.1, 1): let `R` be a noetherian ring, `X = Spec R`, `Y = V(I)`, and `F = M~`, where `M` is of finite
type and of finite projective dimension. There is a spectral sequence with
`E₂^{p,q} = Extᵖ_Y(X; Ext^{-q}(M, R)~, 𝒪_X)` and limit `Hⁿ_Y(X, F)`.

The terms with `p < 0` or `q > 0` are zero. The module `𝒪_X` is written `R~`. -/
theorem exists_spectralSequence_localCohomology (d : ℕ) [HasProjectiveDimensionLE M d] :
    ∃ E : CohomologicalSpectralSequence AddCommGrpCat.{u} 2,
      (∀ p q : ℕ, Nonempty ((E.page 2).X ((p : ℤ), -(q : ℤ)) ≅
        (moduleSupportedExtFunctor (Spec R).ringCatSheaf
          (tilde (((Ext R (ModuleCat.{u} R) q).obj (op M)).obj (ModuleCat.of R R)))
          (ExposeII.affineSupportClosed I) p).obj (tilde (ModuleCat.of R R)))) ∧
      (∀ p q : ℤ, p < 0 ∨ 0 < q → IsZero ((E.page 2).X (p, q))) ∧
      SpectralSequence.AbutsTo E (extendByZero fun n =>
        (Abelian.extFunctorObj (ExposeI.zZX_closed (ExposeII.affineSupportClosed I)) n).obj
          (ExposeII.affineTildeAbSheaf M)) := by
  have := powerTorsionFunctor_preservesFiniteLimits I
  let T := ExposeII.powerTorsionFunctor I ⋙ forget₂ (ModuleCat R) AddCommGrpCat.{u}
  have : PreservesFiniteLimits T := comp_preservesFiniteLimits _ _
  obtain ⟨E, h₂, h₀, hE⟩ := exists_biduality_spectralSequence
    (isAcyclicOnHom_powerTorsionFunctor_comp I (forget₂ (ModuleCat R) AddCommGrpCat.{u})) M d
  refine ⟨E, fun p q => ?_, h₀, hE.of_iso fun n => rightDerivedIntIso (fun n => ?_) n⟩
  · exact ⟨(h₂ p q).some ≪≫ (extFunctorPowerTorsionIso I (forget₂ (ModuleCat R) AddCommGrpCat.{u})
      (((Ext R (ModuleCat.{u} R) q).obj (op M)).obj (ModuleCat.of R R)) p).app (ModuleCat.of R R) ≪≫
        (moduleSupportedExtTildeIso I _ p (ModuleCat.of R R)).symm⟩
  · exact (ExposeI.rightDerivedPostcomposeIso (ExposeII.powerTorsionFunctor I)
      (forget₂ (ModuleCat R) AddCommGrpCat.{u}) n).app M ≪≫ torsionCohomologyIsoH_Z I n M

/-- VIII.1.1, 2): under the conditions of 1), there is a spectral sequence of modules on `X = Spec R` with
`E₂^{p,q} = ℰxtᵖ_Y(ℰxt^{-q}(F, 𝒪_X), 𝒪_X)` and limit `ℋⁿ_Y(F)`.

The terms with `p < 0` or `q > 0` are zero. The module `𝒪_X` is written `R~`. -/
theorem exists_spectralSequence_schemeLocalCohomology (d : ℕ) [HasProjectiveDimensionLE M d] :
    ∃ E : CohomologicalSpectralSequence (Spec R).Modules 2,
      (∀ p q : ℕ, Nonempty ((E.page 2).X ((p : ℤ), -(q : ℤ)) ≅
        (schemeClosedExt ((schemeExt (tilde M) q).obj (tilde (ModuleCat.of R R)))
          (ExposeII.affineSupportClosed I) p).obj (tilde (ModuleCat.of R R)))) ∧
      (∀ p q : ℤ, p < 0 ∨ 0 < q → IsZero ((E.page 2).X (p, q))) ∧
      SpectralSequence.AbutsTo E (extendByZero fun n =>
        (schemeLocalCohomology (ExposeII.affineSupportClosed I) n).obj (tilde M)) := by
  have := powerTorsionFunctor_preservesFiniteLimits I
  let T := ExposeII.powerTorsionFunctor I ⋙ tilde.functor R
  have : PreservesFiniteLimits T := comp_preservesFiniteLimits _ _
  obtain ⟨E, h₂, h₀, hE⟩ := exists_biduality_spectralSequence
    (isAcyclicOnHom_powerTorsionFunctor_comp I (tilde.functor R)) M d
  refine ⟨E, fun p q => ?_, h₀, hE.of_iso fun n => rightDerivedIntIso (fun n => ?_) n⟩
  · let N := ((Ext R (ModuleCat.{u} R) q).obj (op M)).obj (ModuleCat.of R R)
    let e : tilde N ≅ (schemeExt (tilde M) q).obj (tilde (ModuleCat.of R R)) :=
      (tilde.functor R).mapIso
        (ExposeIV.moduleExtLinearEquivAbelianExt M (ModuleCat.of R R) q).toModuleIso ≪≫
        (ExposeXII.schemeExtTildeIso M q (ModuleCat.of R R)).symm
    exact ⟨(h₂ p q).some ≪≫ (extFunctorPowerTorsionIso I (tilde.functor R) N p).app
      (ModuleCat.of R R) ≪≫ (schemeClosedExtTildeIso I N p (ModuleCat.of R R)).symm ≪≫
        (schemeClosedExtIsoOfIso e (ExposeII.affineSupportClosed I) p).app _⟩
  · exact (ExposeI.rightDerivedPostcomposeIso (ExposeII.powerTorsionFunctor I)
      (tilde.functor R) n).app M ≪≫ (schemeLocalCohomologyTildeIso I n M).symm

end SGA.SGA2.ExposeVIII
