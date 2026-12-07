/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.AffineExtAcyclic
import SGA.SGA2.ExposeVI.LocalCohomologyForget
import SGA.SGA2.ExposeVI.QuasiCoherentSupportedModules
import SGA.SGA2.ExposeVI.QuasiCoherentSupportedModulesAffineNaturality
import SGA.SGA2.ExposeII.InjectiveFlasque
import SGA.SGA2.ExposeII.InjectiveTorsion
import StacksFrontier.Algebra.Homology.WeakSerreRightDerivedOfAcyclicComplex
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# SGA 2, VI.2.1: the sheaves `ℰxtⁱ_Z(F, G)` are quasi-coherent, for closed `Z`

On a locally noetherian scheme, for `F` coherent, `G` quasi-coherent and `Z` closed, the modules
`ℰxtⁱ_Z(F, G)` are quasi-coherent (`schemeClosedExt_isQuasicoherent`); for `Z = X` these are the
ordinary `ℰxtⁱ(F, G)`. SGA states this for every locally closed `Z`.

The proof differs from SGA's, which uses a spectral sequence: on a noetherian affine scheme the
sheaf of an injective module has no higher `ℰxt_Z(F, -)`
(`isZero_schemeClosedExt_tilde_of_injective`), so one embeds the module of `G` in an injective one
and shifts degrees. -/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Iso

variable {X : Scheme.{u}}

/-- `Γ_Z ℋom(F, -) ≅ Γ_Z ℋom(F', -)` for isomorphic modules `F`, `F'`. -/
def schemeClosedHomFunctorIsoOfIso {F F' : X.Modules} (e : F ≅ F') (Z : Closeds X) :
    schemeClosedHomFunctor F Z ≅ schemeClosedHomFunctor F' Z :=
  Functor.isoWhiskerRight (schemeHomFunctorIsoOfIso e) (schemeGammaZFunctor Z)

/-- `ℰxtⁿ_Z(F, -) ≅ ℰxtⁿ_Z(F', -)` for isomorphic modules `F`, `F'`. -/
def schemeClosedExtIsoOfIso {F F' : X.Modules} (e : F ≅ F') (Z : Closeds X) (n : ℕ) :
    schemeClosedExt F Z n ≅ schemeClosedExt F' Z n :=
  ExposeI.rightDerivedFunctorIso (schemeClosedHomFunctorIsoOfIso e Z) n

instance (F : X.Modules) (Z : Closeds X) : PreservesFiniteLimits (schemeClosedHomFunctor F Z) := by
  dsimp only [schemeClosedHomFunctor]; exact comp_preservesFiniteLimits _ _

end Iso

section Affine

variable {R : CommRingCat.{u}} [IsNoetherianRing R]

/-- Every closed subset of `Spec R` is `V(I)`. -/
theorem exists_affineSupportClosed_eq (R : CommRingCat.{u}) (Z : Closeds (Spec R)) :
    ∃ I : Ideal R, ExposeII.affineSupportClosed I = Z := by
  obtain ⟨I, hI⟩ :=
    (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (show Set (PrimeSpectrum R) from
      (Z : Set (Spec R)))).mp Z.isClosed
  exact ⟨I, SetLike.coe_injective hI.symm⟩

/-- For `E` injective, `Γ_Z(E~)` is `E'~` with `E'` injective. -/
theorem exists_schemeGammaZ_tilde_iso (Z : Closeds (Spec R)) (E : ModuleCat.{u} R) [Injective E] :
    ∃ E' : ModuleCat.{u} R, Injective E' ∧
      Nonempty (tilde E' ≅ (schemeGammaZFunctor Z).obj (tilde E)) := by
  obtain ⟨I, rfl⟩ := exists_affineSupportClosed_eq R Z
  exact ⟨ModuleCat.of R (ExposeII.powerTorsion I E),
    ExposeII.powerTorsion_injective_of_injective I E,
    ⟨affineSupportedModuleSheafIsoTorsion I (IsNoetherian.noetherian I) E⟩⟩

/-- **Injective modules over a noetherian ring have no higher `ℰxt_Z`**: if `R` is noetherian, `E`
injective, `M` finite and `Z` closed, then `ℰxtⁱ_Z(M~, E~) = 0` for `i > 0`. -/
theorem isZero_schemeClosedExt_tilde_of_injective (Z : Closeds (Spec R)) (E : ModuleCat.{u} R)
    [Injective E] (M : ModuleCat.{u} R) [Module.Finite R M] (n : ℕ) :
    IsZero ((schemeClosedExt (tilde M) Z (n + 1)).obj (tilde E)) := by
  obtain ⟨E', hE', ⟨e⟩⟩ := exists_schemeGammaZ_tilde_iso Z E
  have hfl : TopCat.Sheaf.IsFlasque ((schemeForget (Spec R)).obj (tilde E)) :=
    ExposeII.affineTildeAbSheaf_isFlasque_of_injective E
  have hac : (schemeGammaZFunctor Z).rightAcyclic (tilde E) := by
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact isZero_schemeLocalCohomology_succ_of_isFlasque Z m _ hfl
  have hinj : ∀ I : (Spec R).Modules, Injective I →
      (schemeHomFunctor (tilde M)).rightAcyclic ((schemeGammaZFunctor Z).obj I) := by
    intro I hI
    have : Injective ((schemeGammaZFunctor Z).obj I) := inferInstance
    rw [Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived]
    intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact (schemeHomFunctor (tilde M)).isZero_rightDerived_obj_injective_succ m _
  have h := isZero_schemeExt_tilde_of_injective E' n M
  have h' : IsZero ((schemeExt (tilde M) (n + 1)).obj ((schemeGammaZFunctor Z).obj (tilde E))) :=
    h.of_iso ((schemeExt (tilde M) (n + 1)).mapIso e).symm
  exact h'.of_iso
    ((ExposeI.rightDerivedFunctorIso (schemeClosedHomIso (tilde M) Z) (n + 1)).app (tilde E) ≪≫
      Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (schemeGammaZFunctor Z)
        (schemeHomFunctor (tilde M)) hinj (tilde E) hac (n + 1))

/-- On a noetherian affine scheme, `Γ_Z ℋom(M~, N~)` is quasi-coherent for finite `M`. -/
theorem schemeClosedHom_tilde_isQuasicoherent (Z : Closeds (Spec R)) (M : ModuleCat.{u} R)
    [Module.Finite R M] (G : (Spec R).Modules) [G.IsQuasicoherent] :
    ((schemeClosedHomFunctor (tilde M) Z).obj G).IsQuasicoherent := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite _ _
  have e : tilde (ModuleCat.of R (M →ₗ[R] (moduleSpecΓFunctor (R := R)).obj G)) ≅
      (schemeHomFunctor (tilde M)).obj G :=
    affineInternalHomIso M ((moduleSpecΓFunctor (R := R)).obj G) ≪≫
      (schemeHomFunctor (tilde M)).mapIso (asIso G.fromTildeΓ)
  have : ((schemeHomFunctor (tilde M)).obj G).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e inferInstance
  exact affineModuleGammaZ_isQuasicoherent Z _

omit [IsNoetherianRing R] in
/-- A quasi-coherent module on an affine scheme embeds in the sheaf of an injective module, with
quasi-coherent quotient. -/
theorem exists_shortExact_tilde_injective (G : (Spec R).Modules) [G.IsQuasicoherent] :
    ∃ (E : ModuleCat.{u} R) (G' : (Spec R).Modules) (i : G ⟶ tilde E) (p : tilde E ⟶ G')
      (w : i ≫ p = 0), Injective E ∧ (ShortComplex.mk i p w).ShortExact ∧ G'.IsQuasicoherent := by
  let N := (moduleSpecΓFunctor (R := R)).obj G
  let E := Injective.under N
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (Injective.ι N) (cokernel.π (Injective.ι N)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _) }
  have hT := tilde_map_shortExact hS
  let e : G ≅ tilde N := (asIso G.fromTildeΓ).symm
  have hz : tilde.map S.f ≫ tilde.map S.g = 0 := (S.map (tilde.functor R)).zero
  let T : ShortComplex (Spec R).Modules :=
    ShortComplex.mk (e.hom ≫ tilde.map S.f) (tilde.map S.g) (by
      rw [Category.assoc, hz, comp_zero])
  let φ : S.map (tilde.functor R) ≅ T :=
    ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
      ((e.inv_hom_id_assoc (tilde.map S.f)).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hT' : T.ShortExact := ShortComplex.shortExact_of_iso φ hT
  exact ⟨E, tilde S.X₃, T.f, T.g, T.zero, inferInstanceAs (Injective (Injective.under N)), hT',
    inferInstance⟩

/-- VI.2.1 on a noetherian affine scheme: `ℰxtⁿ_Z(M~, G)` is quasi-coherent for `M` finite and `G`
quasi-coherent. -/
theorem schemeClosedExt_tilde_isQuasicoherent (Z : Closeds (Spec R)) (M : ModuleCat.{u} R)
    [Module.Finite R M] (n : ℕ) : ∀ (G : (Spec R).Modules), G.IsQuasicoherent →
      ((schemeClosedExt (tilde M) Z n).obj G).IsQuasicoherent := by
  let P : ObjectProperty (Spec R).Modules := fun G => G.IsQuasicoherent
  have hP : P.IsWeakSerreClass :=
    Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerreClass (Spec R)
  induction n with
  | zero =>
    intro G hG
    have h := schemeClosedHom_tilde_isQuasicoherent Z M G
    exact P.prop_of_iso ((schemeClosedHomFunctor (tilde M) Z).rightDerivedZeroIsoSelf.app G).symm h
  | succ n ih =>
    refine Stacks.Cohomology.RightDerivedCoEdge.prop_rightDerived_succ_of_shortExact
      (schemeClosedHomFunctor (tilde M) Z) P P n ih ?_
    intro G hG
    have : G.IsQuasicoherent := hG
    obtain ⟨E, G', i, p, w, hE, hS, hG'⟩ := exists_shortExact_tilde_injective G
    exact ⟨tilde E, G', i, p, w, hS, hG', ih (tilde E) inferInstance,
      P.prop_of_isZero (isZero_schemeClosedExt_tilde_of_injective Z E M n)⟩

end Affine

section Global

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **SGA 2 VI.2.1 for closed `Z`**: on a locally noetherian scheme, `ℰxtⁿ_Z(F, G)` is
quasi-coherent for `F` coherent and `G` quasi-coherent. -/
theorem schemeClosedExt_isQuasicoherent (F G : X.Modules) [F.IsFinitePresentation]
    [G.IsQuasicoherent] (Z : Closeds X) (n : ℕ) :
    ((schemeClosedExt F Z n).obj G).IsQuasicoherent := by
  obtain ⟨ι, U, P, hcov, hP⟩ := ExposeIII.exists_affineOpenCover_finitePresentation F
  apply schemeModule_isQuasicoherent_of_restrict_cover _ U hcov
  intro i
  let hU := (hP i).1
  have := (hP i).2
  have : IsNoetherianRing Γ(X, U i) := IsLocallyNoetherian.component_noetherian ⟨U i, hU⟩
  have : Module.Finite Γ(X, U i)
      ((moduleSpecΓFunctor (R := Γ(X, U i))).obj (F.restrict hU.fromSpec)) :=
    ExposeIII.affineChart_coefficients_finite F (U i) hU (P i)
  let eF : tilde ((moduleSpecΓFunctor (R := Γ(X, U i))).obj (F.restrict hU.fromSpec)) ≅
      F.restrict hU.fromSpec := asIso (F.restrict hU.fromSpec).fromTildeΓ
  have h1 := schemeClosedExt_tilde_isQuasicoherent (schemeClosedSupportPreimage hU.fromSpec Z)
    ((moduleSpecΓFunctor (R := Γ(X, U i))).obj (F.restrict hU.fromSpec)) n
    (G.restrict hU.fromSpec) inferInstance
  have h2 : (((schemeClosedExt F Z n).obj G).restrict hU.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X, U i)).ringCatSheaf).prop_of_iso
      ((schemeClosedExtIsoOfIso eF _ n).app (G.restrict hU.fromSpec) ≪≫
        ((schemeClosedExtRestrictIso hU.fromSpec F Z n).app G).symm) h1
  let e : ((schemeClosedExt F Z n).obj G).restrict (U i).ι ≅
      (((schemeClosedExt F Z n).obj G).restrict hU.fromSpec).restrict hU.isoSpec.hom :=
    (Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec.symm).app _ ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app _
  exact (SheafOfModules.isQuasicoherent (U i).toScheme.ringCatSheaf).prop_of_iso e.symm
    (by infer_instance)

end Global

end SGA.SGA2.ExposeVI
