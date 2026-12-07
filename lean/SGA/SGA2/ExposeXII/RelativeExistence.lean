/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.ConeShortExact
import SGA.SGA2.ExposeXII.ConeCohomologyFinite
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.OpenCohomologyFiniteness

/-!
# SGA 2, Exposé XII, 3.1 over a base: the existence theorem

Let `f : X → W` be proper, `W` affine and noetherian, `L` ample on `X`, `t` a section of `L`, `X₀ = V(t)`, and
`F̂ = (F_n)` a coherent module on the formal completion of `X` along `X₀`.

* `isCompletionOfCoherent_zeroScheme_of_isRegularAlong`: if `t` is `F̂`-regular and
  `H⁰(X, F₀(-m)) = H¹(X, F₀(-m)) = 0` for `m` large, then `F̂` is the completion of a coherent module on `X`.
* `isCompletionOfCoherent_zeroScheme_of_relativeDepth`: the same if `F₀` is flat over `W` and if, on every fibre, `F₀` has
  depth `≥ 2` at the closed points. This is XII.3.1 over an affine base.

SGA's proof for a general base uses the direct image of `F̂`. Here the proof goes through the cone of `X`, as in SGA's
seminar.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.GradedSections (sectionRing)
open Stacks.AmpleFiniteAvoidance (grading)
open Stacks.SectionRingProjMorphism (projHomOfIsAmple)
open Stacks.LefschetzCone Stacks.Algebraization

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- The existence theorem: let `X` be proper over a noetherian ring, `L` ample, `t ∈ Γ(X, L)`, `X₀ = V(t)` and
`F̂ = (F_n)` a coherent module on the completion of `X` along `X₀`. If `t` is `F̂`-regular, and if
`H⁰(X, F₀(m)) = H¹(X, F₀(m)) = 0` for all `m` below some bound, then `F̂` is the completion of a coherent module. -/
theorem isCompletionOfCoherent_zeroScheme_of_isRegularAlong {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤)) (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L t))
    (hF : IsRegularAlong (zeroScheme X L t) F.obj)
    (hvan : ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ 1,
      IsZero (Hgroup X.ringCatSheaf ⊤ i (Stacks.Divisors.twistPow L (F.obj.obj (op 0)) m))) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    IsCompletionOfCoherent (zeroScheme X L t) F := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing (sectionRing L) := isNoetherianRing_sectionRing f L hL
  have : IsIso (projHomOfIsAmple L hL) := Stacks.SectionRingProjIso.isIso_projHomOfIsAmple_of_isProper L hL f
  have hcoh : ∀ n, SheafOfModules.IsCoherent (F.obj.obj (op n)) := fun n ↦ F.property.isCoherent n
  have hfin : ∀ n : ℕ, Module.Finite (sectionRing L) (Stacks.TwistedSections.twistModule (F.obj.obj (op n)) L) :=
    fun n ↦
      have := hcoh n
      Stacks.AlgebraicGeometry.ProperAmpleCohomology.moduleFinite_twistModule_of_isCoherent f _ L hL
  refine isCompletionOfCoherent_of_canonicallyExtends L hL t F hfin ?_
  -- the cohomology of `F₀` on the cone
  let S := coneSituation L t
  let M : ModuleCat.{u} (CommRingCat.of S.A) :=
    ModuleCat.of _ (Stacks.TwistedSections.twistModule (F.obj.obj (op 0)) L)
  have hM : Module.Finite (CommRingCat.of S.A) M := hfin 0
  have hbase : ∀ p : ℕ, p ≤ 1 → Module.Finite S.A
      (Stacks.LocalCohomologySequence.complementCohomologyBase (A := CommRingCat.of S.A) S.a M p) := fun p hp ↦
    have := hcoh 0
    (Stacks.LocalCohomologySequence.finite_complementCohomologyBase_iff_finite_localCohomology
      (A := CommRingCat.of S.A) S.a M p).2
      (finite_localCohomologyWithSupportIn_twistModule L f hL (F.obj.obj (op 0)) hvan _ (by omega))
  have hsys : SheafOfModules.IsCoherent ((coneSystem L hL t F hfin).obj.obj (op 0)) := (coneSystem L hL t F hfin).property.isCoherent 0
  have hqc : (systemObj S (coneSystem L hL t F hfin) 0).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent (systemObj S (coneSystem L hL t F hfin) 0)
  have e : (AlgebraicGeometry.tilde M).restrict S.U.ι ≅ systemObj S (coneSystem L hL t F hfin) 0 :=
    (coneSystemSheafIso L hL t F hfin).symm.app (op 0)
  have hopen : ∀ p : ℕ, p ≤ 1 →
      Module.Finite S.A ((openCohomologyFunctor S p).obj (systemObj S (coneSystem L hL t F hfin) 0)) := fun p hp ↦
    finite_openCohomology_of_finite_complementCohomologyBase S _ M e p (hbase p hp)
  exact canonicallyExtends_of_principal_shortExactSequences S (coneSystem L hL t F hfin) (sectionElt L t) rfl
    (hasPrincipalShortExactSequences_coneSystem L hL t F hF hfin)
    (finite_globalSectionsSystem_zero_of_finite_openCohomology S _ (hopen 0 zero_le_one)) (hopen 1 le_rfl)

end Monoidal

/-- **XII.3.1** over an affine base: let `f : X → W` be proper, `W` affine and noetherian, `L` ample on `X`, `t ∈ Γ(X, L)`,
`X₀ = V(t)`, and `F̂ = (F_n)` a coherent module on the formal completion of `X` along `X₀`. Suppose that `t` is
`F̂`-regular, that `F₀` is flat over `W`, and that, on every fibre, `F₀` has depth `≥ 2` at the closed points. Then `F̂` is
the completion of a coherent module on `X`.

Compared with SGA: `W` is affine (in SGA: noetherian, with an ample invertible module); `f` is proper with an ample
module (in SGA: projective). SGA's hypotheses a) and b) (`F̂` is flat over `S`, and `t` is regular on the fibres of `F̂`)
imply that `t` is `F̂`-regular and that `F₀` is flat; see `isRegularAlong_of_fibres`. -/
theorem isCompletionOfCoherent_zeroScheme_of_relativeDepth {X W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W]
    (f : X ⟶ W) [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤)) (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L t))
    (hF : IsRegularAlong (zeroScheme X L t) F.obj)
    (hflat : IsFlatOver f.toLRSHom.toShHom (F.obj.obj (op 0)))
    (hdepth : HasRelativeDepthGT f (F.obj.obj (op 0)) 1) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    IsCompletionOfCoherent (zeroScheme X L t) F := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (F.obj.obj (op 0)) := F.property.isCoherent 0
  have : IsNoetherianRing Γ(W, ⊤) := inferInstance
  let g : X ⟶ Spec (.of Γ(W, ⊤)) := f ≫ W.isoSpec.hom
  exact isCompletionOfCoherent_zeroScheme_of_isRegularAlong g L hL t F hF
    (exists_isZero_Hgroup_twistPow_of_relativeDepth f L hL _ hflat 1 hdepth)

end SGA.SGA2.ExposeXII
