/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.SupportedSectionsLongExact
import StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictUnit
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
import StacksFrontier.AlgebraicGeometry.ProperMapping
import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic
import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic
import StacksFrontier.AlgebraicGeometry.ReflexiveOpenEquivalence.RestrictStalk

/-!
# Local cohomology sheaves of modules on a scheme

For a scheme `X`, a subset `Z ⊆ X` and an `𝒪_X`-module `F`, the *local cohomology sheaves*
`ℋⁿ_Z(F)` (SGA 2 I.2, as `𝒪_X`-modules) are the right derived functors of the functor
`F ↦ ℋ⁰_Z(F)` of sections with support in `Z`. Here they are
`AlgebraicGeometry.Scheme.Modules.localCohomology Z n`, the right derived functors of the
Stacks Project's `supportedSectionsFunctor` on `X.Modules` (which is `i_*ℋⁿ_Z` in Stacks'
notation: a sheaf on `X`, not on `Z`).

For `Z` closed with complement `V` and `j : V ⟶ X` the inclusion, this file moves
[Stacks, Tag 0A45] (proved in Stacks for ringed spaces, `SupportedSectionsLongExact`) to
Mathlib's `Scheme.Modules.pushforward j` and `Scheme.Modules.restrictFunctor j`:

* `localCohomologyZeroIso`: `ℋ⁰_Z(F) = ker(F ⟶ j_*(F|_V))`;
* `localCohomologyOneIso`: `ℋ¹_Z(F) = coker(F ⟶ j_*(F|_V))`;
* `rightDerivedPushforwardRestrictIsoLocalCohomology`: `R^p j_*(F|_V) ≅ ℋ^{p+1}_Z(F)` for
  `p ≥ 1`;

and deduces the coherence statement used by SGA 2 VIII.2.3, (iii) ⇔ (iv)
(`forall_isCoherent_localCohomology_iff`): on a locally noetherian scheme, for `F` coherent,
`ℋⁱ_Z(F)` is coherent for all `i ≤ n` if and only if `R^i j_*(F|_V)` is coherent for all
`i < n`. Coherence is Stacks' `SheafOfModules.IsCoherent` ([Stacks, Tag 01BV]).

The local cohomology of SGA 2 I–VII (`SGA.SGA2.ExposeI.derivedUnderlineGammaZ`, on abelian
sheaves) is not compared here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open Stacks.Cohomology.SupportedComplexes Stacks.SheafOfModules.SupportedSections
open ExtensionByZeroModules Stacks.Cohomology.SectionsWithSupport

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **The local cohomology sheaves** `ℋⁿ_Z(F)` of an `𝒪_X`-module `F` along a subset `Z ⊆ X`, as
`𝒪_X`-modules: the right derived functors of sections with support in `Z`
(Stacks' `supportedSectionsFunctor`, i.e. `i_*ℋⁿ_Z`). -/
noncomputable def localCohomology (Z : Set X) (n : ℕ) : X.Modules ⥤ X.Modules :=
  (supportedSectionsFunctor X.toRingedSpace Z).rightDerived n

section Closed

/-- `ker (f ≫ e) ≅ ker f` for an isomorphism `e`. -/
private noncomputable def kernelCompIsoHom {C : Type*} [Category C] [Abelian C] {A B D : C}
    (f : A ⟶ B) (e : B ≅ D) : kernel (f ≫ e.hom) ≅ kernel f :=
  kernelCompMono f e.hom

/-- `coker (f ≫ e) ≅ coker f` for an isomorphism `e`. -/
private noncomputable def cokernelCompIsoHom {C : Type*} [Category C] [Abelian C] {A B D : C}
    (f : A ⟶ B) (e : B ≅ D) : cokernel (f ≫ e.hom) ≅ cokernel f :=
  cokernelCompIsIso f e.hom

variable (Z : Set X) (hZ : IsClosed Z)

/-- The open complement `X ∖ Z` of a closed subset, as an open of the scheme `X`: Stacks'
`openComplement` read in `X.Opens`. -/
noncomputable abbrev openComplementOf : X.Opens := openComplement (X := X.toRingedSpace) Z hZ

/-- The restriction functor of Stacks' ringed-space API on the open complement of `Z` is
Mathlib's restriction to the open subscheme. -/
theorem jStar_openComplement_eq :
    jStar (openComplement (X := X.toRingedSpace) Z hZ) X.ringCatSheaf =
      restrictFunctor (openComplementOf Z hZ).ι :=
  Stacks.Duality.OpenImmersion.jStar_eq_restrictFunctor X _

/-- The canonical map `F ⟶ j_*(F|_V)`, `V = X ∖ Z`, in Mathlib's spelling: the unit of Stacks'
`j^* ⊣ j_*` followed by the identification of `j^*` with `restrictFunctor j`. -/
noncomputable def toPushforwardRestrict (F : X.Modules) :
    F ⟶ (pushforward (openComplementOf Z hZ).ι).obj
      ((restrictFunctor (openComplementOf Z hZ).ι).obj F) :=
  (jStarAdjunction (openComplement (X := X.toRingedSpace) Z hZ) X.ringCatSheaf).unit.app F ≫
    (eqToIso (by rw [jStar_openComplement_eq Z hZ]; rfl)).hom

/-- **[Stacks, Tag 0A45], degree `0`**: `ℋ⁰_Z(F) = ker(F ⟶ j_*(F|_V))`. -/
noncomputable def localCohomologyZeroIso (F : X.Modules) :
    (localCohomology Z 0).obj F ≅ kernel (toPushforwardRestrict Z hZ F) :=
  supportedSectionsRightDerivedZeroIso X.toRingedSpace Z hZ F ≪≫
    (kernelCompIsoHom (C := X.Modules) _ _).symm

/-- **[Stacks, Tag 0A45], degree `1`**: `ℋ¹_Z(F) = coker(F ⟶ j_*(F|_V))`. -/
noncomputable def localCohomologyOneIso (F : X.Modules) :
    (localCohomology Z 1).obj F ≅ cokernel (toPushforwardRestrict Z hZ F) :=
  supportedSectionsRightDerivedOneIso X.toRingedSpace Z hZ F ≪≫
    (cokernelCompIsoHom (C := X.Modules) _ _).symm

/-- **[Stacks, Tag 0A45], degrees `≥ 2`**: `R^p j_*(F|_V) ≅ ℋ^{p+1}_Z(F)` for `p ≥ 1`. -/
noncomputable def rightDerivedPushforwardRestrictIsoLocalCohomology (F : X.Modules) (p : ℕ)
    (hp : 0 < p) :
    ((pushforward (openComplementOf Z hZ).ι).rightDerived p).obj
        ((restrictFunctor (openComplementOf Z hZ).ι).obj F) ≅
      (localCohomology Z (p + 1)).obj F :=
  eqToIso (by rw [← jStar_openComplement_eq Z hZ]; rfl) ≪≫
    restrictPushHigherDirectImageSupportedIso X.toRingedSpace Z hZ F p hp

/-- **SGA 2 VIII.2.3, (iii) ⇔ (iv)**, at the open complement of a closed `Z`: on a locally
noetherian scheme, for `F` coherent, `ℋⁱ_Z(F)` is coherent for `i ≤ n` if and only if
`R^i j_*(F|_V)` is coherent for `i < n`. See `forall_isCoherent_localCohomology_iff`. -/
theorem forall_isCoherent_localCohomology_iff_openComplementOf [IsLocallyNoetherian X]
    (F : X.Modules) [hF : F.IsCoherent] (n : ℕ) :
    (∀ i ≤ n, ((localCohomology Z i).obj F).IsCoherent) ↔
      ∀ i < n, (((pushforward (openComplementOf Z hZ).ι).rightDerived i).obj
        ((restrictFunctor (openComplementOf Z hZ).ι).obj F)).IsCoherent := by
  open Stacks.AlgebraicGeometry.ProperMapping Stacks.AlgebraicGeometry.CoherentOfFiniteType in
  open Stacks.AlgebraicGeometry.CoherentDevissage in
  set V := openComplementOf Z hZ
  set φ := toPushforwardRestrict Z hZ F
  have : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  have hFV : ((restrictFunctor V.ι).obj F).IsCoherent :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion V.ι F hF
  have : ((restrictFunctor V.ι).obj F).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have : ((pushforward V.ι).obj ((restrictFunctor V.ι).obj F)).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent V.ι _
  -- `ℋ⁰_Z(F)` is a quasi-coherent submodule of `F`, hence coherent
  have hK : (kernel φ).IsCoherent := isCoherent_of_mono_of_isQuasicoherent hF (kernel.ι φ)
  have h0 : ((localCohomology Z 0).obj F).IsCoherent := by
    have := hK
    exact isCoherent_of_iso (localCohomologyZeroIso Z hZ F)
  -- `R⁰ j_*(F|_V) = j_*(F|_V)`
  have hR0 : (((pushforward V.ι).rightDerived 0).obj ((restrictFunctor V.ι).obj F)).IsCoherent ↔
      ((pushforward V.ι).obj ((restrictFunctor V.ι).obj F)).IsCoherent :=
    ⟨fun h => by
      have := h
      exact isCoherent_of_iso ((pushforward V.ι).rightDerivedZeroIsoSelf.app _).symm,
     fun h => by
      have := h
      exact isCoherent_of_iso ((pushforward V.ι).rightDerivedZeroIsoSelf.app _)⟩
  -- `ℋ¹_Z(F) = coker φ` is coherent iff `j_*(F|_V)` is
  have h1 : ((localCohomology Z 1).obj F).IsCoherent ↔
      ((pushforward V.ι).obj ((restrictFunctor V.ι).obj F)).IsCoherent := by
    constructor
    · intro h
      have hC : (cokernel φ).IsCoherent := by
        have := h
        exact isCoherent_of_iso (localCohomologyOneIso Z hZ F).symm
      have hcoim : (Abelian.coimage φ).IsCoherent :=
        isCoherent_cokernel_modules hK hF (kernel.ι φ)
      have him : (Abelian.image φ).IsCoherent := by
        have := hcoim
        exact isCoherent_of_iso (Abelian.coimageIsoImage φ).symm
      let S := ShortComplex.mk (kernel.ι (cokernel.π φ)) (cokernel.π φ) (kernel.condition _)
      have hS : S.ShortExact :=
        { exact := S.exact_of_f_is_kernel (kernelIsKernel _) }
      exact isCoherent_X₂_of_shortExact_modules hS him hC
    · intro h
      have hC : (cokernel φ).IsCoherent := isCoherent_cokernel_modules hF h φ
      have := hC
      exact isCoherent_of_iso (localCohomologyOneIso Z hZ F)
  -- `ℋ^{p+1}_Z(F) ≅ R^p j_*(F|_V)` for `p ≥ 1`
  have hs : ∀ p, 0 < p → (((localCohomology Z (p + 1)).obj F).IsCoherent ↔
      (((pushforward V.ι).rightDerived p).obj ((restrictFunctor V.ι).obj F)).IsCoherent) :=
    fun p hp => ⟨fun h => by
      have := h
      exact isCoherent_of_iso (rightDerivedPushforwardRestrictIsoLocalCohomology Z hZ F p hp),
     fun h => by
      have := h
      exact isCoherent_of_iso (rightDerivedPushforwardRestrictIsoLocalCohomology Z hZ F p hp).symm⟩
  constructor
  · intro H i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hR0.mpr (h1.mp (H 1 (by omega)))
    · exact (hs i hi0).mp (H (i + 1) (by omega))
  · intro H i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, hi => exact h1.mpr (hR0.mp (H 0 (by omega)))
    | p + 2, hi => exact (hs (p + 1) (by omega)).mpr (H (p + 1) (by omega))

end Closed

/-- **SGA 2 VIII.2.3, (iii) ⇔ (iv)**, without regularity hypotheses: let `X` be locally
noetherian, `U ⊆ X` open with complement `Y`, `j : U ⟶ X` the inclusion and `F` a coherent
`𝒪_X`-module. Then `ℋⁱ_Y(F)` is coherent for every `i ≤ n` if and only if `R^i j_*(F|_U)` is
coherent for every `i < n`. ([Stacks, Tag 0A45] and the coherence of `ℋ⁰_Y(F)`.) -/
theorem forall_isCoherent_localCohomology_iff [IsLocallyNoetherian X] (U : X.Opens)
    (F : X.Modules) [F.IsCoherent] (n : ℕ) :
    (∀ i ≤ n, ((localCohomology (U : Set X)ᶜ i).obj F).IsCoherent) ↔
      ∀ i < n,
        (((pushforward U.ι).rightDerived i).obj ((restrictFunctor U.ι).obj F)).IsCoherent := by
  have hZ : IsClosed (U : Set X)ᶜ := U.isOpen.isClosed_compl
  have hU : openComplementOf (U : Set X)ᶜ hZ = U :=
    TopologicalSpace.Opens.ext (compl_compl (U : Set X))
  have h := forall_isCoherent_localCohomology_iff_openComplementOf (U : Set X)ᶜ hZ F n
  rwa [hU] at h

end AlgebraicGeometry.Scheme.Modules
