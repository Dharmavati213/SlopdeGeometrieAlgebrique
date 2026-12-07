/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.AlgebraicGeometry.AffineScheme
import StacksFrontier.Homology.Perfect.Regular
import StacksFrontier.Algebra.Homology.ProjectiveDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.StalkTorAmplitude

/-!
# Projective dimension over regular rings

* `IsRegularRing.exists_hasProjectiveDimensionLE`: a finite module over a regular (noetherian)
  ring, possibly of infinite Krull dimension, has finite projective dimension. It is perfect
  ([Stacks, Tag 066Z]), so it has a finite resolution by finite projective modules
  ([Stacks, Tag 066Q]).
* `ModuleCat.hasProjectiveDimensionLE_of_isLocalizedModule`: projective dimension does not grow
  under localization at a prime, for any model of the localized ring and module.
* `AlgebraicGeometry.IsAffineOpen.isRegularRing`: the ring of sections of a locally noetherian
  scheme with regular local rings over an affine open is regular.
-/

universe u

open CategoryTheory

/-- A finite module over a regular ring has finite projective dimension. (No bound on the Krull
dimension of the ring is assumed.) -/
theorem IsRegularRing.exists_hasProjectiveDimensionLE {R : Type u} [CommRing R] [IsRegularRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have hM : StacksDraft.Perfect.IsPerfectModule (R := R) M :=
    (StacksDraft.Perfect.isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology.{u,
      u} (R := R)).1 M |>.mpr inferInstance
  obtain ⟨d, F, hF, hzero⟩ :=
    (StacksDraft.Perfect.isPerfectModule_iff_exists_finite_projective_resolution (R := R) M).mp hM
  let G : (isProjective (ModuleCat.{u} R)).LeftResolution (ModuleCat.of R M) :=
    { complex := F.complex
      property i := by
        have : Module.Projective R (F.complex.X i) := (hF i).2
        exact ModuleCat.projective_of_categoryTheory_projective (F.complex.X i)
      π := F.π
      quasiIso := F.quasiIso }
  have hres : ∃ G : (isProjective (ModuleCat.{u} R)).LeftResolution (ModuleCat.of R M),
      ∀ i, d < i → Limits.IsZero (G.complex.X i) := ⟨G, hzero⟩
  exact ⟨d, ((hasProjectiveDimensionLE_tfae_leftResolution (ModuleCat.of R M) d).out 2 1).mp hres⟩

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Projective dimension does not grow under localization at a prime: `S` is any localization of
`R` at `p` and `N` any localization of `M` at `p`. -/
theorem ModuleCat.hasProjectiveDimensionLE_of_isLocalizedModule {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) [hf : IsLocalizedModule p.primeCompl f] (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of R M) n] :
    HasProjectiveDimensionLE (ModuleCat.of S N) n := by
  let M' := (ModuleCat.of R M).localizedModule p.primeCompl
  have hM' : HasProjectiveDimensionLE M' n :=
    ModuleCat.localizedModule_hasProjectiveDimensionLE n p.primeCompl (ModuleCat.of R M)
  let g := (ModuleCat.of R M).localizedModuleMkLinearMap p.primeCompl
  have hg : IsLocalizedModule p.primeCompl g :=
    (ModuleCat.of R M).localizedModule_isLocalizedModule p.primeCompl
  let e : Localization p.primeCompl ≃ₐ[R] S := IsLocalization.algEquiv p.primeCompl _ _
  let e₁ : M' ≃ₗ[R] N := IsLocalizedModule.linearEquiv p.primeCompl g f
  have hsmul : ∀ (a : Localization p.primeCompl) (m : M'), e₁ (a • m) = e a • e₁ m := by
    intro a m
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.primeCompl a
    -- multiply by `s`
    have hinj := IsLocalizedModule.smul_injective f s
    refine hinj ?_
    have h1 : (s : R) • (a • m) = r • m := by
      rw [← algebraMap_smul (Localization p.primeCompl) (s : R) (a • m), smul_smul, mul_comm, hrs,
        algebraMap_smul]
    have h2 : (s : R) • (e a • e₁ m) = r • e₁ m := by
      rw [← algebraMap_smul S (s : R) (e a • e₁ m), smul_smul, ← e.commutes, ← map_mul, mul_comm,
        hrs, e.commutes, algebraMap_smul]
    change (s : R) • e₁ (a • m) = (s : R) • (e a • e₁ m)
    rw [h2, ← map_smul, h1, map_smul]
  let e' : M' ≃ₛₗ[RingHomClass.toRingHom e.toRingEquiv] N :=
    { e₁ with map_smul' := hsmul }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (R := Localization p.primeCompl)
    (R' := S) (M := M') (N := ModuleCat.of S N) e.toRingEquiv e' n

open AlgebraicGeometry in
/-- The ring of sections over an affine open of a locally noetherian scheme with regular local
rings is regular. -/
theorem AlgebraicGeometry.IsAffineOpen.isRegularRing {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) {U : X.Opens} (hU : IsAffineOpen U) :
    IsRegularRing Γ(X, U) := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine isRegularRing_iff.mpr fun p hp => ?_
  let y : PrimeSpectrum Γ(X, U) := ⟨p, hp⟩
  have hy : hU.fromSpec.base y ∈ U := by
    have h := Set.mem_range_self (f := hU.fromSpec.base) y
    rwa [hU.range_fromSpec] at h
  let : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec.base y)) :=
    X.presheaf.algebra_section_stalk ⟨hU.fromSpec.base y, hy⟩
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec.base y)) y.asIdeal :=
    hU.isLocalization_stalk' y hy
  have := hX (hU.fromSpec.base y)
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv y.asIdeal.primeCompl
    (X.presheaf.stalk (hU.fromSpec.base y)) (Localization.AtPrime p)).toRingEquiv
