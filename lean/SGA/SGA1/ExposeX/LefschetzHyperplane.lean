/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.LefschetzAmpleSection
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace

/-!
# SGA 1, Exposé X, 2.10, 2.11 and 2.13 for a hyperplane section `X ×_{ℙʳ} H`

SGA 1 X.2.10–2.11: let `X` be proper over an algebraically closed field `k`, irreducible and
normal, `g : X ⟶ ℙʳ_k` a morphism with `dim g(X) ≥ 2`, `H` a hyperplane of `ℙʳ_k` and
`Y = X ×_{ℙʳ} H`. Then `Y` is connected, `π₁(Y) → π₁(X)` is surjective, and for every connected
étale covering `X'` of `X` the covering `Y' = X' ×_X Y` of `Y` is connected. X.2.13 (the
Lefschetz theorem): if `dim g(X) ≥ 3`, `g` is an immersion and `X` is regular, `π₁(Y) → π₁(X)` is
an isomorphism.

`SGA.SGA1.ExposeX.LefschetzAmpleSection` proves these statements for the zero scheme `Z(t)` of a
global section `t` of an ample invertible sheaf on `X`. This file identifies SGA's
`Y = X ×_{ℙʳ} H` with such a zero scheme when `g` is affine (for instance finite, or a closed
immersion), and so proves X.2.10, X.2.11 and X.2.13 in SGA's hyperplane form for such `g`.

## The objects

* `ℙʳ_k` is `Proj k[T₀, …, T_r]` (`AlgebraicGeometry.Proj` of
  `MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k`; this is also the repository's
  `projectiveSpaceOfRing (.of k) r`), and `𝒪(1)` is its twisting sheaf.
* A hyperplane is `Stacks.ProjectiveSpace.hyperplane l`, the zero scheme of the global section of
  `𝒪(1)` given by a homogeneous form `l` of degree one ([Stacks, Tag 089Z]); `Y` is the fibre
  product `pullback g (hyperplane l).subschemeι`, with its projection `pullback.fst` to `X`.
  SGA's hyperplanes are those with `l ≠ 0`; the theorems hold for every `l` (for `l = 0`,
  `Y = X`).

## The argument

For `g : X ⟶ P` and a section `s` of an invertible sheaf `L` on `P`, the zero scheme of `g^* s`
is the inverse image `g⁻¹(Z(s))` ([Stacks, Tag 0B6Y], `Stacks.Divisors.zeroScheme_pullback`),
which is `X ×_P Z(s)` (`AlgebraicGeometry.Scheme.IdealSheafData.comapIso`). If `g` is affine and
`L` ample, `g^* L` is ample (`AlgebraicGeometry.Scheme.Modules.isAmple_pullback_of_isAffineHom`,
compared with `Stacks.Ample.IsAmple` by `Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple`),
and `𝒪(1)` is ample on `ℙʳ_k` (`Stacks.ProjectiveSpace.isAmple_twistingSheaf_one`). So the
results of `LefschetzAmpleSection` apply to `Z(g^* ℓ)` and are carried to `X ×_{ℙʳ} H` along the
isomorphism, which lies over `X`.

## How the statements differ from SGA

* `g` is assumed affine (SGA: any morphism). For `g` finite, which covers SGA's immersions of a
  proper `X` and the finite morphism SGA uses for X.2.9, this is no restriction. For `g` not
  finite, `g^*𝒪(1)` is not ample and the zero-scheme theorems do not apply directly; X.2.10 and
  X.2.11 for an arbitrary `k`-morphism `g` are reduced to the finite case by Stein factorization
  in `SGA.SGA1.ExposeX.LefschetzHyperplaneStein`, with SGA's hypothesis `dim g(X) ≥ 2`.
* The dimension hypothesis is on `X` (`2 ≤ dim X`, resp. `3 ≤ dim X`) instead of on `g(X)`; the
  two agree for `g` finite.
* `k` is any field (SGA: algebraically closed), and `g` need not be a `k`-morphism.
* X.2.13 asks for all local rings of `X` regular and `g` affine; SGA asks for `X` regular and `g`
  an immersion (`connectedSpace_and_bijective_map_hyperplaneSection_of_isImmersion` is that case).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open SGA.SGA1.ExposeV

section ZeroSchemeOfTarget

variable (k : Type u) [Field k] {X P : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (g : X ⟶ P) [IsAffineHom g] (L : P.Modules) [Stacks.Ample.IsInvertibleModule P L]
  (hL : Stacks.Ample.IsAmple P L) (s : Γ(L, ⊤))

include f hL in
/-- The pullback of an ample invertible sheaf along an affine morphism `g : X ⟶ P` with `X`
proper over a field is ample. -/
theorem isAmple_pullback_of_isAffineHom :
    Stacks.Ample.IsAmple X ((Scheme.Modules.pullback g).obj L) :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mp
    (Scheme.Modules.isAmple_pullback_of_isAffineHom g L
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P L).mpr hL))

include f hL in
/-- X.2.10–2.11, the key assertion, for the inverse image `Y = X ×_P Z(s)` of the zero scheme of a
section `s` of an ample invertible sheaf on `P` under an affine morphism `g : X ⟶ P`, with `X`
normal, integral, of dimension `≥ 2` and proper over a field: `X' ↦ X' ×_X Y` is fully faithful
on étale coverings. SGA's `X ×_{ℙʳ} H` is the case `P = ℙʳ_k`, `L = 𝒪(1)`
(`fullyFaithful_pullback_hyperplaneSection`). -/
theorem fullyFaithful_pullback_fst_zeroScheme [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) :
    Nonempty (FEt.pullback (pullback.fst g (zeroScheme P L s).subschemeι)).FullyFaithful := by
  obtain ⟨h⟩ := fullyFaithful_pullback_zeroScheme k f _
    (isAmple_pullback_of_isAffineHom k f g L hL) (pullbackGlobalSections g L s) hX h2
  have hZ : zeroScheme X ((Scheme.Modules.pullback g).obj L) (pullbackGlobalSections g L s) =
      (zeroScheme P L s).comap g :=
    Stacks.Divisors.zeroScheme_pullback g L s
  rw [hZ] at h
  exact ⟨(h.comp (Functor.FullyFaithful.ofFullyFaithful (FEt.pullback _))).ofIso
    (MorphismProperty.Over.pullbackComp _ _ _
      ((zeroScheme P L s).comapIso_inv_subschemeι g).symm).symm⟩

include f hL in
/-- X.2.13 ([Stacks, Tag 0ELE]) for the inverse image `Y = X ×_P Z(s)` of the zero scheme of a
section `s` of an ample invertible sheaf on `P` under an affine morphism `g : X ⟶ P`, with `X`
integral, of dimension `≥ 3`, proper over a field, all of whose local rings are regular:
`X' ↦ X' ×_X Y` is an equivalence on étale coverings. -/
theorem isEquivalence_pullback_fst_zeroScheme [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X) :
    (FEt.pullback (pullback.fst g (zeroScheme P L s).subschemeι)).IsEquivalence := by
  have h := isEquivalence_pullback_zeroScheme k f _
    (isAmple_pullback_of_isAffineHom k f g L hL) (pullbackGlobalSections g L s) hX h3
  have hZ : zeroScheme X ((Scheme.Modules.pullback g).obj L) (pullbackGlobalSections g L s) =
      (zeroScheme P L s).comap g :=
    Stacks.Divisors.zeroScheme_pullback g L s
  rw [hZ] at h
  rw [← (zeroScheme P L s).comapIso_inv_subschemeι g]
  exact FEt.isEquivalence_pullback_comp _ _

end ZeroSchemeOfTarget

section Hyperplane

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] {r : ℕ}

/-- `𝒪(1)` on `ℙʳ_k = Proj k[T₀, …, T_r]` is invertible. -/
instance isInvertibleModule_twistingSheafModule_one :
    Stacks.Ample.IsInvertibleModule
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k))
      (ProjectiveSpectrum.Proj.twistingSheafModule
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ((1 : ℕ) : ℤ)) :=
  Stacks.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule k r 1

/-- `𝒪(1)` on `ℙʳ_k = Proj k[T₀, …, T_r]` is ample. -/
theorem isAmple_twistingSheafModule_one :
    Stacks.Ample.IsAmple
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k))
      (ProjectiveSpectrum.Proj.twistingSheafModule
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ((1 : ℕ) : ℤ)) :=
  Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k r

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (g : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k))
  [IsAffineHom g] (l : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 1)

include f in
/-- X.2.10–2.11, the key assertion: let `X` be a normal integral scheme of dimension `≥ 2`, proper
over a field `k`, `g : X ⟶ ℙʳ_k` an affine morphism (e.g. finite), `H` the hyperplane of a
linear form `l` and `Y = X ×_{ℙʳ} H`. Then `X' ↦ X' ×_X Y` is fully faithful on étale coverings.

Compared with SGA: `g` affine and `dim X ≥ 2` in place of `dim g(X) ≥ 2` (the same for `g`
finite); `k` any field; see the module docstring. -/
theorem fullyFaithful_pullback_hyperplaneSection [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) :
    Nonempty (FEt.pullback
      (pullback.fst g (Stacks.ProjectiveSpace.hyperplane l).subschemeι)).FullyFaithful :=
  fullyFaithful_pullback_fst_zeroScheme k f g _ (isAmple_twistingSheafModule_one k) _ hX h2

include f in
/-- X.2.10, first assertion: let `X` be a normal integral scheme of dimension `≥ 2`, proper over a
field `k`, `g : X ⟶ ℙʳ_k` an affine morphism (e.g. finite) and `H` the hyperplane of a linear
form `l`. Then `Y = X ×_{ℙʳ} H` is connected.

Compared with SGA: `g` affine and `dim X ≥ 2` in place of `dim g(X) ≥ 2` (the same for `g`
finite); `k` any field. -/
theorem connectedSpace_hyperplaneSection [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) :
    ConnectedSpace ↥(pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι) := by
  obtain ⟨h⟩ := fullyFaithful_pullback_hyperplaneSection k f g l hX h2
  have := h.full
  have := h.faithful
  exact connectedSpace_of_full_of_faithful_pullback (pullback.fst g _)

include f in
/-- X.2.10, second assertion: let `X` be a normal integral scheme of dimension `≥ 2`, proper over
a field `k`, `g : X ⟶ ℙʳ_k` an affine morphism (e.g. finite), `H` the hyperplane of a linear form
`l` and `i : Y = X ×_{ℙʳ} H ⟶ X` the projection. Then for every geometric point `y` of `Y`,
`π₁(Y, y) → π₁(X, i(y))` is surjective.

Compared with SGA: `g` affine and `dim X ≥ 2` in place of `dim g(X) ≥ 2` (the same for `g`
finite); `k` any field. -/
theorem surjective_map_hyperplaneSection [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim X) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι) :
    Function.Surjective (etaleFundamentalGroup.map Ω (pullback.fst g _) y) := by
  obtain ⟨h⟩ := fullyFaithful_pullback_hyperplaneSection k f g l hX h2
  have := h.full
  have := connectedSpace_hyperplaneSection k f g l hX h2
  exact surjective_map_of_full (pullback.fst g _) Ω y

include f in
/-- X.2.11: let `X` be a normal integral scheme of dimension `≥ 2`, proper over a field `k`,
`g : X ⟶ ℙʳ_k` an affine morphism (e.g. finite), `H` the hyperplane of a linear form `l` and
`Y = X ×_{ℙʳ} H`. For every connected étale covering `X'` of `X`, the induced covering
`Y' = X' ×_X Y` of `Y` is connected.

Compared with SGA: `g` affine and `dim X ≥ 2` in place of `dim g(X) ≥ 2` (the same for `g`
finite); `k` any field. -/
theorem connectedSpace_pullback_hyperplaneSection [IsIntegral X]
    (hX : ExposeI.IsNormalScheme X) (h2 : 2 ≤ topologicalKrullDim X) (X' : FEt X)
    [ConnectedSpace X'.left] :
    ConnectedSpace
      ↥(pullback X'.hom (pullback.fst g (Stacks.ProjectiveSpace.hyperplane l).subschemeι)) := by
  obtain ⟨h⟩ := fullyFaithful_pullback_hyperplaneSection k f g l hX h2
  have := h.full
  have := connectedSpace_hyperplaneSection k f g l hX h2
  exact connectedSpace_pullback_of_full (pullback.fst g _) X'

include f in
/-- X.2.13 (the Lefschetz theorem), on étale coverings: let `X` be an integral scheme of dimension
`≥ 3`, proper over a field `k`, all of whose local rings are regular, `g : X ⟶ ℙʳ_k` an affine
morphism (e.g. a closed immersion), `H` the hyperplane of a linear form `l` and
`Y = X ×_{ℙʳ} H`. Then `X' ↦ X' ×_X Y` is an equivalence on étale coverings.

Compared with SGA: `g` affine in place of an immersion, `dim X ≥ 3` in place of `dim g(X) ≥ 3`
(the same for `g` finite); `k` any field. -/
theorem isEquivalence_pullback_hyperplaneSection [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X) :
    (FEt.pullback
      (pullback.fst g (Stacks.ProjectiveSpace.hyperplane l).subschemeι)).IsEquivalence :=
  isEquivalence_pullback_fst_zeroScheme k f g _ (isAmple_twistingSheafModule_one k) _ hX h3

include f in
/-- X.2.13 (the Lefschetz theorem): let `X` be an integral scheme of dimension `≥ 3`, proper over a
field `k`, all of whose local rings are regular, `g : X ⟶ ℙʳ_k` an affine morphism (e.g. a
closed immersion), `H` the hyperplane of a linear form `l` and `i : Y = X ×_{ℙʳ} H ⟶ X` the
projection. Then `Y` is connected and for every geometric point `y` of `Y`,
`π₁(Y, y) → π₁(X, i(y))` is an isomorphism.

Compared with SGA: `g` affine in place of an immersion, `dim X ≥ 3` in place of `dim g(X) ≥ 3`
(the same for `g` finite); `k` any field. -/
theorem connectedSpace_and_bijective_map_hyperplaneSection [IsIntegral X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X) :
    ConnectedSpace ↥(pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι) ∧
      ∀ (Ω : Type u) [Field Ω]
        (y : Spec (.of Ω) ⟶ pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι),
        Function.Bijective (etaleFundamentalGroup.map Ω (pullback.fst g _) y) := by
  have := isEquivalence_pullback_hyperplaneSection k f g l hX h3
  exact ⟨connectedSpace_of_full_of_faithful_pullback (pullback.fst g _),
    fun Ω _ y ↦ bijective_map_of_isEquivalence (pullback.fst g _) Ω y⟩

omit [IsAffineHom g] in
/-- A `k`-immersion `g` of a proper `k`-scheme into `ℙʳ_k` is a closed immersion, hence an affine
morphism, to which the theorems of this file apply. -/
theorem isAffineHom_of_isImmersion [IsImmersion g]
    (hg : g ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k
        ↥(MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 0))) = f) :
    IsAffineHom g := by
  have : IsProper (g ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k
        ↥(MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 0)))) := hg ▸ ‹IsProper f›
  have : IsProper g := IsProper.of_comp g
    (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k
        ↥(MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 0))))
  have : IsClosedImmersion g := .of_isPreimmersion g g.isClosedMap.isClosed_range
  infer_instance

omit [IsAffineHom g] in
include f in
/-- X.2.13 (the Lefschetz theorem), in SGA's form: let `X` be an integral scheme of dimension
`≥ 3`, proper over a field `k`, all of whose local rings are regular, `g : X ⟶ ℙʳ_k` a
`k`-immersion, `H` the hyperplane of a linear form `l` and `i : Y = X ×_{ℙʳ} H ⟶ X` the
projection. Then `Y` is connected and for every geometric point `y` of `Y`,
`π₁(Y, y) → π₁(X, i(y))` is an isomorphism.

Compared with SGA: `k` is any field (SGA: algebraically closed); `dim X = dim g(X)` since `g` is
an immersion. -/
theorem connectedSpace_and_bijective_map_hyperplaneSection_of_isImmersion [IsIntegral X]
    [IsImmersion g]
    (hg : g ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k
        ↥(MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 0))) = f)
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (h3 : 3 ≤ topologicalKrullDim X) :
    ConnectedSpace ↥(pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι) ∧
      ∀ (Ω : Type u) [Field Ω]
        (y : Spec (.of Ω) ⟶ pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι),
        Function.Bijective (etaleFundamentalGroup.map Ω (pullback.fst g _) y) :=
  have := isAffineHom_of_isImmersion k f g hg
  connectedSpace_and_bijective_map_hyperplaneSection k f g l hX h3

end Hyperplane

end SGA.SGA1.ExposeX
