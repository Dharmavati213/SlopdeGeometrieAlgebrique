/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/BoundedBelowDerivedDirectImage.lean
-- They were changed for this repository.
import StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.BoundedBelowUnconditional
import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.CompactificationShriek

/-!
# A truncated Leray argument for direct images of coherent modules

Let `g : U ⟶ X` be quasi-compact and quasi-separated, `f : X ⟶ S` proper with `S` locally
noetherian, `F` an `𝒪_U`-module and `n ≥ 0`. If `Rⁱ g_* F` is coherent for every `i ≤ n`, then
`Rⁱ (g ≫ f)_* F` is coherent for every `i ≤ n`
(`AlgebraicGeometry.isCoherent_rightDerived_comp_of_isProper`).

This is the consequence of the Leray spectral sequence `Rᵖ f_* Rᵠ g_* F ⇒ Rᵖ⁺ᵠ (g ≫ f)_* F` used
in SGA 2 VIII.3.1 and XII.5.1 (a first-quadrant spectral sequence whose `E₂` terms are coherent in
the rows `q ≤ n` has coherent abutment in degrees `≤ n`). It is proved here without
spectral sequences, in the derived category `D(𝒪_X)`, as the Stacks Project proves
[Stacks, Tag 0D0B]: with `E = R g_* F`, `R(g ≫ f)_* F = Rf_* E` ([Stacks, Tag 0D5T]); the
truncation triangle `τ_{≤i}E → E → τ_{≥i+1}E` and the left `t`-exactness of `Rf_*` give
`Hⁱ(Rf_* E) ≅ Hⁱ(Rf_* τ_{≤i}E)`, and `τ_{≤i}E` is bounded with coherent cohomology sheaves, so
`Rf_* τ_{≤i}E` has coherent cohomology by dévissage along truncation triangles and
[Stacks, Tag 02O5] (`AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent`).

## Main results

* `AlgebraicGeometry.derivedCategoryB_derivedPushforward_of_bounded`: for `f` proper over a
  locally noetherian base and `E ∈ D(𝒪_X)` bounded with coherent cohomology sheaves, `Rf_* E`
  has coherent cohomology sheaves ([Stacks, Tag 08E2] without the boundedness of `Rf_* E`, which
  needs `S` quasi-compact).
* `AlgebraicGeometry.isCoherent_homology_derivedPushforward_of_isGE`: the truncated version, for
  `E` bounded below with `Hʲ(E)` coherent for `j ≤ n`.
* `AlgebraicGeometry.isCoherent_rightDerived_comp_of_isProper`: the truncated Leray statement
  for modules.
-/

universe u

open CategoryTheory Limits Pretriangulated Stacks.AlgebraicGeometry.ProperSupportCoherent

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Coherence is invariant under isomorphism, for modules on a scheme. -/
private lemma isCoherent_of_modules_iso {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    (hN : SheafOfModules.IsCoherent N) : SheafOfModules.IsCoherent M :=
  Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := Y.ringCatSheaf) e

/-- A zero module on a scheme is coherent. -/
private lemma isCoherent_of_modules_isZero {Y : Scheme.{u}} {M : Y.Modules} (hM : IsZero M) :
    SheafOfModules.IsCoherent M :=
  Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero (R := Y.ringCatSheaf) hM

/-- `Hʲ(τ_{≤n} E)` is coherent if `j > n` (it is zero) or if `Hʲ(E)` is coherent. -/
private lemma isCoherent_homology_truncLE {Y : Scheme.{u}} (E : DerivedCategory Y.Modules)
    (n j : ℤ) (h : j ≤ n →
      SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor Y.Modules j).obj E)) :
    SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor Y.Modules j).obj
      ((DerivedCategory.TStructure.t.truncLE n).obj E)) := by
  by_cases hj : j ≤ n
  · have := isIso_homology_truncLE E n j hj
    exact isCoherent_of_modules_iso (asIso ((DerivedCategory.homologyFunctor Y.Modules j).map
      ((DerivedCategory.TStructure.t.truncLEι n).app E))) (h hj)
  · exact isCoherent_of_modules_isZero (DerivedCategory.isZero_of_isLE _ n j (by omega))

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]

/-- The objects of `D(𝒪_S)` whose cohomology sheaves are all coherent. -/
local notation "DCoh" S => DerivedCategoryB.derivedCategoryB (fun N : Scheme.Modules S =>
  SheafOfModules.IsCoherent N)

/-- `Rf_*(M[c])` has coherent cohomology sheaves for `f` proper over a locally noetherian base and
`M` coherent: `Hⁱ(Rf_*(M[0])) = Rⁱ f_* M` ([Stacks, Tag 02O5]), and shifts. -/
theorem derivedCategoryB_derivedPushforward_singleFunctor (M : X.Modules)
    (hM : SheafOfModules.IsCoherent M) (c : ℤ) :
    (DCoh S) ((derivedPushforwardModules f).obj
      ((DerivedCategory.singleFunctor X.Modules c).obj M)) := by
  have hzero : (DCoh S) ((derivedPushforwardModules f).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)) := by
    intro i
    have e := (nonempty_homology_derivedPushforward_single_zero f M i).some
    by_cases hi : i < 0
    · exact isCoherent_of_modules_isZero
        (IsZero.of_iso
          (Stacks.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f M i hi) e)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      exact isCoherent_of_modules_iso e
        (ProperCoherenceWitness.higherDirectImageIsCoherent X S f ‹_› ‹_› M hM k)
  have hshift : (DCoh S) ((shiftFunctor (DerivedCategory S.Modules) (-c)).obj
      ((derivedPushforwardModules f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M))) :=
    DerivedCategoryB.derivedCategoryB_shift_mem _ (isCoherent_isWeakSerre S) (-c) hzero
  refine (DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms
    (fun N : S.Modules => SheafOfModules.IsCoherent N) (isCoherent_isWeakSerre S)).of_iso ?_ hshift
  exact (((derivedPushforwardModules f).commShiftIso (-c)).app
      ((DerivedCategory.singleFunctor X.Modules 0).obj M)).symm ≪≫
    (derivedPushforwardModules f).mapIso
      (((DerivedCategory.singleFunctors X.Modules).shiftIso (-c) c 0 (by omega)).app M)

/-- **`Rf_* E` has coherent cohomology sheaves for `E` bounded with coherent cohomology
sheaves**, `f` proper over a locally noetherian base. Induction on the length of the window
`[a, a + k]` of `E`, along the truncation triangles; coherent modules form a weak Serre
subcategory ([Stacks, Tag 01BY]), so the objects of `D(𝒪_S)` with coherent cohomology form a
triangulated subcategory. -/
theorem derivedCategoryB_derivedPushforward_of_bounded :
    ∀ (k : ℕ) (a : ℤ) (E : DerivedCategory X.Modules),
      (∀ j : ℤ, a ≤ j →
        SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules j).obj E)) →
      E.IsGE a → E.IsLE (a + (k : ℤ)) →
      (DCoh S) ((derivedPushforwardModules f).obj E) := by
  intro k
  induction k with
  | zero =>
    intro a E hE hGE hLE
    have hLE' : E.IsLE a :=
      DerivedCategory.TStructure.t.isLE_of_le E (a + ((0 : ℕ) : ℤ)) a (by omega)
    obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E a
    have hM : SheafOfModules.IsCoherent M :=
      isCoherent_of_modules_iso ((DerivedCategory.homologyFunctor X.Modules a).mapIso e ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules a).app M).symm
        (hE a le_rfl)
    exact (DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms
        (fun N : S.Modules => SheafOfModules.IsCoherent N) (isCoherent_isWeakSerre S)).of_iso
      ((derivedPushforwardModules f).mapIso e).symm
      (derivedCategoryB_derivedPushforward_singleFunctor f M hM a)
  | succ k ih =>
    intro a E hE hGE hLE
    have hT : (DerivedCategory.TStructure.t.triangleLEGE a (a + 1) rfl).obj E ∈
        distTriang (DerivedCategory X.Modules) :=
      DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E
    have h₁ : (DCoh S) ((derivedPushforwardModules f).obj
        ((DerivedCategory.TStructure.t.truncLE a).obj E)) := by
      refine ih a _ (fun j hj => ?_) inferInstance
        (DerivedCategory.TStructure.t.isLE_of_le _ a (a + (k : ℤ)) (by omega))
      exact isCoherent_homology_truncLE E a j fun _ => hE j hj
    have h₃ : (DCoh S) ((derivedPushforwardModules f).obj
        ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E)) := by
      have hb : ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E).IsLE (a + 1 + (k : ℤ)) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (a + ((k + 1 : ℕ) : ℤ)) (a + 1 + (k : ℤ))
          (by push_cast; omega)
      refine ih (a + 1) _ (fun j hj => ?_) inferInstance hb
      have := isIso_homology_truncGE E (a + 1) j hj
      exact isCoherent_of_modules_iso (asIso ((DerivedCategory.homologyFunctor X.Modules j).map
        ((DerivedCategory.TStructure.t.truncGEπ (a + 1)).app E))).symm (hE j (by omega))
    exact DerivedCategoryB.derivedCategoryB_mem_obj₂_of_distinguished _ (isCoherent_isWeakSerre S)
      _ ((derivedPushforwardModules f).map_distinguished _ hT) h₁ h₃

/-- **Truncated coherence of `Rf_*`**: let `f` be proper over a locally noetherian base, `E` an
object of `D(𝒪_X)` lying in degrees `≥ b` and `n` an integer such that `Hʲ(E)` is coherent for
`j ≤ n`. Then `Hⁿ(Rf_* E)` is coherent. (The argument of [Stacks, Tag 0D0B] at a single degree.) -/
theorem isCoherent_homology_derivedPushforward_of_isGE (E : DerivedCategory X.Modules) (b : ℤ)
    (hGE : E.IsGE b) (n : ℤ)
    (hcoh : ∀ j ≤ n,
      SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules j).obj E)) :
    SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor S.Modules n).obj
        ((derivedPushforwardModules f).obj E)) := by
  have hT : ∀ j : ℤ, b ≤ j → SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor X.Modules j).obj
        ((DerivedCategory.TStructure.t.truncLE n).obj E)) :=
    fun j _ => isCoherent_homology_truncLE E n j (hcoh j)
  have hLE' : ((DerivedCategory.TStructure.t.truncLE n).obj E).IsLE
      (b + (((n - b).toNat : ℕ) : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_le _ n (b + (((n - b).toNat : ℕ) : ℤ)) (by omega)
  have h₁ := derivedCategoryB_derivedPushforward_of_bounded f (n - b).toNat b
    ((DerivedCategory.TStructure.t.truncLE n).obj E) hT inferInstance hLE'
  let T := (derivedPushforwardModules f).mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLEGE n (n + 1) rfl).obj E)
  have hdist : T ∈ distTriang (DerivedCategory S.Modules) :=
    (derivedPushforwardModules f).map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n + 1) rfl E)
  have h₃ : T.obj₃.IsGE (n + 1) := isGE_derivedPushforward f
    ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj E) (n + 1) inferInstance
  have hz := T.obj₃.isZero_of_isGE (n + 1) n (by omega)
  have hz' := T.obj₃.isZero_of_isGE (n + 1) (n - 1) (by omega)
  have : Epi ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor S.Modules 0).homologySequence_epi_shift_map_mor₁_iff
      T hdist n).2 (hz.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor S.Modules 0).homologySequence_mono_shift_map_mor₁_iff
      T hdist (n - 1) n (by omega)).2 (hz'.eq_of_src _ _)
  have hiso : IsIso ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) :=
    isIso_of_mono_of_epi _
  exact isCoherent_of_modules_iso
    (@asIso _ _ _ _ ((DerivedCategory.homologyFunctor S.Modules n).map T.mor₁) hiso).symm (h₁ n)

/-- `Hⁱ(R g_*(F[0])) ≅ Rⁱ g_* F`, with Mathlib's `ℕ`-indexed right derived functors. -/
theorem nonempty_homology_derivedPushforward_single_zero_iso_rightDerived {Y Z : Scheme.{u}}
    (g : Y ⟶ Z) (F : Y.Modules) (i : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor Z.Modules i).obj
        ((derivedPushforwardModules g).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj F)) ≅
      ((Scheme.Modules.pushforward g).rightDerived i).obj F) :=
  ⟨(nonempty_homology_derivedPushforward_single_zero g F i).some ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward g) i).app F).symm⟩

/-- **Truncated Leray for direct images of coherent modules** (the step in the proofs of
SGA 2 VIII.3.1 and XII.5.1): let `g : U ⟶ X` be quasi-compact and quasi-separated, `f : X ⟶ S`
proper with `S` locally noetherian, `F` an `𝒪_U`-module and `n ≥ 0`. If `Rⁱ g_* F` is coherent for
every `i ≤ n`, then `Rⁱ (g ≫ f)_* F` is coherent for every `i ≤ n`. -/
theorem isCoherent_rightDerived_comp_of_isProper {U : Scheme.{u}} (g : U ⟶ X) [QuasiCompact g]
    [QuasiSeparated g] (F : U.Modules) (n : ℕ)
    (h : ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward g).rightDerived i).obj F)) :
    ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward (g ≫ f)).rightDerived i).obj F) := by
  intro i hi
  let F₀ := (DerivedCategory.singleFunctor U.Modules 0).obj F
  let E := (derivedPushforwardModules g).obj F₀
  have hGE : E.IsGE 0 := isGE_derivedPushforward g F₀ 0 (by
    change ((DerivedCategory.singleFunctor U.Modules 0).obj F).IsGE 0
    infer_instance)
  have hE : ∀ j ≤ (i : ℤ),
      SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules j).obj E) := by
    intro j hj
    by_cases hj0 : j < 0
    · exact isCoherent_of_modules_isZero (E.isZero_of_isGE 0 j hj0)
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      exact isCoherent_of_modules_iso
        (nonempty_homology_derivedPushforward_single_zero_iso_rightDerived g F k).some
        (h k (by omega))
  have hc : SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor S.Modules (i : ℤ)).obj
      ((derivedPushforwardModules g ⋙ derivedPushforwardModules f).obj F₀)) :=
    isCoherent_homology_derivedPushforward_of_isGE f E 0 hGE i hE
  have hc' := isCoherent_of_modules_iso ((DerivedCategory.homologyFunctor S.Modules (i : ℤ)).mapIso
    ((derivedPushforwardModulesCompIso g f).app F₀)).symm hc
  exact isCoherent_of_modules_iso
    (nonempty_homology_derivedPushforward_single_zero_iso_rightDerived (g ≫ f) F i).some.symm hc'

end AlgebraicGeometry
