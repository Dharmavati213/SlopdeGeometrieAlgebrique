/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVII.CoherentExt
import SGA.SGA2.ExposeXII.DepthVanishing
import SGA.SGA2.ExposeXII.LocalToGlobalExt
import SGA.SGA2.ExposeXII.ProjectiveDuality
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologicalCriterion
import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
import SGA.SGA2.ExposeXII.CompleteIntersectionCohomology

/-!
# SGA 2, Exposé XII, 1.2 and 1.3: duality and the sheaves `ℰxt`

Let `X` be proper over a field `k`, let `L` be ample, and let `F` and `G` be coherent.

* `exists_bijective_extTwistToSections` (XII.1.2 (6)): for `m` large,
  `Extⁿ(X; F(-m), G) ≅ H⁰(X, ℰxtⁿ(F, G)(m))`.
* `exists_bijective_dualCohomologyToSheafExt` (XII.1.2 (5)): if the dualizing complex of `X` is
  `M[d]`, then for `m` large `Hⁱ(X, F(-m))' ≅ H⁰(X, ℰxt^{d-i}(F, M)(m))`; the case of `ℙʳ_k` is
  `exists_bijective_projectiveSpaceDualToSheafExt`.
* `exists_isZero_projectiveTwist_iff_isZero_schemeExt_unit`: XII.1.3, (i) ⇔ (ii) ⇔ (ii bis).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeVI
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal
  AlgebraicGeometry.schemeModulesSymmetric

open MonoidalCategory

section Twist

variable {X : Scheme.{u}} (L : X.Modules) [hLinv : Stacks.Ample.IsInvertibleModule X L]

/-- `L^{⊗ -m} ⊗ L^{⊗ m} ≅ 𝒪`. -/
def tensorPowSchemeNegIso (m : ℤ) :
    tensorPowScheme X L (-m) ⊗ tensorPowScheme X L m ≅ 𝟙_ X.Modules :=
  (Stacks.SheafOfModules.TensorPower.tensorPowerCoherence X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mulIso (-m) m ≪≫
    Stacks.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L (show -m + m = 0 by ring)

/-- `ℰxtⁿ(F(-m), G) ≅ ℰxtⁿ(F, G)(m)`. -/
def sheafExtTwistIso (F G : X.Modules) (n : ℕ) (m : ℤ) :
    (schemeExt (twistPow L F (-m)) n).obj G ≅ twistPow L ((schemeExt F n).obj G) m :=
  (schemeExtIsoOfIso (β_ F (tensorPowScheme X L (-m))) n).app G ≪≫
    sheafExtTensorLeftIso (tensorPowSchemeNegIso L m) F G n

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

/-- The map `Extⁿ(X; F(-m), G) → H⁰(X, ℰxtⁿ(F, G)(m))`. -/
def extTwistToSections (F G : X.Modules) (n : ℕ) (m : ℤ) :
    letI := Scheme.linearOver f
    Abelian.Ext.{u} (twistPow L F (-m)) G n →ₗ[k]
      (globalSectionsOver f).obj (twistPow L ((schemeExt F n).obj G) m) :=
  letI := Scheme.linearOver f
  ((globalSectionsOver f).map (sheafExtTwistIso L F G n m).hom).hom ∘ₗ
    extToSheafExtSections f (twistPow L F (-m)) G n

variable [IsProper f]

/-- Serre's theorem: the large twists of a coherent module have no higher cohomology. -/
theorem exists_isAcyclicModule_twistPow (hL : Stacks.Ample.IsAmple X L) (E : X.Modules)
    [hE : SheafOfModules.IsCoherent E] : ∃ m₀ : ℤ, ∀ m ≥ m₀, IsAcyclicModule f (twistPow L E m) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L :=
    Stacks.RelativeVeryAmple.stacksIsInvertible X L
  obtain ⟨n₀, h⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple L f
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 hL) E hE
  refine ⟨n₀, fun m hm i hi ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  exact Functor.map_isZero _ (h n i (by exact_mod_cast hm) hi)

/-- **XII.1.2** (6): let `X` be proper over a field `k`, let `L` be an ample invertible module, and
let `F` and `G` be coherent. For `m` large, `Extⁿ(X; F(-m), G) → H⁰(X, ℰxtⁿ(F, G)(m))` is
bijective.

Compared with SGA: `X` is any proper scheme with an ample module (SGA: `ℙʳ_k`); the isomorphism
`Extⁿ(F(-m), G) ≅ Extⁿ(F, G(m))` is not stated. -/
theorem exists_bijective_extTwistToSections (hL : Stacks.Ample.IsAmple X L) (F G : X.Modules)
    [hF : SheafOfModules.IsCoherent F] [hG : SheafOfModules.IsCoherent G] (n : ℕ) :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, Function.Bijective (extTwistToSections L f F G n m) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h (q : ℕ) := exists_isAcyclicModule_twistPow L f hL ((schemeExt F q).obj G)
    (hE := ExposeVII.schemeExt_isCoherent F G hF hG q)
  choose m₀ hm₀ using h
  refine ⟨∑ q ∈ Finset.range n, max 0 (m₀ q), fun m hm ↦ ?_⟩
  have h₁ : Function.Bijective (extToSheafExtSections f (twistPow L F (-m)) G n) := by
    refine bijective_extToSheafExtSections f _ G n fun q hq i hi ↦ ?_
    have hmq : m₀ q ≤ m := ((le_max_right _ _).trans (Finset.single_le_sum
      (f := fun q ↦ max 0 (m₀ q)) (fun _ _ ↦ le_max_left _ _) (Finset.mem_range.mpr hq))).trans hm
    exact (hm₀ q m hmq i hi).of_iso (cohomologyOverFieldIso k f (sheafExtTwistIso L F G q m) i)
  have h₂ : Function.Bijective ((globalSectionsOver f).map (sheafExtTwistIso L F G n m).hom) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  exact h₂.comp h₁

omit hLinv [IsProper f] in
/-- The vanishing of the vector space of sections, as a statement on sections. -/
theorem subsingleton_of_isZero_globalSectionsOver {M : X.Modules}
    (h : IsZero ((globalSectionsOver f).obj M)) : Subsingleton Γ(M, ⊤) := by
  have h' : Subsingleton ((globalSectionsOver f).obj M) := ModuleCat.subsingleton_of_isZero h
  exact h'

omit hLinv [IsProper f] in
/-- A module all of whose global sections vanish, and which is globally generated, is zero. -/
theorem isZero_of_generatingSections {M : X.Modules} (σ : M.GeneratingSections)
    (h : Subsingleton Γ(M, ⊤)) : IsZero M := by
  have : Subsingleton M.sections :=
    (Stacks.NonvanishingSpelling.sectionsEquiv X M).injective.subsingleton
  have he : Epi (M.freeHomEquiv.symm σ.s) := σ.epi
  refine (IsZero.iff_id_eq_zero M).mpr (he.left_cancellation (𝟙 M) (0 : (M : X.Modules) ⟶ M) ?_)
  exact M.freeHomEquiv.injective (funext fun _ ↦ Subsingleton.elim _ _)

omit [IsProper f] in
/-- A coherent module is zero if its large twists by an ample module have no sections. -/
theorem isZero_of_isZero_sections_twistPow [IsLocallyNoetherian X] (hL : Stacks.Ample.IsAmple X L)
    (E : X.Modules) [hE : SheafOfModules.IsCoherent E] (m₀ : ℤ)
    (h : ∀ m ≥ m₀, IsZero ((globalSectionsOver f).obj (twistPow L E m))) : IsZero E := by
  have hq := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E
  obtain ⟨n₀, hn₀⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL E
    hq.1 hq.2
  let m := max n₀ m₀
  obtain ⟨σ, -⟩ := hn₀ m (le_max_left _ _)
  have e : twistPow L E m ≅ E ⊗ Stacks.Ample.tensorPowModule X L m :=
    (tensorLeft E).mapIso (Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L m)
  have h1 : IsZero (E ⊗ Stacks.Ample.tensorPowModule X L m) := by
    let e' := SheafOfModules.sheafTensorIso X.sheaf E (Stacks.Ample.tensorPowModule X L m)
    refine (isZero_of_generatingSections σ ?_).of_iso e'.symm
    have h2 := (h m (le_max_right _ _)).of_iso ((globalSectionsOver f).mapIso (e' ≪≫ e.symm))
    exact subsingleton_of_isZero_globalSectionsOver f h2
  have h4 : IsZero ((tensorRightEquivalence (tensorPowSchemeNegIso L m)).inverse.obj E) :=
    h1.of_iso e
  have := (tensorRightEquivalence (tensorPowSchemeNegIso L m)).functor.map_isZero h4
  exact this.of_iso ((tensorRightEquivalence (tensorPowSchemeNegIso L m)).counitIso.app E).symm

end Twist

section Duality

variable {X : Scheme.{u}} (L : X.Modules) [hLinv : Stacks.Ample.IsInvertibleModule X L]
  {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsProper f] {M : X.Modules} {d : ℕ}
  (e : (ProperDuality.omegaComplex f).obj ≅
    ((DerivedCategory.singleFunctor X.Modules 0).obj M)⟦(d : ℤ)⟧)

/-- The map `Hⁱ(X, F(-m))' → H⁰(X, ℰxtⁿ(F, M)(m))`, `i + n = d`: the inverse of the duality
isomorphism `Extⁿ(X; F(-m), M) ≅ Hⁱ(X, F(-m))'`, followed by the edge map. -/
def dualCohomologyToSheafExt (F : X.Modules) (m : ℤ) [(twistPow L F (-m)).IsQuasicoherent]
    (i n : ℕ) (h : i + n = d) :
    (cohomologyOverField k f (twistPow L F (-m)) i →ₗ[k] k) →ₗ[k]
      (globalSectionsOver f).obj (twistPow L ((schemeExt F n).obj M) m) :=
  letI := Scheme.linearOver f
  extTwistToSections L f F M n m ∘ₗ
    (Abelian.Ext.homLinearEquiv (R := k) (X := twistPow L F (-m)) (Y := M) (n := n)).symm.toLinearMap
      ∘ₗ (ProperDuality.extEquivDual e (twistPow L F (-m)) i n (by exact_mod_cast h)).symm.toLinearMap

/-- A twist of a coherent module is quasi-coherent. -/
theorem isQuasicoherent_twistPow [IsLocallyNoetherian X] (F : X.Modules)
    [SheafOfModules.IsCoherent F] (m : ℤ) : (twistPow L F m).IsQuasicoherent :=
  have := Stacks.Divisors.isCoherent_twistPow L F m
  (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1

/-- **XII.1.2** (5), for a proper scheme `X` over a field `k` with an ample invertible module and
with dualizing complex `M[d]`, `M` coherent: for `F` coherent and `m` large,
`Hⁱ(X, F(-m))' ≅ H⁰(X, ℰxt^{d-i}(F, M)(m))`. -/
theorem exists_bijective_dualCohomologyToSheafExt (hL : Stacks.Ample.IsAmple X L) (F : X.Modules)
    [hF : SheafOfModules.IsCoherent F] [hM : SheafOfModules.IsCoherent M] (i n : ℕ)
    (h : i + n = d) :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, ∃ _ : (twistPow L F (-m)).IsQuasicoherent,
      Function.Bijective (dualCohomologyToSheafExt L e F m i n h) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨m₀, hm₀⟩ := exists_bijective_extTwistToSections L f hL F M n
  refine ⟨m₀, fun m hm ↦ ⟨isQuasicoherent_twistPow L F (-m), ?_⟩⟩
  let := Scheme.linearOver f
  have := isQuasicoherent_twistPow L F (-m)
  exact (hm₀ m hm).comp ((Abelian.Ext.homLinearEquiv (R := k) (X := twistPow L F (-m)) (Y := M)
    (n := n)).symm.bijective.comp (ProperDuality.extEquivDual e (twistPow L F (-m)) i n
      (by exact_mod_cast h)).symm.bijective)

include e in
/-- XII.1.3, (i) ⇔ (ii), for a proper scheme with dualizing complex `M[d]`:
`Hⁱ(X, F(-m)) = 0` for `m` large if and only if `ℰxt^{d-i}(F, M) = 0`. -/
theorem exists_isZero_twist_iff_isZero_schemeExt (hL : Stacks.Ample.IsAmple X L) (F : X.Modules)
    [hF : SheafOfModules.IsCoherent F] [hM : SheafOfModules.IsCoherent M] (i n : ℕ)
    (h : i + n = d) :
    (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (cohomologyOverField k f (twistPow L F m) i)) ↔
      IsZero ((schemeExt F n).obj M) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨m₁, hm₁⟩ := exists_bijective_dualCohomologyToSheafExt L e hL F i n h
  have key (m : ℤ) (hm : m ≥ m₁) : IsZero (cohomologyOverField k f (twistPow L F (-m)) i) ↔
      IsZero ((globalSectionsOver f).obj (twistPow L ((schemeExt F n).obj M) m)) := by
    obtain ⟨hq, hb⟩ := hm₁ m hm
    rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton,
      ← (Equiv.ofBijective _ hb).subsingleton_congr, ← Module.Dual, Module.subsingleton_dual_iff]
  constructor
  · rintro ⟨m₀, hm₀⟩
    have hE : SheafOfModules.IsCoherent ((schemeExt F n).obj M) :=
      ExposeVII.schemeExt_isCoherent F M hF hM n
    exact isZero_of_isZero_sections_twistPow L f hL _ (max m₁ (-m₀)) fun m hm ↦
      (key m ((le_max_left _ _).trans hm)).mp (hm₀ _ (by
        have := (le_max_right m₁ (-m₀)).trans hm
        omega))
  · intro hz
    refine ⟨-m₁, fun m hm ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = -m' := ⟨-m, by ring⟩
    refine (key m (by omega)).mpr ((globalSectionsOver f).map_isZero ?_)
    have := additive_tensorRight_of_iso (tensorPowSchemeNegIso L m)
    exact (tensorRight (tensorPowScheme X L m)).map_isZero hz

omit [IsProper f] hLinv in
/-- `ℰxtⁿ(F, G ⊗ N) = 0` if and only if `ℰxtⁿ(F, G) = 0`, for `N` invertible. -/
theorem isZero_schemeExt_tensor_iff (N : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    (F G : X.Modules) (n : ℕ) :
    IsZero ((schemeExt F n).obj (G ⊗ N)) ↔ IsZero ((schemeExt F n).obj G) := by
  let e₁ : tensorPowScheme X N 1 ≅ N :=
    Stacks.SheafOfModules.TensorPower.tensorPowerOneIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) N
  let e : tensorPowScheme X N (-1) ⊗ N ≅ 𝟙_ X.Modules :=
    (tensorLeft _).mapIso e₁.symm ≪≫ tensorPowSchemeNegIso N 1
  rw [(sheafExtTensorRightIso e F G n).isZero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((tensorRightEquivalence e).functor.map_isZero (X := _) h).of_iso
      ((tensorRightEquivalence e).counitIso.app ((schemeExt F n).obj G)).symm
  · have := additive_tensorRight_of_iso e
    exact (tensorRight N).map_isZero h

end Duality

section ProjectiveSpace

variable (k : Type u) [Field k] (r : ℕ)

/-- `𝒪(1)` on `ℙʳ_k`. -/
abbrev projectiveTwist : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules :=
  Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf r (Spec (CommRingCat.of k))

theorem isCoherent_canonicalTwist : SheafOfModules.IsCoherent (canonicalTwist k r) :=
  have : IsLocallyNoetherian (projectiveSpaceOver r (Spec (CommRingCat.of k))) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec k r)
  Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible _ _

/-- **XII.1.2** (5): for `F` coherent on `X = ℙʳ_k` and `m` large,
`Hⁱ(X, F(-m))' ≅ H⁰(X, ℰxt^{r-i}(F, ω)(m))`, `ω = 𝒪_X(-r-1)`. The isomorphism is the inverse of the
duality isomorphism `projectiveSpaceExtEquivDual`, followed by the edge map of the spectral sequence
of local and global `Ext` (`dualCohomologyToSheafExt`). -/
theorem exists_bijective_projectiveSpaceDualToSheafExt
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [SheafOfModules.IsCoherent F]
    (i n : ℕ) (h : i + n = r) :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, ∃ _ : (twistPow (projectiveTwist k r) F (-m)).IsQuasicoherent,
      Function.Bijective (dualCohomologyToSheafExt (projectiveTwist k r)
        (omegaComplexProjectiveSpaceIso k r) F m i n h) :=
  have := isCoherent_canonicalTwist k r
  exists_bijective_dualCohomologyToSheafExt (projectiveTwist k r)
    (omegaComplexProjectiveSpaceIso k r)
    (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r _) F i n h

/-- **XII.1.3**, (i) ⇔ (ii): for `F` coherent on `X = ℙʳ_k`, `Hⁱ(X, F(-m)) = 0` for `m` large if and
only if `ℰxt^{r-i}(F, ω) = 0`. -/
theorem exists_isZero_projectiveTwist_iff_isZero_schemeExt_canonical
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [SheafOfModules.IsCoherent F]
    (i n : ℕ) (h : i + n = r) :
    (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (cohomologyOverField k (projectiveSpaceToSpec k r)
      (twistPow (projectiveTwist k r) F m) i)) ↔
      IsZero ((schemeExt F n).obj (canonicalTwist k r)) :=
  have := isCoherent_canonicalTwist k r
  exists_isZero_twist_iff_isZero_schemeExt (projectiveTwist k r)
    (omegaComplexProjectiveSpaceIso k r)
    (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r _) F i n h

/-- **XII.1.3**, (ii) ⇔ (ii bis): `ℰxtⁿ(F, ω) = 0` if and only if `ℰxtⁿ(F, 𝒪) = 0`. -/
theorem isZero_schemeExt_canonical_iff
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) (n : ℕ) :
    IsZero ((schemeExt F n).obj (canonicalTwist k r)) ↔
      IsZero ((schemeExt F n).obj (SheafOfModules.unit _)) := by
  exact ((schemeExt F n).mapIso (λ_ (canonicalTwist k r))).symm.isZero_iff.trans
    (isZero_schemeExt_tensor_iff (canonicalTwist k r) F (𝟙_ _) n)

/-- **XII.1.3**, (i) ⇔ (ii bis): for `F` coherent on `X = ℙʳ_k`, `Hⁱ(X, F(-m)) = 0` for `m` large if
and only if `ℰxt^{r-i}(F, 𝒪) = 0`. -/
theorem exists_isZero_projectiveTwist_iff_isZero_schemeExt_unit
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [SheafOfModules.IsCoherent F]
    (i n : ℕ) (h : i + n = r) :
    (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (cohomologyOverField k (projectiveSpaceToSpec k r)
      (twistPow (projectiveTwist k r) F m) i)) ↔
      IsZero ((schemeExt F n).obj (SheafOfModules.unit _)) :=
  (exists_isZero_projectiveTwist_iff_isZero_schemeExt_canonical k r F i n h).trans
    (isZero_schemeExt_canonical_iff k r F n)

end ProjectiveSpace

end SGA.SGA2.ExposeXII
