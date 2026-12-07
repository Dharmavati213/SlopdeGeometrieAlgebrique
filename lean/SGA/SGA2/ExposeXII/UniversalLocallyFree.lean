/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.FormalLimitSections
import SGA.SGA2.ExposeXII.UniversalRees
import StacksFrontier.AlgebraicGeometry.LocalCohomology.FiniteLocallyFreeComplement
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne

/-!
# SGA 2, Exposé XII, 5.9 and 5.10 (i): locally free modules

Let `f : X → S` be proper and `U ⊆ X` open, with inclusion `g`. Suppose that, after every change of base `S' → S` with `S'`
locally noetherian, `Rⁱg'_*𝒪_{U'}` is coherent for `i ≤ n`. Then the results of 5.8 hold for every locally free module `E`
of finite rank on `U'`, in place of `𝒪_{U'}`:

* `isCoherent_rightDerived_of_isFiniteLocallyFree_baseChange`: `Rⁱg'_*E` and `Rⁱh'_*E` are coherent for `i ≤ n`.
* `reesFinite_of_isFiniteLocallyFree`: `⨁ Hⁱ(U', JᵐE)` is of finite type over `⨁ Jᵐ` for `i ≤ n`.
* `bijective_toFormalLimit_of_isFiniteLocallyFree`: if `A` is complete, `Hⁱ(U', E)` is the limit of the `Hⁱ(U', E/Jᵏ⁺¹E)`, for
  `i < n`.

`completionFullyFaithful_of_universalFiniteness` is 5.10 (i): if `n ≥ 1` and `A` is complete, maps of locally free modules on
`U'` are the same as maps of their completions.

SGA proves 5.9 with the criterion for coherence of Exposé VIII, so it has to suppose that `S'` is locally immersible in a
regular scheme. This is not needed: near each point of `X'`, the module `E` sits in a sum of copies of `𝒪_{U'}`, and the
quotient is again locally free. So one can use induction on `i` (Stacks, Tag 0BLT).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.CohomologyAux

namespace SGA.SGA2.ExposeXII

/-- Let `f : X → S` be proper, `S` locally noetherian, `U ⊆ X` open with inclusion `g`, and `e : P ≅ U`. If `Rⁱg_*𝒪_U` is
coherent for `i ≤ n`, then the sheaves `Rⁱ` of a locally free module of finite rank on `P`, for `P → U → X → S`, are coherent
for `i ≤ n`. -/
theorem isCoherent_rightDerived_comp_of_isFiniteLocallyFree {P X S : Scheme.{u}} [IsLocallyNoetherian S] (f : X ⟶ S)
    [IsProper f] (U : X.Opens) (e : P ⟶ U.toScheme) [IsIso e] (n : ℕ)
    (hO : ∀ i ≤ n, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward U.ι).rightDerived i).obj (SheafOfModules.unit U.toScheme.ringCatSheaf)))
    (E : P.Modules) (hE : Scheme.Modules.IsFiniteLocallyFree E) (i : ℕ) (hi : i ≤ n) :
    SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (e ≫ U.ι ≫ f)).rightDerived i).obj E) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hP : ∀ p : ℕ, p < n + 1 → SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward (e ≫ U.ι)).rightDerived p).obj (SheafOfModules.unit P.ringCatSheaf)) := by
    intro p hp
    have := hO p (by omega)
    let α : ((Scheme.Modules.pushforward (e ≫ U.ι)).rightDerived p).obj (SheafOfModules.unit P.ringCatSheaf) ≅
        ((Scheme.Modules.pushforward U.ι).rightDerived p).obj (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
      ((Scheme.Modules.pushforward (e ≫ U.ι)).rightDerived p).mapIso (Scheme.Modules.pullbackObjUnitIso e).symm ≪≫
        rightDerivedPushforwardIsoOfIsIso e U.ι _ p
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf) α
  have hj := Stacks.LocalCohomologySequence.isCoherent_rightDerived_of_isFiniteLocallyFree (e ≫ U.ι) (n + 1) hP E hE
  have h := isCoherent_rightDerived_comp_of_isProper f (e ≫ U.ι) E n (fun p hp ↦ hj p (by omega)) i hi
  rwa [Category.assoc] at h

section Universal

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] (U : X.Opens) (n : ℕ)
  (hO : ∀ (S' : Scheme.{u}) [IsLocallyNoetherian S'] (s : S' ⟶ S), ∀ i ≤ n, SheafOfModules.IsCoherent
    (((Scheme.Modules.pushforward (openBaseChange f s U).ι).rightDerived i).obj
      (SheafOfModules.unit (openBaseChange f s U).toScheme.ringCatSheaf)))

include hO in
/-- **XII.5.9**, for locally free modules, the direct images to `X'` and to `S'`. SGA has a module that is locally a sum of
copies of `F'`; here `F = 𝒪_U`. -/
theorem isCoherent_rightDerived_of_isFiniteLocallyFree_baseChange {S' : Scheme.{u}} [IsLocallyNoetherian S'] (s : S' ⟶ S)
    (E : (openBaseChange f s U).toScheme.Modules) (hE : Scheme.Modules.IsFiniteLocallyFree E) (i : ℕ) (hi : i ≤ n) :
    SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (openBaseChange f s U).ι).rightDerived i).obj E) ∧
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (openBaseChangeMap f U s)).rightDerived i).obj E) := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have hj := Stacks.LocalCohomologySequence.isCoherent_rightDerived_of_isFiniteLocallyFree (openBaseChange f s U).ι (n + 1)
    (fun p hp ↦ hO S' s p (by omega)) E hE
  exact ⟨hj i (by omega),
    isCoherent_rightDerived_comp_of_isProper (pullback.snd f s) (openBaseChange f s U).ι E n (fun p hp ↦ hj p (by omega)) i hi⟩

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (J : Ideal A) (s : Spec A ⟶ S) [Flat (U.ι ≫ f)]
  (E : (openBaseChange f s U).toScheme.Modules) (hE : Scheme.Modules.IsFiniteLocallyFree E)

omit [IsProper f] [IsNoetherianRing A] in
instance flat_openBaseChangeMap : Flat (openBaseChangeMap f U s) :=
  MorphismProperty.of_isPullback (isPullback_openBaseChange f s U) inferInstance

omit [Flat (U.ι ≫ f)] in
include hE in
/-- A locally free module of finite rank is coherent. -/
theorem isCoherent_of_isFiniteLocallyFree_baseChange : SheafOfModules.IsCoherent E := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : IsLocallyNoetherian (openBaseChange f s U).toScheme :=
    isLocallyNoetherian_of_isOpenImmersion (openBaseChange f s U).ι
  have hE' : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E :=
    (Scheme.Modules.isFiniteLocallyFree_iff E).mp hE
  exact Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ E

include hO hE in
/-- **XII.5.9**, the form of 5.8 (ii) for locally free modules: suppose that `U` is flat over `S`, and let `E` be a locally free
module of finite rank on `U'`, with `S' = Spec A` noetherian. Then the graded module `⨁ Hⁱ(U', JᵐE)` over `⨁ Jᵐ` is of finite
type for `i ≤ n`. -/
theorem reesFinite_of_isFiniteLocallyFree (i : ℕ) (hi : i ≤ n) :
    ExposeIX.ReesFinite J (openBaseChangeMap f U s) E i := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have hcoh := isCoherent_of_isFiniteLocallyFree_baseChange f U s E hE
  have : E.IsQuasicoherent := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E).1
  have hE' : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E :=
    (Scheme.Modules.isFiniteLocallyFree_iff E).mp hE
  let h' := openBaseChangeMap f U s
  have hflat : IsFlatOver h'.toLRSHom.toShHom E :=
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree h' E
  have := isQuasicoherent_reesSheaf J h' E
  let s'' : Spec (reesRing J) ⟶ S := Spec.map (reesMap J) ≫ s
  let e := openBaseChangeIso f s'' U (isPullback_reesScheme f U J s)
  have he : e.hom ≫ (openBaseChange f s'' U).ι ≫ pullback.snd f s'' = reesSnd J h' :=
    openBaseChangeIso_snd f s'' U (isPullback_reesScheme f U J s)
  have hN : Scheme.Modules.IsFiniteLocallyFree ((Scheme.Modules.pullback (reesFst J h')).obj E) :=
    (Scheme.Modules.isFiniteLocallyFree_iff _).mpr
      (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.pullback_scheme (reesFst J h') E hE')
  have hc := isCoherent_rightDerived_comp_of_isFiniteLocallyFree (pullback.snd f s'') (openBaseChange f s'' U) e.hom n
    (fun p hp ↦ hO _ s'' p hp) _ hN i hi
  rw [he] at hc
  have hc' : SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (reesSnd J h')).rightDerived i).obj
      (reesSheaf J h' E)) :=
    Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (Spec (reesRing J)).ringCatSheaf)
      (((Scheme.Modules.pushforward (reesSnd J h')).rightDerived i).mapIso (reesFlatIso J h' E hflat).symm)
  exact Scheme.Modules.finite_H_of_isCoherent_rightDerived (reesSnd J h') (reesSheaf J h' E) i hc'

include hO hE in
/-- **XII.5.9**, the form of the end of 5.8 for locally free modules: suppose that `U` is flat over `S`, that `A` is noetherian
and `J`-adically complete, and let `E` be a locally free module of finite rank on `U'`. Then `Hⁱ(U', E)` is the limit of the
`Hⁱ(U', E/Jᵏ⁺¹E)` for `i < n`. -/
theorem bijective_toFormalLimit_of_isFiniteLocallyFree [IsAdicComplete J A] (i : ℕ) (hi : i < n) :
    Function.Bijective (E.toFormalLimit (openBaseChangeMap f U s) J i) := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have hcoh := isCoherent_of_isFiniteLocallyFree_baseChange f U s E hE
  have hqf := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E
  have : E.IsCoherent := ⟨hqf.1, hqf.2⟩
  exact ExposeIX.completeBaseComparisonStatement A J _ (openBaseChangeMap f U s) E i
    (reesFinite_of_isFiniteLocallyFree f U n hO J s E hE i hi.le)
    (reesFinite_of_isFiniteLocallyFree f U n hO J s E hE (i + 1) hi)

include hO in
/-- Under the conditions of 5.10, sections of locally free modules on `U'` are the same as compatible families of sections on
the infinitesimal neighbourhoods of the closed subscheme of `U'` with ideal `J 𝒪_{U'}`. -/
theorem sectionsComplete_of_universalFiniteness (hn : 1 ≤ n) [IsAdicComplete J A] :
    Stacks.FundamentalGroup.SectionsCompleteFiniteLocallyFree (thickening.ι (openBaseChangeMap f U s) J 0) := by
  intro E hE
  have hE' : Scheme.Modules.IsFiniteLocallyFree E := (Scheme.Modules.isFiniteLocallyFree_iff E).mpr hE
  have hcoh := isCoherent_of_isFiniteLocallyFree_baseChange f U s E hE'
  have : E.IsQuasicoherent := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E).1
  exact isInfinitesimalSectionsComplete_of_bijective J (openBaseChangeMap f U s) E _
    (fun V hV ↦ ker_thickening_app J (openBaseChangeMap f U s) 0 hV)
    (bijective_toFormalLimit_of_isFiniteLocallyFree f U n hO J s E hE' 0 hn)

include hO in
/-- **XII.5.10 (i)**: let `f : X → S` be proper, `U ⊆ X` open and flat over `S`. Suppose that, after every change of base `S' → S`
with `S'` locally noetherian, `Rⁱg'_*𝒪_{U'}` is coherent for `i ≤ n`, where `n ≥ 1`. Let `S' = Spec A` with `A` noetherian and
`J`-adically complete. Then the functor `E ↦ Ê`, from the locally free modules of finite rank on `U'` to the coherent modules on
the completion of `U'` along `J 𝒪_{U'}`, is fully faithful.

SGA takes `n = 1`. Here `S` need not be locally noetherian. -/
theorem completionFullyFaithful_of_universalFiniteness (hn : 1 ≤ n) [IsAdicComplete J A] :
    Stacks.Algebraization.CompletionFullyFaithfulOnFiniteLocallyFree (openBaseChange f s U).toScheme
      (thickening.ι (openBaseChangeMap f U s) J 0).ker := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : CompactSpace (openBaseChange f s U).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (openBaseChangeMap f U s)
  have : IsNoetherian (openBaseChange f s U).toScheme :=
    { toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion (openBaseChange f s U).ι
      toCompactSpace := this }
  exact (Stacks.Algebraization.sectionsComplete_chain _).2.2.1
    (sectionsComplete_of_universalFiniteness f U n hO J s hn)

end Universal

end SGA.SGA2.ExposeXII
