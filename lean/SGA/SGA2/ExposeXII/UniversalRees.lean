/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ReesFlat
import SGA.SGA2.ExposeIX.ComparisonTheorem
import SGA.SGA2.ExposeXII.UniversalBaseChange
import SGA.Foundations.Cohomology.ModulesRightDerived
import StacksFrontier.AlgebraicGeometry.FlatModuleCohomologyBaseChange.CoefficientFunctors
import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic

/-!
# SGA 2, Exposé XII, 5.8 (ii), (iii) and the comparison theorem

Let `f : X → S` be proper, `U ⊆ X` open with inclusion `g`, `h = f ∘ g`, and `F` a quasi-coherent module on `U`, flat over
`S`. Suppose that, after every change of base `S' → S` with `S'` locally noetherian, `Rⁱg'_*F'` is coherent for `i ≤ n`.
Let `S' = Spec A` be noetherian and `J ⊆ A` an ideal.

* `reesFinite_baseChange` (5.8 (ii)): `⨁ Hⁱ(U', JᵐF')` is of finite type over `⨁ Jᵐ` for `i ≤ n`.
* `finite_gradedPieces_baseChange` (5.8 (iii)): `⨁ Hⁱ(U', JᵐF'/Jᵐ⁺¹F')` is of finite type over `⨁ Jᵐ/Jᵐ⁺¹` for `i ≤ n`.
* `exists_equiv_formalLimit_baseChange` (the end of 5.8): the completion of `Hⁱ(U', F')` is the limit of the
  `Hⁱ(U', F'/Jᵏ⁺¹F')`, for `i < n`.

Because `F` is flat, `⨁ JᵐF'` is the inverse image of `F'` on `U' ×_A Spec(⨁ Jᵐ)`. So (ii) and (iii) follow from (i) for
other changes of base.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.CohomologyAux

namespace SGA.SGA2.ExposeXII

section Graded

variable {A : CommRingCat.{u}} (I : Ideal A)

/-- The ring `⨁ Iᵐ/Iᵐ⁺¹`, as the quotient of the Rees algebra `B = ⨁ Iᵐ` by `I B`. -/
abbrev gradedRing : CommRingCat.{u} := CommRingCat.of (reesAlgebra I ⧸ I.map (algebraMap A (reesAlgebra I)))

/-- The map `⨁ Iᵐ → ⨁ Iᵐ/Iᵐ⁺¹`. -/
abbrev reesToGraded : reesRing I ⟶ gradedRing I :=
  CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A (reesAlgebra I))))

variable {X : Scheme.{u}} (f : X ⟶ Spec A) (M : X.Modules)

/-- The closed subscheme `X ×_A Spec(⨁ Iᵐ/Iᵐ⁺¹)` of `X ×_A Spec(⨁ Iᵐ)`. -/
abbrev gradedScheme : Scheme.{u} := pullback (reesSnd I f) (Spec.map (reesToGraded I))

/-- The inclusion of `X ×_A Spec(⨁ Iᵐ/Iᵐ⁺¹)` into `X ×_A Spec(⨁ Iᵐ)`. -/
abbrev gradedι : gradedScheme I f ⟶ reesScheme I f := pullback.fst _ _

/-- The projection of `X ×_A Spec(⨁ Iᵐ/Iᵐ⁺¹)` onto `Spec(⨁ Iᵐ/Iᵐ⁺¹)`. -/
abbrev gradedSnd : gradedScheme I f ⟶ Spec (gradedRing I) := pullback.snd _ _

/-- The module `⨁ IᵐM/Iᵐ⁺¹M` on `X ×_A Spec(⨁ Iᵐ/Iᵐ⁺¹)`: it is the restriction of the Rees module `⨁ IᵐM`. -/
abbrev gradedSheaf : (gradedScheme I f).Modules := (Scheme.Modules.pullback (gradedι I f)).obj (reesSheaf I f M)

/-- The graded module `⨁ H^q(X, IᵐM/Iᵐ⁺¹M)` is of finite type over `⨁ Iᵐ/Iᵐ⁺¹`. -/
def GradedPiecesFinite (q : ℕ) : Prop :=
  letI := (gradedSheaf I f M).moduleOver (gradedSnd I f) q ⊤
  Module.Finite (gradedRing I) ((gradedSheaf I f M).H q)

end Graded

/-- Flatness over the base is stable under change of base. -/
theorem isFlatOver_pullback_of_isPullback {P V S T : Scheme.{u}} {a : P ⟶ V} {b : P ⟶ T} {h : V ⟶ S} {t : T ⟶ S}
    (sq : IsPullback a b h t) (F : V.Modules) [F.IsQuasicoherent] (hF : IsFlatOver h.toLRSHom.toShHom F) :
    IsFlatOver b.toLRSHom.toShHom ((Scheme.Modules.pullback a).obj F) :=
  @Stacks.AlgebraicGeometry.ModuleBaseChange.isFlatOver_pullbackCoefficients _ _ _ _ t h b a sq.flip F ‹_› hF

section BaseChange

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] (U : X.Opens) (F : U.toScheme.Modules) [F.IsQuasicoherent]
  (hflat : IsFlatOver (U.ι ≫ f).toLRSHom.toShHom F) (n : ℕ)
  (hF : ∀ (S' : Scheme.{u}) [IsLocallyNoetherian S'] (s : S' ⟶ S), ∀ i ≤ n, SheafOfModules.IsCoherent
    (((Scheme.Modules.pushforward (openBaseChange f s U).ι).rightDerived i).obj (moduleBaseChange f s U F)))

/-- The map `h' : U' → S'`. -/
abbrev openBaseChangeMap {S' : Scheme.{u}} (s : S' ⟶ S) : (openBaseChange f s U).toScheme ⟶ S' :=
  (openBaseChange f s U).ι ≫ pullback.snd f s

instance isQuasicoherent_moduleBaseChange {S' : Scheme.{u}} (s : S' ⟶ S) :
    (moduleBaseChange f s U F).IsQuasicoherent :=
  inferInstanceAs ((Scheme.Modules.pullback _).obj F).IsQuasicoherent

include hflat in
omit [IsProper f] in
/-- `F'` is flat over `S'`. -/
theorem isFlatOver_moduleBaseChange {S' : Scheme.{u}} (s : S' ⟶ S) :
    IsFlatOver (openBaseChangeMap f U s).toLRSHom.toShHom (moduleBaseChange f s U F) :=
  isFlatOver_pullback_of_isPullback (isPullback_openBaseChange f s U) F hflat

omit [F.IsQuasicoherent] in
include hF in
/-- `F'` is coherent. -/
theorem isCoherent_moduleBaseChange {S' : Scheme.{u}} [IsLocallyNoetherian S'] (s : S' ⟶ S) :
    SheafOfModules.IsCoherent (moduleBaseChange f s U F) := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : IsLocallyNoetherian (openBaseChange f s U).toScheme :=
    isLocallyNoetherian_of_isOpenImmersion (openBaseChange f s U).ι
  have h0 := hF S' s 0 (Nat.zero_le n)
  have h1 : SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward (openBaseChange f s U).ι).obj (moduleBaseChange f s U F)) :=
    Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (pullback f s).ringCatSheaf)
      ((Scheme.Modules.pushforward (openBaseChange f s U).ι).rightDerivedZeroIsoSelf.app _).symm
  have h2 := isCoherent_pullback (openBaseChange f s U).ι
    ((Scheme.Modules.pushforward (openBaseChange f s U).ι).obj (moduleBaseChange f s U F))
  let e : moduleBaseChange f s U F ≅ (Scheme.Modules.pullback (openBaseChange f s U).ι).obj
      ((Scheme.Modules.pushforward (openBaseChange f s U).ι).obj (moduleBaseChange f s U F)) :=
    (asIso ((Scheme.Modules.restrictAdjunction (openBaseChange f s U).ι).counit.app (moduleBaseChange f s U F))).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (openBaseChange f s U).ι).app _
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
    (R := (openBaseChange f s U).toScheme.ringCatSheaf) e

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (J : Ideal A) (s : Spec A ⟶ S)

omit [IsProper f] [IsNoetherianRing A] in
/-- The fibre product of `U` and `Spec(⨁ Jᵐ)`. -/
theorem isPullback_reesScheme :
    IsPullback (reesFst J (openBaseChangeMap f U s) ≫ pullback.fst f s ∣_ U) (reesSnd J (openBaseChangeMap f U s))
      (U.ι ≫ f) (Spec.map (reesMap J) ≫ s) :=
  ((isPullback_rees J (openBaseChangeMap f U s)).flip.paste_vert (isPullback_openBaseChange f s U).flip).flip

omit [IsProper f] [IsNoetherianRing A] in
/-- The fibre product of `U` and `Spec(⨁ Jᵐ/Jᵐ⁺¹)`. -/
theorem isPullback_gradedScheme :
    IsPullback (gradedι J (openBaseChangeMap f U s) ≫ reesFst J (openBaseChangeMap f U s) ≫ pullback.fst f s ∣_ U)
      (gradedSnd J (openBaseChangeMap f U s)) (U.ι ≫ f) (Spec.map (reesToGraded J) ≫ Spec.map (reesMap J) ≫ s) :=
  ((IsPullback.of_hasPullback _ _).flip.paste_vert (isPullback_reesScheme f U J s).flip).flip

include hflat hF in
/-- **XII.5.8 (ii)**: let `f : X → S` be proper, `U ⊆ X` open with inclusion `g`, `h = f ∘ g`, and `F` a quasi-coherent
module on `U`, flat over `S`. Suppose that, after every change of base `S' → S` with `S'` locally noetherian, `Rⁱg'_*F'` is
coherent for `i ≤ n`. Let `S' = Spec A` be noetherian and `J ⊆ A` an ideal. Then the graded module `⨁ Hⁱ(U', JᵐF')` over
`⨁ Jᵐ` is of finite type for `i ≤ n`.

SGA takes any locally noetherian `S'`, and `Rⁱh'_*` in place of `Hⁱ`. The question is local on `S'`, and here `S'` is affine.
The base `S` need not be noetherian. `ReesFinite` writes `⨁ Hⁱ(U', JᵐF')` as the cohomology of the module `⨁ JᵐF'` on
`U' ×_A Spec(⨁ Jᵐ)`. -/
theorem reesFinite_baseChange (i : ℕ) (hi : i ≤ n) :
    ExposeIX.ReesFinite J (openBaseChangeMap f U s) (moduleBaseChange f s U F) i := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  let h' := openBaseChangeMap f U s
  let F' := moduleBaseChange f s U F
  have := isQuasicoherent_reesSheaf J h' F'
  have hc := isCoherent_rightDerived_pushforward_of_isPullback f _ U F n hF (isPullback_reesScheme f U J s) i hi
  have hc' : SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (reesSnd J h')).rightDerived i).obj
      (reesSheaf J h' F')) :=
    Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (Spec (reesRing J)).ringCatSheaf)
      (((Scheme.Modules.pushforward (reesSnd J h')).rightDerived i).mapIso
        ((reesFlatIso J h' F' (isFlatOver_moduleBaseChange f U F hflat s)).symm ≪≫
          (Scheme.Modules.pullbackComp (reesFst J h') (pullback.fst f s ∣_ U)).app F))
  exact Scheme.Modules.finite_H_of_isCoherent_rightDerived (reesSnd J h') (reesSheaf J h' F') i hc'

include hflat hF in
/-- **XII.5.8 (iii)**: under the conditions of 5.8, let `S' = Spec A` be noetherian and `J ⊆ A` an ideal. Then the graded
module `⨁ Hⁱ(U', JᵐF'/Jᵐ⁺¹F')` over `⨁ Jᵐ/Jᵐ⁺¹` is of finite type for `i ≤ n`.

As in (ii), SGA takes any locally noetherian `S'`. `GradedPiecesFinite` writes `⨁ Hⁱ(U', JᵐF'/Jᵐ⁺¹F')` as the cohomology of
the module `⨁ JᵐF'/Jᵐ⁺¹F'` on `U' ×_A Spec(⨁ Jᵐ/Jᵐ⁺¹)`. -/
theorem finite_gradedPieces_baseChange (i : ℕ) (hi : i ≤ n) :
    GradedPiecesFinite J (openBaseChangeMap f U s) (moduleBaseChange f s U F) i := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  let h' := openBaseChangeMap f U s
  let F' := moduleBaseChange f s U F
  have hq := isQuasicoherent_reesSheaf J h' F'
  have hq' : (gradedSheaf J h' F').IsQuasicoherent :=
    inferInstanceAs ((Scheme.Modules.pullback (gradedι J h')).obj (reesSheaf J h' F')).IsQuasicoherent
  have hc := isCoherent_rightDerived_pushforward_of_isPullback f _ U F n hF (isPullback_gradedScheme f U J s) i hi
  have hc' : SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (gradedSnd J h')).rightDerived i).obj
      (gradedSheaf J h' F')) :=
    Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (Spec (gradedRing J)).ringCatSheaf)
      (((Scheme.Modules.pushforward (gradedSnd J h')).rightDerived i).mapIso
        ((Scheme.Modules.pullback (gradedι J h')).mapIso
          ((reesFlatIso J h' F' (isFlatOver_moduleBaseChange f U F hflat s)).symm ≪≫
            (Scheme.Modules.pullbackComp (reesFst J h') (pullback.fst f s ∣_ U)).app F) ≪≫
          (Scheme.Modules.pullbackComp (gradedι J h') (reesFst J h' ≫ pullback.fst f s ∣_ U)).app F))
  exact Scheme.Modules.finite_H_of_isCoherent_rightDerived (gradedSnd J h') (gradedSheaf J h' F') i hc'

include hflat hF in
/-- **The end of XII.5.8**: under the conditions of 5.8, let `S' = Spec A` be noetherian, `J ⊆ A` an ideal, and `i < n`.
Then the `J`-adic completion of `Hⁱ(U', F')` is the limit of the `Hⁱ(U', F'/Jᵏ⁺¹F')`.

SGA takes any locally noetherian `S'`, and also states that both are the cohomology of the completion of `F'`. That is not
treated here. -/
theorem exists_equiv_formalLimit_baseChange (i : ℕ) (hi : i < n) :
    let M := moduleBaseChange f s U F
    let h' := openBaseChangeMap f U s
    letI := M.moduleOver h' i ⊤
    letI := Module.compHom (M.formalLimit h' J i) h'.specStructureRingHom
    ∃ e : AdicCompletion J (M.H i) ≃ₗ[A] M.formalLimit h' J i,
      ∀ x, e (AdicCompletion.of J (M.H i) x) = M.toFormalLimit h' J i x := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have hcoh := isCoherent_moduleBaseChange f U F n hF s
  have : (moduleBaseChange f s U F).IsCoherent :=
    ⟨inferInstance, (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2⟩
  exact (ExposeIX.comparisonTheoremStatement A J _ (openBaseChangeMap f U s) (moduleBaseChange f s U F) i
    (reesFinite_baseChange f U F hflat n hF J s i hi.le) (reesFinite_baseChange f U F hflat n hF J s (i + 1) hi)).2.1

include hflat hF in
/-- **The end of XII.5.8**, if `A` is complete: under the conditions of 5.8, let `A` be noetherian and `J`-adically complete,
and let `i < n`. Then `Hⁱ(U', F')` is the limit of the `Hⁱ(U', F'/Jᵏ⁺¹F')`. -/
theorem bijective_toFormalLimit_baseChange [IsAdicComplete J A] (i : ℕ) (hi : i < n) :
    Function.Bijective ((moduleBaseChange f s U F).toFormalLimit (openBaseChangeMap f U s) J i) := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have hcoh := isCoherent_moduleBaseChange f U F n hF s
  have : (moduleBaseChange f s U F).IsCoherent :=
    ⟨inferInstance, (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2⟩
  exact ExposeIX.completeBaseComparisonStatement A J _ (openBaseChangeMap f U s) (moduleBaseChange f s U F) i
    (reesFinite_baseChange f U F hflat n hF J s i hi.le) (reesFinite_baseChange f U F hflat n hF J s (i + 1) hi)

end BaseChange

end SGA.SGA2.ExposeXII
