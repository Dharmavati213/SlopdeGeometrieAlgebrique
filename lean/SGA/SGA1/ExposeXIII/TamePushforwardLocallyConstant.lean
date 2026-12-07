/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth
import SGA.SGA1.ExposeXIII.NormalCrossingsConnected
import SGA.SGA1.ExposeXIII.SpecializationOverBase
import SGA.SGA1.ExposeXIII.TameDirectImageProper

/-!
# SGA 1, Exposé XIII, 2.8 for sheaves of sets

Let `f : X ⟶ S` be proper, and `U` the complement of a divisor with normal crossings relative to `S`, with `U ⟶ S` locally `0`-acyclic. Let `F` be a locally constant sheaf with
finite values on `U`, which is tame. Then the direct image of `F` on `S` is locally constant with finite values, if `S` is locally noetherian
(`isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf`). If `f` is flat with reduced geometric fibres, then `U ⟶ S` is locally `0`-acyclic.

* `finite_sections_of_noetherianSpace`: on a noetherian scheme, a locally constant sheaf with finite values has finitely many global sections.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleAgreementLocus IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Finite

/-- On a noetherian scheme, a locally constant sheaf with finite values has finitely many global sections. -/
theorem finite_sections_of_noetherianSpace {T : Scheme.{u}} [NoetherianSpace T] {B : Sheaf T.smallEtaleTopology (Type u)} (hB : IsLocallyConstantFiniteSheaf B) :
    Finite (B.obj.obj (op (Scheme.Etale.top T))) := by
  have hfin : Finite (irreducibleComponents T) := NoetherianSpace.finite_irreducibleComponents
  -- a geometric point in each irreducible component
  have hne (Z : irreducibleComponents T) : ∃ x : T, x ∈ Z.1 := (Z.2.1.nonempty)
  choose x hx using hne
  let t (Z : irreducibleComponents T) := T.fromSpecAlgClosure (x Z)
  let top (Z : irreducibleComponents T) := Scheme.Etale.top (Spec (.of (AlgebraicClosure (T.residueField (x Z)))))
  have ht (Z) : t Z ≫ (Scheme.Etale.top T).hom = (top Z).hom ≫ t Z := (Category.comp_id (t Z)).trans (Category.id_comp (t Z)).symm
  have hfib (Z : irreducibleComponents T) : Finite (((etalePullback (t Z)).obj B).obj.obj (op (top Z))) :=
    finite_sections_of_isLocallyConstantFiniteSheaf (hB.etalePullback (t Z))
  let Φ (a : B.obj.obj (op (Scheme.Etale.top T))) (Z : irreducibleComponents T) : ((etalePullback (t Z)).obj B).obj.obj (op (top Z)) :=
    (sheafUnitMap (t Z) B).app (W := Scheme.Etale.top T) (V := top Z) (t Z) (ht Z) a
  refine Finite.of_injective Φ fun a b hab ↦ ?_
  have hcl : IsClopen (etaleAgreementLocus B a b) := isClopen_etaleAgreementLocus hB.isLocallyConstantSheaf a b
  refine Scheme.eq_of_etaleAgreementLocus_eq_univ fun w ↦ ?_
  let w' : T := w
  let Z : irreducibleComponents T := ⟨irreducibleComponent w', irreducibleComponent_mem_irreducibleComponents w'⟩
  let z : Spec (.of (AlgebraicClosure (T.residueField (x Z)))) := IsLocalRing.closedPoint _
  obtain ⟨W', c, y, hy, hc⟩ := (isInverseImage_sheafUnitMap (t Z) B).eq_local _ a b (top Z) (t Z) (ht Z) (congrFun hab Z) z
  have hz : t Z z = x Z := Scheme.fromSpecAlgClosure_apply T (x Z)
  have hmem : x Z ∈ etaleAgreementLocus B a b := ⟨W', c, y, hc, hy.trans hz⟩
  -- the irreducible component is contained in the open and closed part where the sections agree
  have hsub : irreducibleComponent w' ⊆ etaleAgreementLocus B a b :=
    isIrreducible_irreducibleComponent.isPreirreducible.isPreconnected.subset_isClopen hcl ⟨x Z, hx Z, hmem⟩
  exact hsub mem_irreducibleComponent

end Finite

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)
  {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) (hFt : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U F)

include hY hF hFt in
/-- **XIII 2.8** for sheaves of sets: let `S` be locally noetherian, `f : X ⟶ S` proper, `U` the complement of a divisor with normal crossings relative to `S`, such that `U ⟶ S` is
locally `0`-acyclic. Let `F` be a locally constant sheaf with finite values on `U`, tame relative to `S`. Then the direct image of `F` on `S` is locally constant with finite
values, and `F` is cohomologically proper relative to `S` in dimension `≤ 0`. (SGA does not suppose that `S` is locally noetherian; `f` is of finite presentation.) -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf [IsLocallyNoetherian S] (hg : (U.ι ≫ f).IsLocallyZeroAcyclic) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj F) ∧ IsCohomologicallyProperLEZero (𝟙 S) (U.ι ≫ f) F := by
  have hcp : IsCohomologicallyProperLEZero (𝟙 S) (U.ι ≫ f) F := isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm F hF hFt
  refine ⟨isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg)
    fun Ω _ _ ξ ↦ ?_, hcp⟩
  let g := U.ι ≫ f
  have hsq : IsPullback (pullback.fst g ξ) (pullback.snd g ξ) g ξ := .of_hasPullback g ξ
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app F) := hcp.isIso_etaleBaseChangeMap hsq
  let B := (etalePullback (pullback.fst g ξ)).obj F
  -- the fibre is noetherian
  have hft : LocallyOfFiniteType (pullback.snd g ξ) := inferInstance
  have hqc : QuasiCompact (pullback.snd g ξ) := inferInstance
  have hln : IsLocallyNoetherian (pullback g ξ) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g ξ)
  have hcs : CompactSpace ↥(pullback g ξ) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd g ξ)
  have hN : IsNoetherian (pullback g ξ) := { }
  have hns : NoetherianSpace ↥(pullback g ξ) := inferInstance
  have h₁ : Finite (B.obj.obj (op (Scheme.Etale.top (pullback g ξ)))) := finite_sections_of_noetherianSpace (hF.etalePullback _)
  have h₂ : Finite (B.obj.obj (op ((Scheme.Etale.pullback (pullback.snd g ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((B.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd g ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₂ _ (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app F)) (op (Scheme.Etale.top _))).1

include hY hF hFt in
/-- **XIII 2.8** for sheaves of sets, when `f` is flat of finite presentation with reduced geometric fibres: then `U ⟶ S` is locally `0`-acyclic (SGA 4 XV 4.1). -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_flat [IsLocallyNoetherian S] [Flat f] [GeometricallyReduced f] [LocallyOfFinitePresentation f] :
    IsLocallyConstantFiniteSheaf ((etalePushforward (U.ι ≫ f)).obj F) ∧ IsCohomologicallyProperLEZero (𝟙 S) (U.ι ≫ f) F :=
  isLocallyConstantFiniteSheaf_pushforward_of_isTamelyRamifiedSheaf f hY hF hFt
    (Scheme.Hom.IsLocallyAcyclicFor.comp_etale U.ι (localAcyclicityFlatReducedStatement f).isLocallyAcyclicFor)

end Main

end SGA.SGA1.ExposeXIII
