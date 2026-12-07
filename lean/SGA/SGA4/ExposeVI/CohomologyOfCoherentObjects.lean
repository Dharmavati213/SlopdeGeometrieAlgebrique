/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.FilteredColimits
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
import SGA.Foundations.Cohomology.ExtFilteredColimits
import SGA.SGA4.ExposeV.SupportSheaves
import SGA.SGA4.ExposeVI.CohomologyFilteredColimits

/-!
# SGA 4 VI 5.1, 5.3–5.5: cohomology of coherent objects and filtered colimits

`(C, J)` is a small site, and `E` is its topos. Coefficients are abelian sheaves.

* `isIso_colimit_post_cohomologyOver`: 5.3, `H^q(X, -)` commutes with filtered colimits for an
  algebraic coherent object `X`. It is 5.2 for the slice `E/X`.
* `isIso_colimit_post_higherDirectImage`: 5.1, `R^q f_*` commutes with filtered colimits for a
  coherent morphism `f`.
* `isAcyclicOn_colimit`: 5.4, filtered colimits of acyclic sheaves are acyclic.
* `isIso_colimit_post_cohomologySupported`: 5.5 for the groups `H^q_Z(X, -)` of one closed part.
-/

universe w u u'

open CategoryTheory Limits Opposite Abelian
open SGA.SGA4.ExposeIV SGA.SGA4.ExposeV Stacks.Cohomology

namespace SGA.SGA4.ExposeVI.Topos

/-- "Coherent topos" passes through an equivalence of topoi. -/
theorem IsCoherentTopos.of_equivalence {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'}
    [Category.{w} E'] [IsTopos E'] (e : E ≌ E') (hE : IsCoherentTopos E) : IsCoherentTopos E' := by
  rw [isCoherentTopos_iff_exists] at hE ⊢
  obtain ⟨P, hP, hqc, hpb, htop⟩ := hE
  refine ⟨P.isoClosure.inverseImage e.inverse, fun X Y a b hab => ?_, fun X hX => ?_, ?_, ?_⟩
  · refine e.inverse.map_injective (hP _ _ fun G hG t => ?_)
    have h := hab (e.functor.obj G) ⟨G, hG, ⟨(e.unitIso.app G).symm⟩⟩
      (e.functor.map t ≫ e.counit.app X)
    have h' := congrArg (fun s => e.unit.app G ≫ e.inverse.map s) h
    simpa using h'
  · obtain ⟨Z, hZ, ⟨i⟩⟩ := hX
    exact (isQuasiCompact_map_iff e.symm X).1 ((hqc Z hZ).of_iso i.symm)
  · rintro X Y Z f g ⟨X', hX, ⟨iX⟩⟩ ⟨Y', hY, ⟨iY⟩⟩ ⟨Z', hZ, ⟨iZ⟩⟩
    have e₁ := ((IsPullback.of_hasPullback f g).map e.inverse).isoPullback
    refine ⟨pullback (iX.inv ≫ e.inverse.map f ≫ iZ.hom) (iY.inv ≫ e.inverse.map g ≫ iZ.hom),
      hpb _ _ hX hY hZ, ⟨e₁ ≪≫ asIso (pullback.map _ _ _ _ iX.hom iY.hom iZ.hom ?_ ?_)⟩⟩
    · exact (iX.hom_inv_id_assoc _).symm
    · exact (iY.hom_inv_id_assoc _).symm
  · have ht : IsTerminal (e.inverse.obj (⊤_ E')) := IsTerminal.isTerminalObj e.inverse _
      terminalIsTerminal
    exact ⟨_, htop, ⟨ht.uniqueUpToIso terminalIsTerminal⟩⟩

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- The slice topos `E/X` is the topos of the site of elements of `X`. So it is coherent if `X` is
coherent and algebraic. -/
theorem isCoherentTopos_localizedTopology {X : Sheaf J (Type w)} (hX : IsCoherent X)
    (hX' : IsAlgebraicObject X) :
    IsCoherentTopos (Sheaf (SheafOfSets.localizedTopology J X) (Type w)) := by
  obtain ⟨-, -, -, -, e, -, -⟩ := X.property.exists_sheafEquivalence_costructuredArrow_yoneda
  exact ((isCoherentTopos_over_iff X).2 ⟨hX, hX'⟩).of_equivalence e.symm

/-- VI.5.3: let `X` be an algebraic and coherent object of the topos of a small site. For every `q`,
the functor `H^q(X, -) = Ext^q(ℤ[X], -)` commutes with small filtered colimits of abelian sheaves.
In
an algebraic topos all objects are algebraic (2.3), so there it is enough that `X` is coherent. -/
theorem isIso_colimit_post_cohomologyOver {X : Sheaf J (Type w)} (hX : IsCoherent X)
    (hX' : IsAlgebraicObject X) (q : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf J AddCommGrpCat.{w}) :
    IsIso (colimit.post F (extFunctorObj.{w} ((freeSheaf J).obj X) q)) :=
  ColimitsOfCohomology.isIso_colimit_post_extFunctorObj_freeAbelianSheafOn J X q
    (fun D ↦ isIso_colimit_post_cohomology (isCoherentTopos_localizedTopology hX hX') q D) F

/-- VI.5.3 in an algebraic topos. -/
theorem IsAlgebraic.isIso_colimit_post_cohomologyOver (hE : IsAlgebraic (Sheaf J (Type w)))
    {X : Sheaf J (Type w)} (hX : IsCoherent X) (q : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf J AddCommGrpCat.{w}) :
    IsIso (colimit.post F (extFunctorObj.{w} ((freeSheaf J).obj X) q)) :=
  Topos.isIso_colimit_post_cohomologyOver hX (hE.isAlgebraicObject X) q F

/-- The sheaf `ε(X)` of an object `X` of the site. -/
noncomputable abbrev sheafOfObject (J : GrothendieckTopology C) (X : C) : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (yoneda.obj X)

/-- `ℤ[ε(X)]` is the free abelian sheaf on the presheaf of sets of `X`. -/
noncomputable def freeSheafSheafOfObjectIso (X : C) :
    (freeSheaf J).obj (sheafOfObject J X) ≅
      (Presheaf.freeAbelianSheaf J).obj (yoneda.obj X) :=
  have := Presheaf.isIso_freeAbelianSheaf_map_of_W J (toSheafify J (yoneda.obj X))
    (J.W_toSheafify (yoneda.obj X))
  (asIso ((Presheaf.freeAbelianSheaf J).map (toSheafify J (yoneda.obj X)))).symm

/-- Maps out of `ℤ[X]` are sections over `X`. -/
noncomputable def sectionsCorepresentation (X : C) :
    (sheafSections J AddCommGrpCat.{w}).obj (op X) ≅
      preadditiveCoyoneda.obj (op ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X))) :=
  ModuleSheafCohomology.evaluationRepresentation J X

/-- VI.5.1: let `u : D → C` be a continuous functor between small sites, with direct image `f_*` and
inverse image `f^*`. Suppose that for all objects `V` of `D` the sheaf `f^* ε(V) = ε(u(V))` is
algebraic and coherent. Then the functors `R^q f_*` commute with small filtered colimits of abelian
sheaves. In SGA, `f` is a coherent morphism from an algebraic topos to a locally coherent topos.
Such
a topos is the topos of a small site `D` of algebraic coherent objects; SGA remarks that only the
condition above is used. -/
theorem isIso_colimit_post_higherDirectImage {D : Type w} [SmallCategory D]
    (K : GrothendieckTopology D) (u : D ⥤ C) [u.IsContinuous K J]
    (hu : ∀ V : D, IsCoherent (sheafOfObject J (u.obj V)) ∧
      IsAlgebraicObject (sheafOfObject J (u.obj V)))
    (q : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I] (F : I ⥤ Sheaf J AddCommGrpCat.{w}) :
    IsIso (colimit.post F ((u.sheafPushforwardContinuous AddCommGrpCat.{w} K J).rightDerived q)) :=
        by
  refine HigherDirectImage.isIso_colimit_post_rightDerived_sheafPushforwardContinuous J K u q F
    fun V ↦ ⟨PreZeroHypercover.singleton (𝟙 V), ?_, fun _ ↦ ?_⟩
  · exact K.superset_covering (fun W g _ ↦ ⟨V, g, 𝟙 V, ⟨PUnit.unit⟩, Category.comp_id g⟩)
      (K.top_mem V)
  · obtain ⟨e⟩ := ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived
      ((sheafSections J AddCommGrpCat.{w}).obj (op (u.obj V))) _
      (sectionsCorepresentation (u.obj V)) q
    have h := (Ext.isIso_colimit_post_iff F _ q).1
      (isIso_colimit_post_cohomologyOver (hu V).1 (hu V).2 q F)
    have h' := (Ext.isIso_colimit_post_iff F _ q).2 (h.of_iso (freeSheafSheafOfObjectIso (u.obj V)))
    have := preservesColimit_of_isIso_post
      (extFunctorObj.{w} ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj (u.obj V))) q) F
    have := preservesColimit_of_natIso F e
    exact inferInstanceAs (IsIso (colimit.post F
      (((sheafSections J AddCommGrpCat.{w}).obj (op (u.obj V))).rightDerived q)))

/-- VI.5.4: let `P` be a generating class of quasi-compact objects, stable under fibre products. A
filtered colimit of `P`-acyclic sheaves is `P`-acyclic. -/
theorem isAcyclicOn_colimit {P : ObjectProperty (Sheaf J (Type w))} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact _)
    (hpb : ∀ ⦃X Y Z : Sheaf J (Type w)⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g))
    {I : Type w} [SmallCategory I] [IsFiltered I] (F : I ⥤ Sheaf J AddCommGrpCat.{w})
    (hF : ∀ i, IsAcyclicOn.{w, w} J P (F.obj i)) : IsAcyclicOn.{w, w} J P (colimit F) :=
  fun K hK q hq ↦ ((Ext.isIso_colimit_post_iff F _ q).1 (isIso_colimit_post_cohomologyOver
    (isCoherent_of_generators hP hqc hpb hK)
    (isAlgebraicObject_of_generators hP hqc hpb hK) q F)).subsingleton fun i ↦ hF i K hK q hq

/-- VI.5.5, for one closed part: let `Y → X` be a monomorphism between algebraic coherent objects.
The groups `Ext^q(ℤ[X]/ℤ[Y], F)`, that is, the cohomology of `X` with support outside `Y`, commute
with
small filtered colimits of abelian sheaves. (SGA: `X` is the final object, and then the colimit over
a family of such `Y` is taken.) -/
theorem isIso_colimit_post_cohomologySupported {X Y : Sheaf J (Type w)} (i : Y ⟶ X) [Mono i]
    (hX : IsCoherent X) (hX' : IsAlgebraicObject X) (hY : IsCoherent Y) (hY' : IsAlgebraicObject Y)
    (q : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I] (F : I ⥤ Sheaf J AddCommGrpCat.{w}) :
    IsIso (colimit.post F (extFunctorObj.{w} (freeSheafQuotient i) q)) :=
  Ext.isIso_colimit_post_of_shortExact (supportSequence_shortExact i)
    (fun q ↦ isIso_colimit_post_cohomologyOver hY hY' q F)
    (fun q ↦ isIso_colimit_post_cohomologyOver hX hX' q F) q

/-- VI.5.5 for the groups `H^q_Z(E, -)` of a coherent topos, where `Z` is the closed complement of a
coherent open `U`. The group is written as `Ext^q(i_* i^* ℤ, -)` (V 6.3.3). -/
theorem IsCoherentTopos.isIso_colimit_post_closedRestriction
    (hE : IsCoherentTopos (Sheaf J (Type w))) {U : Sheaf J (Type w)} [Mono (terminal.from U)]
    (hU : IsCoherent U) (q : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    (F : I ⥤ Sheaf J AddCommGrpCat.{w}) : IsIso (colimit.post F
      (extFunctorObj.{w} ((closedRestriction U).obj ((freeSheaf J).obj (⊤_ _))) q)) := by
  have hTU : IsCoherent ((⊤_ (Sheaf J (Type w))) ⨯ U) :=
    hU.of_iso (Limits.prod.leftUnitor U).symm
  rw [Ext.isIso_colimit_post_iff]
  exact ((Ext.isIso_colimit_post_iff F _ q).1
    (isIso_colimit_post_cohomologySupported (closedPart (⊤_ (Sheaf J (Type w))) U) hE.2
        (hE.1.isAlgebraicObject _)
      hTU (hE.1.isAlgebraicObject _) q F)).of_iso (closedRestrictionIso U _)

end SGA.SGA4.ExposeVI.Topos
